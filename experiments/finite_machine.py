"""Reference interpreter for the finite-table Lean prototype, not a proof."""
from dataclasses import dataclass
from enum import IntEnum


class Symbol(IntEnum):
    BLANK = 0
    ZERO = 1
    ONE = 2
    SEP = 3


@dataclass(frozen=True)
class Halt:
    answer: bool


@dataclass(frozen=True)
class Move:
    state: int
    write: Symbol
    direction: int  # -1, 0, +1

    def __post_init__(self):
        if self.state < 0 or self.direction not in (-1, 0, 1):
            raise ValueError('invalid transition')


def pair_input(x, certificate):
    """A separator cannot appear in either bit string."""
    return [Symbol.ONE if b else Symbol.ZERO for b in x] + [Symbol.SEP] + [
        Symbol.ONE if b else Symbol.ZERO for b in certificate]


def decode_pair(symbols):
    """Reject malformed encodings, including missing or repeated separators."""
    left, right, target = [], [], None
    target = left
    for symbol in symbols:
        if symbol == Symbol.SEP:
            if target is right:
                raise ValueError('multiple separators')
            target = right
        elif symbol in (Symbol.ZERO, Symbol.ONE):
            target.append(symbol == Symbol.ONE)
        else:
            raise ValueError('invalid pair symbol')
    if target is left:
        raise ValueError('missing separator')
    return left, right


def compile_initial_halt(rows):
    """Compile programs whose initial actions halt; not a general compiler."""
    initial = rows[0] if rows else [Halt(False)] * len(Symbol)
    if len(initial) != len(Symbol) or not all(isinstance(a, Halt) for a in initial):
        raise ValueError('initial state must halt on every symbol')
    return [[initial[Symbol.BLANK], initial[Symbol.ZERO],
             initial[Symbol.ONE], initial[Symbol.BLANK]]]


def compile_one_right(rows):
    """Compile a decider that copies its first symbol, moves right, then halts."""
    if len(rows) < 2 or len(rows[0]) != len(Symbol) or len(rows[1]) != len(Symbol):
        raise ValueError('expected two complete transition rows')
    if any(rows[0][s] != Move(1, s, 1) for s in Symbol):
        raise ValueError('first state must copy the symbol and move right')
    if not all(isinstance(a, Halt) for a in rows[1]):
        raise ValueError('second state must halt')
    blank, zero, one = rows[1][Symbol.BLANK], rows[1][Symbol.ZERO], rows[1][Symbol.ONE]
    return [[blank, Move(1, Symbol.ZERO, 1), Move(1, Symbol.ONE, 1), blank],
            [blank, zero, one, blank]]


def run(rows, input_symbols, fuel):
    """Return bool on halt, None on timeout; each lookup consumes one fuel."""
    if fuel < 0:
        raise ValueError('negative fuel')
    tape = {i: symbol for i, symbol in enumerate(input_symbols)}
    state, head = 0, 0
    for _ in range(fuel):
        symbol = tape.get(head, Symbol.BLANK)
        action = rows[state][symbol] if state < len(rows) else Halt(False)
        if isinstance(action, Halt):
            return action.answer
        tape[head] = action.write
        state, head = action.state, head + action.direction
    return None


def preparation_fuel(x, certificate):
    """Transitions the compiled prelude needs, mirroring Lean `preparationFuel`."""
    return 2 * (len(x) + len(certificate)) + 3


def advance(rows, input_symbols, steps):
    """Execute exactly `steps` transitions, exposing the intermediate configuration.

    Unlike `run`, this returns the configuration after the requested number of
    transitions instead of stopping early on a halting row; `answer` is set only
    if a halting row was reached sooner. It mirrors the Lean iterator `advance`.
    """
    if steps < 0:
        raise ValueError('negative fuel')
    tape = {i: symbol for i, symbol in enumerate(input_symbols)}
    state, head, answer = 0, 0, None
    taken = 0
    while taken < steps:
        symbol = tape.get(head, Symbol.BLANK)
        action = rows[state][symbol] if state < len(rows) else Halt(False)
        taken += 1
        if isinstance(action, Halt):
            answer = action.answer
            break
        tape[head] = action.write
        state, head = action.state, head + action.direction
    return state, head, tape, answer


def reference_verifier(rows, encoded_pair, fuel):
    """Semantic reference, not a compiled finite-table verifier.

    Decode the entire canonical pair, then execute a separate step loop on the
    subject alone. Return the answer and the number of simulated transitions.
    """
    if fuel < 0:
        raise ValueError('negative fuel')
    subject, _certificate = decode_pair(encoded_pair)
    tape = {i: Symbol.ONE if bit else Symbol.ZERO for i, bit in enumerate(subject)}
    head = state = 0
    for steps in range(1, fuel + 1):
        symbol = tape.get(head, Symbol.BLANK)
        action = rows[state][symbol] if state < len(rows) else Halt(False)
        if isinstance(action, Halt):
            return action.answer, steps
        tape[head] = action.write
        state, head = action.state, head + action.direction
    return None, fuel


def compile_verifier(rows):
    """Finite-table construction; arbitrary-input correctness is unproved.

    Positions 0..8 prepare the subject; original states are relocated by 9.
    The separator in cell zero is used as a temporary start marker.
    """
    offset = 9
    def scan(erase):
        return [Halt(False), Move(erase - 3, Symbol.ZERO, 1),
                Move(erase - 3, Symbol.ONE, 1), Move(erase, Symbol.BLANK, 1)]
    def erase(state, back):
        return [Move(back, Symbol.BLANK, -1)] + [Move(state, Symbol.BLANK, 1)] * 3
    def rewind(state, first):
        return [Move(state, Symbol.BLANK, -1), Move(state, Symbol.ZERO, -1),
                Move(state, Symbol.ONE, -1), Move(offset, first, 0)]
    initial = [Halt(False), Move(1, Symbol.SEP, 1),
               Move(2, Symbol.SEP, 1), Move(3, Symbol.SEP, 1)]
    prefix = [initial, scan(4), scan(5), erase(3, 6), erase(4, 7), erase(5, 8),
              rewind(6, Symbol.BLANK), rewind(7, Symbol.ZERO), rewind(8, Symbol.ONE)]
    def relocate(action):
        if isinstance(action, Halt):
            return action
        return Move(offset + action.state, action.write, action.direction)
    return prefix + [[relocate(action) for action in row] for row in rows]
