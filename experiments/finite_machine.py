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
