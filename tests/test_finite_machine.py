import itertools
import unittest
from experiments.finite_machine import (Symbol as S, Halt, Move, pair_input,
                                        decode_pair, run, compile_initial_halt,
                                        compile_one_right, reference_verifier, compile_verifier,
                                        advance, preparation_fuel)


class FiniteMachineTests(unittest.TestCase):
    def test_prepared_tape_after_exact_prelude_fuel(self):
        """Cross-check the Lean theorem `prepare_general` on random machines."""
        import random
        rng = random.Random(20261130)
        subjects = [[], [False], [True], [True, False], [False, False, True]]
        certificates = [[], [True], [False, True], [True, True, False]]
        for _ in range(30):
            rows = [[Move(rng.randrange(3), rng.choice(list(S)), rng.choice((-1, 0, 1)))
                     for _ in S] for _ in range(rng.randrange(1, 4))]
            verifier = compile_verifier(rows)
            for x in subjects:
                for c in certificates:
                    state, head, tape, answer = advance(
                        verifier, pair_input(x, c), preparation_fuel(x, c))
                    self.assertIsNone(answer)
                    self.assertEqual(state, 9)
                    self.assertEqual(head, 0)
                    width = max(tape) if tape else -1
                    visible = [tape.get(i, S.BLANK) for i in range(width + 1)]
                    expected = [S.ONE if bit else S.ZERO for bit in x]
                    self.assertEqual(visible[:len(expected)], expected)
                    self.assertTrue(all(cell == S.BLANK for cell in visible[len(expected):]))

    def test_compiled_verifier_agrees_after_prelude(self):
        """Cross-check the Lean theorem `compile_correct` at prelude fuel + d."""
        import random
        rng = random.Random(424242)
        for _ in range(25):
            rows = [[Move(rng.randrange(3), rng.choice(list(S)), rng.choice((-1, 0, 1)))
                     for _ in S] for _ in range(rng.randrange(1, 4))]
            verifier = compile_verifier(rows)
            for x in ([], [True], [False, True], [True, True, True]):
                for c in ([], [True], [False, False]):
                    for extra in (0, 1, 7, 40):
                        self.assertEqual(
                            run(verifier, pair_input(x, c), preparation_fuel(x, c) + extra),
                            run(rows, [S.ONE if bit else S.ZERO for bit in x], extra))

    def test_prelude_cost_fits_verifier_clock(self):
        """Numeric instances of the Lean bound `preparation_bound`."""
        for n in range(6):
            for m in range(6):
                x, c = [True] * n, [False] * m
                for k in range(5):
                    self.assertLessEqual(preparation_fuel(x, c) + (n + 2) ** k,
                                         (n + m + 2) ** (k + 3))

    def test_pair_roundtrip_and_injective_exhaustive(self):
        strings = [list(x) for n in range(6) for x in itertools.product((False, True), repeat=n)]
        seen = set()
        for x in strings:
            for y in strings:
                encoded = pair_input(x, y)
                self.assertEqual(decode_pair(encoded), (x, y))
                self.assertNotIn(tuple(encoded), seen)
                seen.add(tuple(encoded))

    def test_reject_malformed_pair(self):
        for value in ([], [S.ZERO], [S.SEP, S.SEP], [S.BLANK, S.SEP]):
            with self.assertRaises(ValueError):
                decode_pair(value)

    def test_move_right_then_left_and_accept(self):
        # State 0 moves right, 1 moves left, 2 accepts based on the first bit.
        reject, accept = Halt(False), Halt(True)
        rows = [
            [Move(1, s, 1) for s in S],
            [Move(2, s, -1) for s in S],
            [reject, reject, accept, reject],
        ]
        self.assertIsNone(run(rows, [S.ONE, S.ZERO], 2))
        self.assertTrue(run(rows, [S.ONE, S.ZERO], 3))
        self.assertFalse(run(rows, [S.ZERO, S.ONE], 3))

    def test_unbounded_tape_left_and_invalid_state(self):
        rows = [[Move(5, s, -1) for s in S]]
        self.assertFalse(run(rows, [], 2))
        self.assertIsNone(run(rows, [], 1))

    def test_initial_halt_compiler_all_initial_rows(self):
        strings = [list(x) for n in range(4)
                   for x in itertools.product((False, True), repeat=n)]
        for outputs in itertools.product((False, True), repeat=4):
            machine = [[Halt(b) for b in outputs]]
            verifier = compile_initial_halt(machine)
            for x in strings:
                input_symbols = [S.ONE if b else S.ZERO for b in x]
                for c in strings:
                    self.assertEqual(run(verifier, pair_input(x, c), 1),
                                     run(machine, input_symbols, 1))
        with self.assertRaises(ValueError):
            compile_initial_halt([[Move(0, s, 0) for s in S]])
        self.assertFalse(run(compile_initial_halt([]), pair_input([], [True]), 1))

    def test_one_right_compiler_exhaustive(self):
        strings = [list(x) for n in range(5)
                   for x in itertools.product((False, True), repeat=n)]
        first_row = [Move(1, symbol, 1) for symbol in S]
        for outputs in itertools.product((False, True), repeat=4):
            machine = [first_row, [Halt(b) for b in outputs]]
            verifier = compile_one_right(machine)
            for x in strings:
                encoded_x = [S.ONE if b else S.ZERO for b in x]
                for c in strings:
                    expected = run(machine, encoded_x, 2)
                    self.assertEqual(run(verifier, pair_input(x, c), 2), expected)
                    self.assertEqual(run(verifier, pair_input(x, c), 5), expected)
        with self.assertRaises(ValueError):
            compile_one_right([[Halt(False)] * 4, [Halt(True)] * 4])

    def test_general_reference_simulator_random_programs(self):
        import random
        rng = random.Random(417)
        for _ in range(400):
            rows = []
            for state in range(rng.randrange(0, 5)):
                row = []
                for symbol in S:
                    if rng.randrange(4) == 0:
                        row.append(Halt(bool(rng.randrange(2))))
                    else:
                        row.append(Move(rng.randrange(6), rng.choice(list(S)),
                                        rng.choice((-1, 0, 1))))
                rows.append(row)
            x = [bool(rng.randrange(2)) for _ in range(rng.randrange(7))]
            c = [bool(rng.randrange(2)) for _ in range(rng.randrange(9))]
            symbols = [S.ONE if b else S.ZERO for b in x]
            for fuel in range(16):
                answer, steps = reference_verifier(rows, pair_input(x, c), fuel)
                self.assertEqual(answer, run(rows, symbols, fuel))
                self.assertLessEqual(steps, fuel)
                other, other_steps = reference_verifier(rows, pair_input(x, []), fuel)
                self.assertEqual((answer, steps), (other, other_steps))

    def test_general_compiler_against_random_source_machines(self):
        import random
        rng = random.Random(193241)
        inputs = [[], [False], [True], [False, True, False], [True] * 8]
        certificates = [[], [False], [True, False, True], [False] * 12]
        for _ in range(160):
            rows = []
            for state in range(rng.randrange(0, 6)):
                rows.append([
                    Halt(bool(rng.randrange(2))) if rng.randrange(5) == 0
                    else Move(rng.randrange(8), rng.choice(list(S)), rng.choice((-1, 0, 1)))
                    for _ in S
                ])
            compiled = compile_verifier(rows)
            for x in inputs:
                original_input = [S.ONE if b else S.ZERO for b in x]
                for c in certificates:
                    prepare = 2 * (len(x) + len(c)) + 3
                    for fuel in range(0, 15):
                        with self.subTest(x=x, c=c, fuel=fuel):
                            self.assertEqual(
                                run(compiled, pair_input(x, c), prepare + fuel),
                                run(rows, original_input, fuel))

    def test_halt_and_timeout_are_distinct(self):
        loop = [[Move(0, s, 0) for s in S]]
        self.assertIsNone(run(loop, [], 100))
        self.assertFalse(run([[Halt(False)] * 4], [], 1))
        self.assertTrue(run([[Halt(True)] * 4], [], 1))


if __name__ == '__main__':
    unittest.main()
