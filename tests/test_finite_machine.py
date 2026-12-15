import itertools
import unittest
from experiments.finite_machine import (Symbol as S, Halt, Move, pair_input,
                                        decode_pair, run, compile_initial_halt,
                                        compile_one_right)


class FiniteMachineTests(unittest.TestCase):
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

    def test_halt_and_timeout_are_distinct(self):
        loop = [[Move(0, s, 0) for s in S]]
        self.assertIsNone(run(loop, [], 100))
        self.assertFalse(run([[Halt(False)] * 4], [], 1))
        self.assertTrue(run([[Halt(True)] * 4], [], 1))


if __name__ == '__main__':
    unittest.main()
