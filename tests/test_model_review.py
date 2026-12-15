"""Executable examples of defects in the experimental model, not Lean proofs."""
import unittest


def bits(n, i):
    return bool((n // (2 ** i)) % 2)


def cert_tape(bound, n, c, i):
    return bits(n, i) if i < bound else bits(c, i - bound)


def run(transition, tape, fuel):
    """Mirror TM.runFuel's right-only head and first-cell output."""
    updates = {}
    state = 0
    for head in range(fuel):
        value = updates.get(head, tape(head))
        step = transition(state, value)
        if step is None:
            return updates.get(0, tape(0))
        state, updates[head] = step
    return None


class ModelReview(unittest.TestCase):
    def test_legacy_pair_collision(self):
        self.assertEqual(0 * 4096 + 4096, 1 * 4096 + 0)

    def test_certificate_tape_can_lose_input_bits(self):
        self.assertEqual([cert_tape(1, 0, 0, i) for i in range(5)],
                         [cert_tape(1, 2, 0, i) for i in range(5)])

    def test_right_only_machine_cannot_update_answer_later(self):
        # First write 0, then write 1 to a later cell; output remains 0.
        def transition(state, bit):
            if state == 0:
                return (1, False)
            if state == 1:
                return (2, True)
            return None
        self.assertFalse(run(transition, lambda i: bits(2, i), 3))
        self.assertFalse(run(transition, lambda i: bits(0, i), 3))

    def test_verifier_cannot_reach_certificate(self):
        # B fuel observes only indices 0..B-1, never the certificate at B.
        for bound in range(1, 15):
            visited = range(bound)
            self.assertTrue(all(i < bound for i in visited))
            for i in visited:
                self.assertEqual(cert_tape(bound, 23, 0, i),
                                 cert_tape(bound, 23, 999, i))


if __name__ == '__main__':
    unittest.main()
