"""Small synthetic graphs exercise states forbidden in the audited proof."""
import unittest

from generate import check_conclusion, classify, trace, traverse


def node(kind="theorem", types=(), terms=(), extra=(), project=False, axs=()):
    return dict(kind=kind, typeDeps=list(types), valueDeps=list(terms),
                extraDeps=list(extra), project=project, axioms=list(axs))


class GraphChecks(unittest.TestCase):
    def test_conclusion_matches_the_proved_implication(self):
        root = node(types=["Berkeley.ConTwo", "Boffa.BoffaTheory.ConBoffa"],
                    terms=["Berkeley.countableShift", "Boffa.BoffaTheory.conBoffa_iff"])
        root.update(status="verified", hypotheses=[{"type": "Berkeley.ConTwo"}],
                    signature="Berkeley.ConTwo → Boffa.BoffaTheory.ConBoffa")
        check_conclusion({"Berkeley.consistency": root})
        with self.assertRaisesRegex(ValueError, "statement has changed"):
            check_conclusion({"Berkeley.consistency": dict(root, signature="Berkeley.ConTwo → Berkeley.ConTwo")})
        with self.assertRaisesRegex(ValueError, "Missing proof steps"):
            check_conclusion({"Berkeley.consistency": dict(root, valueDeps=["Berkeley.countableShift"])})

    def test_kinds_and_cycles(self):
        nodes = {
            "A": node("axiom"), "sorryAx": node("axiom"), "propext": node("axiom"),
            "proved": node(terms=["propext"]), "ordinary": node(types=["proved"]),
            "extra": node(types=["A"]), "hole": node(terms=["sorryAx"]),
            "ind": node("inductive", extra=["ctor"]),
            "ctor": node("constructor", types=["ind", "hole"]),
            "root": node(types=["extra"], terms=["ind"]),
        }
        classify(nodes)
        self.assertEqual(nodes["ordinary"]["status"], "verified")
        self.assertEqual(nodes["propext"]["status"], "standard")
        self.assertEqual(nodes["A"]["status"], "extra")
        self.assertEqual(nodes["extra"]["status"], "conditional")
        self.assertEqual(nodes["root"]["status"], "sorry")
        self.assertEqual(nodes["root"]["axioms"], ["A", "sorryAx"])
        self.assertEqual(nodes["ind"]["status"], "sorry")
        self.assertNotIn("propext", traverse(nodes, "root"))

    def test_unresolved_dependency(self):
        with self.assertRaisesRegex(ValueError, "Unresolved edge"):
            classify({"root": node(terms=["missing"])})

    def test_rejects_misclassified_project_node(self):
        with self.assertRaisesRegex(ValueError, "Axiom mismatch"):
            classify({"root": node(terms=["A"], project=True), "A": node("axiom")})

    def test_shortest_path_uses_real_edges(self):
        nodes = {"root": node(terms=["x", "y"]), "x": node(types=["y"]),
                 "y": node(types=["a"]), "a": node("axiom")}
        self.assertEqual(trace(traverse(nodes, "root"), ["a"]), [("root","y"), ("y","a")])


if __name__ == "__main__":
    unittest.main()
