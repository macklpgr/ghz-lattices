# Random lattice representatives for repeated GHZ

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/ghz-lattices/releases/tag/v1.0.1)

For $n$ parallel copies of the classical GHZ game we construct strategies winning all rounds with probability at least $(K+o(1))(\sqrt{3}/2)^n/\sqrt n$, where $K=1.5250625\ldots$. Each player chooses a nearest point in a shifted lattice coset. Among all rankings of points fixed before sampling a Haar random lattice and uniform shifts, this rule attains the optimal first two terms in expectation. The proof uses a two-moment estimate for the volume of triples of coset representatives that sum to zero. The same construction gives sets of integer pairs with many distinct differences.

## Changes since [v1.0.0](https://github.com/macklpgr/ghz-lattices/releases/tag/v1.0.0)

Expanded the measure-theoretic and second-moment arguments and clarified optimality over predetermined rankings. Added references on parity recovery and random Voronoi cells.

## Scope and verification

The leading constant is about 4.966 times that of the ball lower bound in Chandler, Section 2, and Zong, equation (7). The exponential rate and power of the dimension stay the same. The integer reduction uses parity recovery as in [Zong’s earlier note](https://github.com/singletaps/ghz-sum-difference) and [subsequent paper](https://arxiv.org/abs/2612.32114).

Theorem 2 controls the error after averaging over shifts and questions. The players may fix a list of at most $e^{\alpha n/2}$ systems before sampling the lattice, with $\alpha$ as in Theorem 2. They may then select a system after seeing the lattice and before drawing the shifts. The estimate gives no upper bound for arbitrary strategies. A [companion paper](https://github.com/macklpgr/ghz-repetition) gives an unrestricted upper bound by an entropy argument.

Run `python3 -B check/constants.py` from the repository root and compare with [the recorded output](check/output.txt). This prints the constants and checks two exact ball volume formulas at selected odd dimensions. Decimal comparisons are numerical diagnostics.

From `lean`, run `lean -j 2 -DwarningAsError=true Area.lean` using Lean 4.37.1. The kernel checks integer parity and recovery, the normalized triangle area inequality, and two polynomial identities used in the expansion. The full asymptotic argument is on paper.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean verifies the modular win test, nearest-point existence, conditional win integral, bounds for question-dependent rankings and the integer-pair construction. General rankings assume almost-everywhere uniqueness. The next proof derives the leading constant under explicit distributional assumptions. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Given the spherical projection law and normalized lattice ensembles satisfying the one-sided avoidance estimate, Lean proves that for each $c<K$ all sufficiently large dimensions admit a nearest-representative strategy winning more than $c(2\sqrt{3})^n/\sqrt{n}$ inputs. It also gives the integer-pair construction. The ensemble hypotheses, correction term, concentration and ranking optimality remain outside Lean.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the mathematics and wrote the paper and verification code under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/ghz-lattices/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
