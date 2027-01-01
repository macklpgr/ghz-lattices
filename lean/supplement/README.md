# Fixed-lattice reductions for repeated GHZ

Lean proofs for the fixed-lattice arguments in Section 2 of
*Random lattice representatives for repeated GHZ*.
All declarations are in `GHZ`. The two files are self-contained apart from mathlib
and can be checked independently of the paper's earlier `Area.lean`.

## Main result

For a fixed lattice with a fundamental domain of mass one, let $D$ be its
Voronoi cell with lexicographically resolved ties. The proofs give

$$
4^n \int_D\int_D \mathbf{1}_D(-x-y)\,d\mu(y)\,d\mu(x)
\le N_n \le W_n.
$$

Here $N_n$ is the maximum size of a finite integer zero-sum triple family
in which parity determines each projected vector. $W_n$ counts the most
wins achievable by three local strategies on the $4^n$ promised inputs.
See `tripleMass_bound` and `N_le_W`.

## What is checked

**Representatives.lean** uses a real continuous linear equivalence $B$
from real coordinate space to an inner product space, with lattice
$B\mathbb Z^n$. A lift stores $u+2a$ for each local question $u$.
The shifts are $s,t,-s-t$.

- `modular_iff` proves that winning is equivalent to the point sum
  belonging to twice the lattice. `nearest_win_iff` reduces this to zero
  for any nearest choices, including ties.
- `lattice_maximum` shows that arbitrary local lifts at fixed shifts attain
  exactly $N_n$ as their maximum number of zero sums. This allows unrestricted
  representatives. It makes no optimality claim for nearest points.
- `integer_pairs` constructs a finite set of integer pairs with $N_n$ distinct
  differences and at most $2^n$ values each of the first coordinate, second
  coordinate and sum. The proof constructs a separating integer linear form.

**Periods.lean** works with nonnegative integrals. For fixed questions and
minimum sets $D_1,D_2,D_3$, `Ranking.modular_formula` identifies the product
measure of the win event on two shifts in a fundamental domain $F$ with

$$
\sum_{k\in\mathbb Z^n}\int_{D_1}\int_{D_2}
\mathbf{1}_{D_3}(2Bk-x-y)\,d\mu(y)\,d\mu(x).
$$

- `Domain.uniform` derives the change from shifts to representatives using
  periodicity. `Domain.win_mass` proves the formula for exact measurable
  transversals. `patch` fills exceptional cosets from a fallback domain such as
  `voronoi`. `Ranking.minimizes` proves that the resulting choice minimizes
  rank almost everywhere.
- `cell_unique` and `cell_measurable` construct the nearest-point transversal.
  `nearest_integral` proves that all nonzero periods contribute zero.
- `exact_integral_bound` bounds the sum of the zero-period integrals over all
  inputs by $N_n$ for measurable transversals that may vary by local question.

## Hypotheses and limits

The measure is s-finite and translation invariant, with measurable group
operations. The general ranking formula also uses invariance under negation.
$F$ is supplied as a fundamental domain up to null sets. Mass one makes the
shift integral a probability and is required for the displayed count bound.
The nearest cell uses the Borel measurable space.

For general measurable real rankings the proof assumes almost every coset
at the fixed lattice has a unique minimizer. It does not need the sublevel
volume normalization. The random-lattice justification of this hypothesis,
Siegel and Kim estimates, moment bounds, radial optimization and asymptotic
constants remain outside this verification.

## Replay

Use Lean **4.37.1** with prebuilt mathlib and its dependencies at mathlib
revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Set `PROJECT` to the
absolute path of the project containing the built packages. Run the following
from the directory containing these proofs.

```sh
./replay.sh "$PROJECT/.lake/packages"
```

The script uses the installed elan toolchain or an explicit `LEAN_BIN`.
It checks the Lean version and trusts the supplied package revision. It runs
each file with `nice -n 10`, `-j1` and `-DwarningAsError=true`, then removes its
temporary build directory. No Lake invocation or downloads are needed.
The main `#print axioms` reports use only `propext`, `Classical.choice` and
`Quot.sound`.

[Replay transcript](audit.txt) · Developed and checked with OpenAI Codex under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
