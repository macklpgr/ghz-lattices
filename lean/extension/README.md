# Nearest representatives and the leading lower bound

`LeadingConstant.lean` proves the leading lower bound of Theorem 1 and
Section 2 **conditional on two geometric inputs**. Names below are in
`GHZ.Radial` unless qualified. Write

$$
g=\sqrt3/2,\qquad K=\Gamma(2/3)^3/(g^3\sqrt{2\pi}).
$$

For each $c<K$, `nearest_constant` gives fixed $R,\varepsilon>0$ such that
every qualifying experiment in sufficiently large dimension satisfies

$$
\frac{\sqrt n}{g^n}\,\mathbb E\,\mathrm{tripleMass}>c.
$$

It also gives **one lattice and one pair of shifts** whose prescribed
nearest answers win more than $c(2\sqrt3)^n/\sqrt n$ inputs, with win
count at most $N_n\le W_n$. By the released `GHZ.nearest_integral`,
triple mass is the shift-averaged win probability on each input.
`ghz_lower` gives the eventual count bound and the integer-pair conclusion
with $N_n$ distinct differences under `VoidExperiments`. Under the same
hypothesis, `win_probability` states the eventual inequality
$W_n/4^n > c g^n/\sqrt n$ for every $c<K$.

## Inputs

An `Experiment` uses an $n$-dimensional real inner product space with
Borel additive Haar measure $\mu$ normalized to give the unit ball mass
one. A probability space supplies random continuous linear bases $B$.
Each $Bk$ for integer $k$ is measurable, and every tie-broken Voronoi
cell has mass one. The two additional inputs are

* `SphereLaw`. In any fixed unit direction, the projection of normalized
  spherical measure has density
  $\Gamma(n/2)(1-z^2)^{(n-3)/2}/(\sqrt\pi\,\Gamma((n-1)/2))$
  on $(-1,1)$, zero elsewhere.
* `OpenVoid`. For every symmetric open $S$ of mass at most $R$, the
  probability of no **nonzero** lattice point in $S$ is at least
  $e^{-\mu(S)/2}-\varepsilon$. `VoidExperiments` asks for such experiments
  eventually for each fixed $R,\varepsilon>0$. The law can depend on both.

## Proof and limits

`closed_void` uses outer regularity. `expected_lower` applies the
Section 3 avoidance argument to six closed balls and uses Tonelli.
`polar_of_sphere` derives the two-radius formula from the scalar projection
law. In Section 4, `angle_lower` changes cosine to third-side volume,
`angular_lower` uses Gamma log-convexity, and `shape_limit` differentiates
the logarithmic weight. `radial_liminf` uses Fatou and three Euler integrals.
`fixed_cutoff` removes any need for a quantitative convergence rate.

The sphere projection density and existence of the lattice laws
(in particular Kim's estimate) remain external. This proves a one-sided
leading term. The correction term, concentration in Theorem 2 and
optimality over rankings remain outside the proof.

## Question-dependent shifts

`GHZ.common_modular_shifts` and `GHZ.common_exact_shifts` in
`CommonShifts.lean` round the respective Section 2 integrals summed over
inputs. Each gives shifts attaining at least that sum with the specified
local rules. The shifts may differ between the two objectives. These
results need only a fixed basis, exact measurable transversals per local
question, measurable addition and subtraction, and an s-finite
translation-invariant measure with a fundamental domain of mass one.

`GHZ.common_nearest_shifts` specializes to the Borel Voronoi rule. For each
fixed basis, one pair of shifts wins at least $4^n$ times the triple mass.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
