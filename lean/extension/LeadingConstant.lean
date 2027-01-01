import OpenAvoidance

open Real Filter MeasureTheory Set Metric
open scoped ENNReal

noncomputable section
namespace GHZ.Radial

/-- A random basis in units where the unit ball has volume one. -/
structure Experiment (n : ℕ) where
  X : Type
  [normed : NormedAddCommGroup X]
  [innerSpace : InnerProductSpace ℝ X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  [finite : FiniteDimensional ℝ X]
  μ : Measure X
  [haar : μ.IsAddHaarMeasure]
  unit : μ (ball 0 1) = 1
  axis : SphereLaw μ n
  Ω : Type
  [events : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  B : Ω → (Fin n → ℝ) ≃L[ℝ] X
  measurable : ∀ k, Measurable (fun a => lattice (B a) k)
  covolume : ∀ a, μ (cell (B a)) = 1

attribute [local instance] Experiment.normed Experiment.innerSpace Experiment.meas
  Experiment.borel Experiment.finite Experiment.haar Experiment.events Experiment.prob

variable {n : ℕ}

def Experiment.valid (D : Experiment n) (R ε : ℝ) := OpenVoid D.μ D.P D.B R ε

def Experiment.mean (D : Experiment n) := ∫⁻ a, tripleMass (D.B a) D.μ ∂D.P

def Experiment.count (D : Experiment n) (a : D.Ω) (s t : D.X) :=
  nearestCount (D.B a) s t

lemma Experiment.dimension (D : Experiment n) : Module.finrank ℝ D.X = n := by
  obtain ⟨a,_⟩ := nonempty_of_measure_ne_zero (show D.P univ ≠ 0 by simp)
  simpa using (D.B a).toLinearEquiv.finrank_eq.symm

/-- For each c below the leading constant, a fixed test of the void
probabilities suffices, uniformly over all experiments in large dimensions. -/
theorem nearest_constant {c : ℝ} (hc : c < K) :
    ∃ R ε : ℝ, 0 < R ∧ 0 < ε ∧ ∀ᶠ m : ℕ in atTop,
      ∀ D : Experiment m, D.valid R ε →
        ENNReal.ofReal c < ENNReal.ofReal (scale m) * D.mean ∧
        ∃ a s t, target m c < (D.count a s t : ℝ) ∧ D.count a s t ≤ N m ∧ N m ≤ W m := by
  obtain ⟨L,ε,hL,hε,he⟩ := fixed_cutoff hc
  refine ⟨2*(L+1), ε, by positivity, hε, ?_⟩
  filter_upwards [he, eventually_gt_atTop 1] with m hm hn
  intro D hv
  have hn' : 1 < (m:ℝ) := by exact_mod_cast hn
  have hp := polar_of_sphere (by omega : m ≠ 0) D.dimension D.unit D.axis
  have h := hm.trans_le (scaled_lower hn' D.dimension D.unit hp D.measurable
    (closed_void hv))
  have hf (a : D.Ω) : ∃ F, IsAddFundamentalDomain (lattice (D.B a)).range F D.μ ∧
      D.μ F = 1 := ⟨cell (D.B a), (voronoi (D.B a)).fundamental D.μ, D.covolume a⟩
  exact ⟨h, rounded hn' hf h⟩

/-- Even the ensemble can depend on the prescribed bounded volume and error. -/
def VoidExperiments : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ m : ℕ in atTop, ∃ D : Experiment m, D.valid R ε

theorem ghz_lower (H : VoidExperiments) {c : ℝ} (hc : c < K) :
    ∀ᶠ m : ℕ in atTop,
      target m c < (N m : ℝ) ∧ N m ≤ W m ∧
      (∃ D : Experiment m, ∃ a s t, target m c < (D.count a s t : ℝ)) ∧
      ∃ S : Finset (ℤ × ℤ), PairBounds m (N m) S := by
  obtain ⟨R,ε,hR,hε,he⟩ := nearest_constant hc
  filter_upwards [he, H R ε hR hε] with m hm hd
  obtain ⟨D,hD⟩ := hd
  obtain ⟨a,s,t,hwin,hn,hw⟩ := (hm D hD).2
  exact ⟨hwin.trans_le (Nat.cast_le.mpr hn), hw, ⟨D,a,s,t,hwin⟩, integer_pairs m⟩

#print axioms nearest_constant
#print axioms ghz_lower
end GHZ.Radial

namespace GHZ.Radial
open Real Filter

/-- Probability form of the leading lower bound for the game. -/
theorem win_probability (H : VoidExperiments) {c : ℝ} (hc : c < K) :
    ∀ᶠ n : ℕ in atTop, c * g^n / √(n:ℝ) < (W n : ℝ) / 4^n := by
  filter_upwards [ghz_lower H hc] with n hn
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 4^n)]
  have he : c * g^n / √(n:ℝ) * 4^n = target n c := by
    rw [target, show 2 * √3 = g * 4 by unfold g; ring, mul_pow]
    ring
  rw [he]
  exact hn.1.trans_le (Nat.cast_le.mpr hn.2.1)

#print axioms win_probability
end GHZ.Radial
