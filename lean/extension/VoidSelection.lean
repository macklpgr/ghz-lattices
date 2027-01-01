import Periods
import RadialFatou
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Real Filter MeasureTheory Set Metric
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

variable {n : ℕ} {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

def avoid (B : Ω → (Fin n → ℝ) ≃L[ℝ] E) (S : Set E) :=
  {a | ∀ k : Vec n, k ≠ 0 → lattice (B a) k ∉ S}

/-- One-sided void law with a volume ceiling. Only unions of six balls are used. -/
def VoidBound (μ : Measure E) (P : Measure Ω) (B : Ω → (Fin n → ℝ) ≃L[ℝ] E)
    (L δ : ℝ) : Prop :=
  ∀ (S : Set E), IsClosed S → (∀ x ∈ S, -x ∈ S) → ∀ s : ℝ, 0 ≤ s → s ≤ L →
    μ S ≤ ENNReal.ofReal (2*s) → ENNReal.ofReal (exp (-s) - δ) ≤ P (avoid B S)

def obstacle (x : E) := closedBall (-x) ‖x‖ ∪ closedBall x ‖x‖

omit [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace E] in
lemma obstacle_symm (x y : E) (hy : y ∈ obstacle x) : -y ∈ obstacle x := by
  rcases hy with h | h
  · right
    simpa [mem_closedBall] using
      (show dist (-y) (- -x) ≤ ‖x‖ by rw [dist_neg_neg]; exact h)
  · left
    simpa [mem_closedBall] using (show dist y x ≤ ‖x‖ from h)

omit [BorelSpace E] [MeasurableSpace E] in
lemma selected_of_avoid (B : (Fin n → ℝ) ≃L[ℝ] E) (x : E)
    (h : ∀ k : Vec n, k ≠ 0 → lattice B k ∉ obstacle x) : x ∈ cell B := by
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have hs : ‖x‖ < ‖lattice B k + x‖ := by
    by_contra! he
    apply h k hk
    left
    simpa [mem_closedBall, dist_eq_norm] using he
  exact ⟨hs.le, fun he => (hs.ne he).elim⟩

variable {μ : Measure E} {P : Measure Ω} {B : Ω → (Fin n → ℝ) ≃L[ℝ] E} {L δ : ℝ}

omit [BorelSpace E] in
lemma joint_lower (h : VoidBound μ P B L δ)
    (hvol : ∀ x : E, μ (obstacle x) ≤ ENNReal.ofReal (2 * ‖x‖^n)) (x y z : E) :
    cost L δ (‖x‖^n + ‖y‖^n + ‖z‖^n) ≤
      P {a | x ∈ cell (B a) ∧ y ∈ cell (B a) ∧ z ∈ cell (B a)} := by
  unfold cost
  split
  next hs =>
    let S := obstacle x ∪ obstacle y ∪ obstacle z
    have hc (w : E) : IsClosed (obstacle w) := isClosed_closedBall.union isClosed_closedBall
    refine (h S (((hc x).union (hc y)).union (hc z)) ?_ _ (by positivity) hs ?_).trans ?_
    · rintro w ((hx|hy)|hz)
      · exact Or.inl (Or.inl (obstacle_symm x w hx))
      · exact Or.inl (Or.inr (obstacle_symm y w hy))
      · exact Or.inr (obstacle_symm z w hz)
    · rw [mul_add, mul_add, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (hvol x) (hvol y))) (hvol z))
    · apply measure_mono
      intro a ha
      exact ⟨selected_of_avoid _ _ (fun k hk he => ha k hk (.inl (.inl he))),
        selected_of_avoid _ _ (fun k hk he => ha k hk (.inl (.inr he))),
        selected_of_avoid _ _ (fun k hk he => ha k hk (.inr he))⟩
  next => exact zero_le

lemma obstacle_volume [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hdim : Module.finrank ℝ E = n) (hm : μ (ball 0 1) = 1) (x : E) :
    μ (obstacle x) ≤ ENNReal.ofReal (2 * ‖x‖^n) := by
  refine (measure_union_le _ _).trans ?_
  rw [Measure.addHaar_closedBall μ _ (norm_nonneg x),
    Measure.addHaar_closedBall μ _ (norm_nonneg x), hdim, hm, mul_one, two_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]

def hit (B : (Fin n → ℝ) ≃L[ℝ] E) (p : E × E) :=
  p.1 ∈ cell B ∧ p.2 ∈ cell B ∧ -p.1-p.2 ∈ cell B

variable [SecondCountableTopology E]

lemma hit_measurable (hm : ∀ k, Measurable (fun a => lattice (B a) k)) :
    MeasurableSet {p : Ω × E × E | hit (B p.1) p.2} := by
  have aux (f : Ω × E × E → E) (hf : Measurable f) :
      MeasurableSet {p | f p ∈ cell (B p.1)} := by
    simp only [cell, mem_ofPred_eq]
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro k
    have hl : Measurable (fun p => ‖lattice (B p.1) k + f p‖) :=
      (((hm k).comp measurable_fst).add hf).norm
    rw [Set.ofPred_and]
    exact (measurableSet_le hf.norm hl).inter ((measurableSet_eq_fun hf.norm hl).imp
      (by by_cases h : 0 ≤ toLex k <;> simp [h]))
  exact (aux (fun p => p.2.1) (by fun_prop)).inter
    ((aux (fun p => p.2.2) (by fun_prop)).inter (aux (fun p => -p.2.1-p.2.2) (by fun_prop)))

variable [SFinite μ]

lemma hit_integral (A : (Fin n → ℝ) ≃L[ℝ] E) :
    (∫⁻ p, {q | hit A q}.indicator (fun _ => (1 : ℝ≥0∞)) p ∂μ.prod μ) = tripleMass A μ := by
  have hm := cell_measurable A
  have hs : MeasurableSet {q | hit A q} :=
    (hm.preimage measurable_fst).inter ((hm.preimage measurable_snd).inter
      (hm.preimage (measurable_fst.neg.sub measurable_snd)))
  rw [lintegral_prod _ (measurable_const.indicator hs).aemeasurable, tripleMass,
    ← lintegral_indicator hm]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ cell A
  · rw [indicator_of_mem hx, ← lintegral_indicator hm]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ cell A
    · rw [indicator_of_mem hy]
      by_cases hz : -x-y ∈ cell A
      · rw [indicator_of_mem hz, indicator_of_mem (show (x,y) ∈ {q | hit A q} from ⟨hx,hy,hz⟩)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (show (x,y) ∉ {q | hit A q} from
          fun h => hz h.2.2)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show (x,y) ∉ {q | hit A q} from
        fun h => hy h.2.1)]
  · simp [indicator, hit, hx]

theorem expected_lower [SFinite P] (h : VoidBound μ P B L δ)
    (hm : ∀ k, Measurable (fun a => lattice (B a) k))
    (hvol : ∀ x : E, μ (obstacle x) ≤ ENNReal.ofReal (2 * ‖x‖^n)) :
    (∫⁻ x, ∫⁻ y, cost L δ (‖x‖^n + ‖y‖^n + ‖-x-y‖^n) ∂μ ∂μ) ≤
      ∫⁻ a, tripleMass (B a) μ ∂P := by
  let F := fun a (p : E × E) => {q | hit (B a) q}.indicator (fun _ => (1 : ℝ≥0∞)) p
  have hf : Measurable (Function.uncurry F) := measurable_const.indicator (hit_measurable hm)
  have fact (a : Ω) : tripleMass (B a) μ = ∫⁻ p, F a p ∂μ.prod μ := (hit_integral _).symm
  simp_rw [fact]
  rw [lintegral_lintegral_swap hf.aemeasurable,
    lintegral_prod _ hf.lintegral_prod_left.aemeasurable]
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro y
  have hs : MeasurableSet {a | hit (B a) (x,y)} :=
    (hit_measurable hm).preimage (measurable_id.prodMk measurable_const)
  change _ ≤ ∫⁻ a, {b | hit (B b) (x,y)}.indicator 1 a ∂P
  rw [lintegral_indicator_one hs]
  exact joint_lower h hvol x y (-x-y)

#print axioms expected_lower
end GHZ.Radial
