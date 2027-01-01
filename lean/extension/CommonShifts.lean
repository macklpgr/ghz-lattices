import Periods

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GHZ

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
  {B : (Fin n → ℝ) ≃L[ℝ] E} (U V D : Bits n → Domain B)
  {μ : Measure E} [μ.IsAddLeftInvariant] [SFinite μ] {F : Set E}

omit [InnerProductSpace ℝ E] [MeasurableAdd₂ E] [MeasurableSub₂ E] [μ.IsAddLeftInvariant] in
/-- Maximize over the actual shifts of the prescribed local rules. -/
private theorem round_table (hvol : μ F = 1) (T : E → E → Finset (Input n))
    (f : Input n → E → E → ℝ≥0∞)
    (hm : ∀ q, Measurable (Function.uncurry (f q)))
    (he : ∀ s t, ∑ q, f q s t = ((T s t).card : ℝ≥0∞)) :
    ∃ s t, (∑ q, ∫⁻ x in F, ∫⁻ y in F, f q x y ∂μ ∂μ) ≤ ((T s t).card : ℝ≥0∞) := by
  let R := {k | ∃ s t, (T s t).card = k}
  have hb : BddAbove R := by
    refine ⟨Fintype.card (Input n), ?_⟩
    rintro _ ⟨s,t,rfl⟩
    exact Finset.card_le_univ _
  obtain ⟨s,t,hst⟩ := Nat.sSup_mem (show R.Nonempty from ⟨_,0,0,rfl⟩) hb
  refine ⟨s,t,?_⟩
  let ν := (μ.restrict F).prod (μ.restrict F)
  have h (q : Input n) : (∫⁻ x in F, ∫⁻ y in F, f q x y ∂μ ∂μ) =
      ∫⁻ p, Function.uncurry (f q) p ∂ν := (lintegral_prod _ (hm q).aemeasurable).symm
  simp_rw [h]
  rw [← lintegral_finsetSum _ (fun q _ => hm q), hst]
  refine le_trans (lintegral_mono (g := fun _ => ((sSup R : ℕ) : ℝ≥0∞)) ?_) ?_
  · intro p
    change (∑ q, f q p.1 p.2) ≤ _
    rw [he]
    exact Nat.cast_le.mpr (le_csSup hb ⟨_,_,rfl⟩)
  · unfold ν
    rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [hvol]

/-- A single shift pair realizes at least the full modular integral summed over questions,
even when each local question has its own exact measurable transversal. -/
theorem common_modular_shifts (hF : IsAddFundamentalDomain (lattice B).range F μ)
    (hvol : μ F = 1) :
    ∃ s t, (∑ q : Input n, ∑' k, ∫⁻ x in (U q.1).cell, ∫⁻ y in (V q.2).cell,
        (D (third q)).term k x y ∂μ ∂μ) ≤
      ((wins (localLift U s).answer (localLift V t).answer
        (localLift D (-s-t)).answer).card : ℝ≥0∞) := by
  classical
  let f := fun q : Input n => score (U q.1) (V q.2) (D (third q)) q
  have he (q : Input n) :
      (∑' k, ∫⁻ x in (U q.1).cell, ∫⁻ y in (V q.2).cell, (D (third q)).term k x y ∂μ ∂μ) =
      ∫⁻ s in F, ∫⁻ t in F, f q s t ∂μ ∂μ :=
    (Domain.modular_integral _ _ _ q hF).symm
  simp_rw [he]
  apply round_table hvol _ f (fun _ => Domain.score_measurable _ _ _ _)
  intro s t
  unfold wins
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro q _
  unfold f score
  exact if_congr Iff.rfl rfl rfl

/-- Exact sums can be rounded with the same question-dependent rules.
The chosen shifts may differ from the modular maximizers. -/
theorem common_exact_shifts (hF : IsAddFundamentalDomain (lattice B).range F μ)
    (hvol : μ F = 1) :
    ∃ s t, (∑ q : Input n, ∫⁻ x in (U q.1).cell, ∫⁻ y in (V q.2).cell,
        (D (third q)).term 0 x y ∂μ ∂μ) ≤
      ((exactInputs (localLift U s) (localLift V t) (localLift D (-s-t))).card : ℝ≥0∞) := by
  have he (q : Input n) :
      (∫⁻ x in (U q.1).cell, ∫⁻ y in (V q.2).cell, (D (third q)).term 0 x y ∂μ ∂μ) =
      ∫⁻ s in F, ∫⁻ t in F, exactScore U V D q s t ∂μ ∂μ :=
    ((U q.1).two_shifts (V q.2) hF (point B 0 (binary q.1))
      (point B 0 (binary q.2)) ((D (third q)).term 0)).symm
  simp_rw [he]
  apply round_table hvol _ (exactScore U V D)
  · intro q
    exact ((D (third q)).term_measurable 0).comp
      (((U q.1).rep_measurable.comp (measurable_const.add measurable_fst)).prodMk
        ((V q.2).rep_measurable.comp (measurable_const.add measurable_snd)))
  · intro s t
    simp_rw [exactScore_eq]
    rw [Finset.sum_indicator_subset _ (Finset.subset_univ _), Finset.sum_const,
      nsmul_eq_mul, mul_one]

#print axioms common_modular_shifts
#print axioms common_exact_shifts
end GHZ

namespace GHZ
open MeasureTheory
open scoped ENNReal

/-- For this fixed basis, the tie-broken nearest rule attains its shift average
on a single pair of shifts shared by all inputs. -/
theorem common_nearest_shifts {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E] [MeasurableSub₂ E]
    (B : (Fin n → ℝ) ≃L[ℝ] E) {μ : Measure E} [μ.IsAddLeftInvariant] [SFinite μ] {F : Set E}
    (hF : IsAddFundamentalDomain (lattice B).range F μ) (hvol : μ F = 1) :
    ∃ s t, (4:ℝ≥0∞)^n * tripleMass B μ ≤
      ((wins ((voronoi B).player s).answer ((voronoi B).player t).answer
        ((voronoi B).player (-s-t)).answer).card : ℝ≥0∞) := by
  let U := fun _ : Bits n => voronoi B
  obtain ⟨s,t,he⟩ := common_exact_shifts U U U hF hvol
  refine ⟨s,t,?_⟩
  rw [nearest_wins B s t _ _ _ (voronoi_nearest _ _) (voronoi_nearest _ _)
    (voronoi_nearest _ _)]
  have iden (r : E) : localLift U r = (voronoi B).player r := rfl
  simp_rw [iden] at he
  unfold U Domain.term at he
  simp only [map_zero, add_zero, zero_sub, Finset.sum_const, Finset.card_univ, input_count,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  exact he

#print axioms common_nearest_shifts
end GHZ
