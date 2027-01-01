import Representatives
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory
open scoped ENNReal Pointwise

/-!
The modular integral for a fixed question and lattice. We first work with exact
measurable transversals, then construct them for nearest points and complete
almost-everywhere choices for general rankings.
-/

namespace GHZ

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {B : (Fin n → ℝ) ≃L[ℝ] E}

/-- Exactly one translate of every point lies in the measurable set.
The chosen coefficient is data so that it also gives a local answer. -/
structure Domain (B : (Fin n → ℝ) ≃L[ℝ] E) where
  cell : Set E
  measurable : MeasurableSet cell
  pick : E → Vec n
  inside : ∀ x, lattice B (pick x) + x ∈ cell
  unique : ∀ x k, lattice B k + x ∈ cell → k = pick x

namespace Domain

variable (D : Domain B)

noncomputable def rep (x : E) := lattice B (D.pick x) + x

theorem fixed {x : E} (hx : x ∈ D.cell) : D.rep x = x := by
  have he := D.unique x 0 (by simpa using hx)
  rw [rep, ← he, map_zero, zero_add]

theorem periodic (x : E) (k : Vec n) : D.rep (lattice B k + x) = D.rep x := by
  have hin := D.inside (lattice B k + x)
  rw [← add_assoc, ← map_add] at hin
  rw [rep, ← add_assoc, ← map_add, D.unique x _ hin]
  rfl

theorem fundamental (μ : Measure E) : IsAddFundamentalDomain (lattice B).range D.cell μ := by
  apply IsAddFundamentalDomain.mk' D.measurable.nullMeasurableSet
  intro x
  refine ⟨⟨lattice B (D.pick x), D.pick x, rfl⟩, D.inside x, ?_⟩
  rintro ⟨y, k, rfl⟩ hk
  exact Subtype.ext (congrArg (lattice B) (D.unique x k hk))

noncomputable def player (t : E) : Lift n :=
  fromOffsets (fun u => D.pick (point B t (binary u)))

theorem chosen (t : E) (u : Bits n) :
    point B t ((D.player t).val u) = D.rep (point B 0 (binary u) + t) := by
  change point B t (encode u (D.pick (point B t (binary u)))) = _
  rw [point_encode, rep, show point B 0 (binary u) + t = point B t (binary u) by
    simp [point, add_comm], add_comm]

end Domain

theorem total_even (A D C : Lift n) (q : Input n) :
    ∃ k, total A D C q = k + k := by
  refine ⟨fun i => total A D C q i / 2, ?_⟩
  funext i
  have ha := A.residue q.1 i
  have hd := D.residue q.2 i
  have hc := C.residue (third q) i
  simp only [third, bit_val] at hc
  simp only [total, Pi.add_apply]
  omega

omit [MeasurableSpace E] in
theorem pointSum_mem (B : (Fin n → ℝ) ≃L[ℝ] E)
    (s t : E) (A D C : Lift n) (q : Input n) :
    ∃ k, pointSum B s t A D C q = lattice B k := by
  obtain ⟨k, hk⟩ := total_even A D C q
  have he := double_sum B s t A D C q
  rw [hk, map_add] at he
  refine ⟨k, ?_⟩
  calc
    _ = (2 : ℝ)⁻¹ • (pointSum B s t A D C q + pointSum B s t A D C q) := by module
    _ = _ := by rw [he]; module

namespace Domain

variable (D : Domain B)

/-- Each candidate third point is a translate of the actual one.
Uniqueness in its coset turns membership into equality. -/
theorem hit_iff {x y z : E} (hz : z ∈ D.cell) (hs : ∃ l, x + y + z = lattice B l)
    (k : Vec n) :
    lattice B k + lattice B k - x - y ∈ D.cell ↔ x + y + z = lattice B k + lattice B k := by
  obtain ⟨l, hl⟩ := hs
  have he : lattice B k + lattice B k - x - y = lattice B (k + k - l) + z := by
    rw [map_sub, map_add, ← hl]
    module
  constructor
  · intro hm
    have h := D.fixed hm
    rw [he, D.periodic, D.fixed hz] at h
    rw [← he] at h
    rw [h]
    module
  · intro h
    rw [← h, show x + y + z - x - y = z by module]
    exact hz

noncomputable def term (k : Vec n) (x y : E) : ℝ≥0∞ :=
  D.cell.indicator (fun _ => 1) (lattice B k + lattice B k - x - y)

theorem sum_terms {x y z : E} (hz : z ∈ D.cell) (hs : ∃ l, x + y + z = lattice B l) :
    (∑' k, D.term k x y) =
      Set.indicator {v : E | ∃ k, v = lattice B k + lattice B k}
        (fun _ => (1 : ℝ≥0∞)) (x + y + z) := by
  by_cases h : x + y + z ∈ {v : E | ∃ k, v = lattice B k + lattice B k}
  · rw [Set.indicator_of_mem h]
    obtain ⟨k, hk⟩ := h
    rw [tsum_eq_single k]
    · exact Set.indicator_of_mem ((D.hit_iff hz hs k).mpr hk) _
    · intro l hl
      apply Set.indicator_of_notMem
      intro hm
      have he := hk.symm.trans ((D.hit_iff hz hs l).mp hm)
      rw [← map_add, ← map_add] at he
      have he' := (lattice_embedding B).injective he
      apply hl
      funext i
      have hi := congrFun he' i
      simp only [Pi.add_apply] at hi
      omega
  · rw [Set.indicator_of_notMem h]
    exact tsum_eq_zero_iff.mpr (fun k => Set.indicator_of_notMem
      (fun hm => h ⟨k, (D.hit_iff hz hs k).mp hm⟩) _)

end Domain

namespace Domain

variable (D : Domain B) [MeasurableAdd₂ E] {μ : Measure E} [μ.IsAddLeftInvariant]
  {F : Set E}

theorem uniform (hF : IsAddFundamentalDomain (lattice B).range F μ)
    (a : E) (f : E → ℝ≥0∞) :
    (∫⁻ s in F, f (D.rep (a + s)) ∂μ) = ∫⁻ x in D.cell, f x ∂μ := by
  let G := fun x => f (D.rep x)
  have hper (g : (lattice B).range) (x : E) : G (g +ᵥ x) = G x := by
    obtain ⟨y, k, rfl⟩ := g
    exact congrArg f (D.periodic x k)
  have : Countable (lattice B).range := Set.countable_range (lattice B)
  calc
    _ = ∫⁻ x in a +ᵥ F, G x ∂μ :=
      (measurePreserving_vadd a μ).setLIntegral_comp_emb (measurableEmbedding_const_vadd _) G F
    _ = ∫⁻ x in D.cell, G x ∂μ :=
      (hF.vadd_of_comm a).setLIntegral_eq (D.fundamental μ) G hper
    _ = _ := setLIntegral_congr_fun D.measurable (fun _ hx => congrArg f (D.fixed hx))

end Domain

/-- The win indicator of the actual three local answers. -/
noncomputable def score (U V D : Domain B) (q : Input n) (s t : E) : ℝ≥0∞ := by
  classical
  exact if Wins (U.player s).answer (V.player t).answer (D.player (-s-t)).answer q
    then 1 else 0

namespace Domain

variable (U V D : Domain B) (q : Input n)

theorem score_eq (s t : E) :
    score U V D q s t =
      ∑' k, D.term k (U.rep (point B 0 (binary q.1) + s))
        (V.rep (point B 0 (binary q.2) + t)) := by
  classical
  rw [← U.chosen, ← V.chosen]
  have hz : point B (-s-t) ((D.player (-s-t)).val (third q)) ∈ D.cell := by
    rw [D.chosen]
    exact D.inside _
  rw [D.sum_terms hz (pointSum_mem B s t (U.player s) (V.player t) (D.player (-s-t)) q)]
  unfold score
  simp only [Set.indicator, Set.mem_ofPred_eq, modular_iff B s t, pointSum]

variable [MeasurableAdd₂ E] {μ : Measure E} [μ.IsAddLeftInvariant] {F : Set E}

theorem two_shifts (hF : IsAddFundamentalDomain (lattice B).range F μ)
    (a b : E) (f : E → E → ℝ≥0∞) :
    (∫⁻ s in F, ∫⁻ t in F, f (U.rep (a + s)) (V.rep (b + t)) ∂μ ∂μ) =
      ∫⁻ x in U.cell, ∫⁻ y in V.cell, f x y ∂μ ∂μ := by
  simp_rw [V.uniform hF b]
  exact U.uniform hF a (fun x => ∫⁻ y in V.cell, f x y ∂μ)

variable [MeasurableSub₂ E]

omit [MeasurableAdd₂ E] in
theorem term_measurable (k : Vec n) : Measurable (Function.uncurry (D.term k)) :=
  (measurable_const.indicator D.measurable).comp
    ((measurable_const.sub measurable_fst).sub measurable_snd)

theorem modular_integral [SFinite μ] (hF : IsAddFundamentalDomain (lattice B).range F μ) :
    (∫⁻ s in F, ∫⁻ t in F, score U V D q s t ∂μ ∂μ) =
      ∑' k, ∫⁻ x in U.cell, ∫⁻ y in V.cell, D.term k x y ∂μ ∂μ := by
  simp_rw [score_eq]
  rw [U.two_shifts V hF _ _ (fun x y => ∑' k, D.term k x y)]
  have split (x : E) :
      (∫⁻ y in V.cell, ∑' k, D.term k x y ∂μ) =
        ∑' k, ∫⁻ y in V.cell, D.term k x y ∂μ := by
    apply lintegral_tsum
    intro k
    exact ((D.term_measurable k).comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [split]
  exact lintegral_tsum (fun k => (D.term_measurable k).lintegral_prod_right.aemeasurable)

end Domain
end GHZ

namespace GHZ

/-! ## An exact Borel choice including Voronoi boundaries -/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (B : (Fin n → ℝ) ≃L[ℝ] E)

/-- On equal norms prefer the lexicographically least translation coefficient. -/
def cell (B : (Fin n → ℝ) ≃L[ℝ] E) : Set E :=
  {x | ∀ k, ‖x‖ ≤ ‖lattice B k + x‖ ∧
    (‖x‖ = ‖lattice B k + x‖ → 0 ≤ toLex k)}

theorem cell_nearest {x : E} (hx : x ∈ cell B) : Nearest B x := by
  intro k
  simpa only [map_neg, add_comm, sub_eq_add_neg] using (hx (-k)).1

theorem mem_cell_iff (x : E) (k : Vec n) :
    lattice B k + x ∈ cell B ↔
      ∀ l, ‖lattice B k + x‖ ≤ ‖lattice B l + x‖ ∧
        (‖lattice B k + x‖ = ‖lattice B l + x‖ → toLex k ≤ toLex l) := by
  constructor
  · intro h l
    have hh := h (l - k)
    rw [← add_assoc, ← map_add, sub_add_cancel, toLex_sub, sub_nonneg] at hh
    exact hh
  · intro h l
    rw [← add_assoc, ← map_add]
    simpa only [toLex_add, le_add_iff_nonneg_left] using h (l + k)

theorem cell_unique (x : E) : ∃! k, lattice B k + x ∈ cell B := by
  let : FiniteDimensional ℝ E := B.toLinearEquiv.finiteDimensional
  let := FiniteDimensional.proper_real E
  let cost := fun k => ‖lattice B k + x‖
  let S := {k | cost k ≤ ‖x‖}
  have fin : S.Finite := by
    have emb := (Homeomorph.addRight x).isClosedEmbedding.comp (lattice_embedding B)
    have h := (emb.isProperMap.isCompact_preimage (isCompact_closedBall (0 : E) ‖x‖)).finite_of_discrete
    convert h using 1
    ext k
    simp [S, cost, Metric.mem_closedBall, Function.comp_def]
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S cost fin ⟨0, by simp [S, cost]⟩
  have least (k : Vec n) : cost a ≤ cost k := by
    by_cases hk : cost k ≤ ‖x‖
    · exact hmin k hk
    · exact le_trans ha (le_of_not_ge hk)
  let T := {k | cost k = cost a}
  have sub : T ⊆ S := fun k hk => (show cost k = cost a from hk).le.trans ha
  obtain ⟨k, hk, hlex⟩ := Set.exists_min_image T toLex (fin.subset sub) ⟨a, rfl⟩
  change cost k = cost a at hk
  have best (l : Vec n) : cost k ≤ cost l ∧ (cost k = cost l → toLex k ≤ toLex l) :=
    ⟨hk.le.trans (least l), fun he => hlex l (he.symm.trans hk)⟩
  refine ⟨k, (mem_cell_iff B x k).mpr best, ?_⟩
  intro l hl
  have other := (mem_cell_iff B x l).mp hl k
  have he := le_antisymm other.1 (best l).1
  exact toLex.injective (le_antisymm (other.2 he) ((best l).2 he.symm))

variable [MeasurableSpace E] [BorelSpace E]

theorem cell_measurable : MeasurableSet (cell B) := by
  unfold cell
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  have hc : Continuous (fun x : E => ‖lattice B k + x‖) :=
    (continuous_const.add continuous_id).norm
  rw [Set.ofPred_and]
  apply (isClosed_le continuous_norm hc).measurableSet.inter
  exact (isClosed_eq continuous_norm hc).measurableSet.imp (by
    by_cases h : 0 ≤ toLex k <;> simp [h])

noncomputable def voronoi : Domain B where
  cell := cell B
  measurable := cell_measurable B
  pick x := (cell_unique B x).choose
  inside x := (cell_unique B x).choose_spec.1
  unique x k h := (cell_unique B x).choose_spec.2 k h

theorem voronoi_nearest (t : E) (u : Bits n) :
    Nearest B (point B t (((voronoi B).player t).val u)) := by
  rw [Domain.chosen]
  exact cell_nearest B ((voronoi B).inside _)

#print axioms Domain.modular_integral
#print axioms cell_unique
#print axioms voronoi_nearest


section Probability

variable {B} {μ : Measure E} [μ.IsAddLeftInvariant] [SFinite μ] {F : Set E}
  (U V D : Domain B) (q : Input n)

omit [BorelSpace E] in
theorem Domain.rep_measurable [MeasurableAdd₂ E] : Measurable D.rep := by
  intro S hS
  have he : D.rep ⁻¹' S = ⋃ k : Vec n, (fun x => lattice B k + x) ⁻¹' (D.cell ∩ S) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨D.pick x, D.inside x, hx⟩
    · intro hx
      obtain ⟨k, hk, hs⟩ := Set.mem_iUnion.mp hx
      change lattice B k + x ∈ S at hs
      rw [D.unique x k hk] at hs
      exact hs
  rw [he]
  exact MeasurableSet.iUnion fun _ =>
    (D.measurable.inter hS).preimage (measurable_const.add measurable_id)

omit [BorelSpace E] in
theorem Domain.score_measurable [MeasurableAdd₂ E] [MeasurableSub₂ E] :
    Measurable (Function.uncurry (score U V D q)) := by
  change Measurable (fun p : E × E => score U V D q p.1 p.2)
  simp only [Domain.score_eq]
  apply Measurable.tsum
  intro k
  exact (D.term_measurable k).comp
    ((U.rep_measurable.comp (measurable_const.add measurable_fst)).prodMk
      (V.rep_measurable.comp (measurable_const.add measurable_snd)))

def winEvent (U V D : Domain B) (q : Input n) : Set (E × E) :=
  {p | Wins (U.player p.1).answer (V.player p.2).answer
    (D.player (-p.1-p.2)).answer q}

omit [BorelSpace E] in
theorem Domain.win_mass [MeasurableAdd₂ E] [MeasurableSub₂ E]
    (hF : IsAddFundamentalDomain (lattice B).range F μ) :
    ((μ.restrict F).prod (μ.restrict F)) (winEvent U V D q) =
      ∑' k, ∫⁻ x in U.cell, ∫⁻ y in V.cell, D.term k x y ∂μ ∂μ := by
  classical
  have hm := U.score_measurable V D q
  have measurableEvent : MeasurableSet (winEvent U V D q) := by
    have he : winEvent U V D q = Function.uncurry (score U V D q) ⁻¹' {1} := by
      ext p
      simp [winEvent, score, Function.uncurry]
    rw [he]
    exact hm (measurableSet_singleton _)
  have he : (winEvent U V D q).indicator (1 : E × E → ℝ≥0∞) =
      Function.uncurry (score U V D q) := by
    funext p
    by_cases hw : Wins (U.player p.1).answer (V.player p.2).answer
        (D.player (-p.1-p.2)).answer q <;> simp [Set.indicator, winEvent, Function.uncurry, score, hw]
  rw [← lintegral_indicator_one measurableEvent, he, lintegral_prod _ hm.aemeasurable]
  exact U.modular_integral V D q hF

end Probability

#print axioms Domain.win_mass

section NearestIntegral

variable {μ : Measure E} [μ.IsAddLeftInvariant] [SFinite μ] {F : Set E}
  [MeasurableAdd₂ E] [MeasurableSub₂ E]

/-- Unnormalised zero-sum integral of the tie-broken cell. -/
noncomputable def tripleMass (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ x in cell B, ∫⁻ y in cell B, (cell B).indicator (fun _ => 1) (-x-y) ∂μ ∂μ

theorem nearest_integral (hF : IsAddFundamentalDomain (lattice B).range F μ) (q : Input n) :
    (∫⁻ s in F, ∫⁻ t in F, score (voronoi B) (voronoi B) (voronoi B) q s t ∂μ ∂μ) =
      tripleMass B μ := by
  rw [Domain.modular_integral _ _ _ _ hF, tsum_eq_single (0 : Vec n)]
  · simp [Domain.term, voronoi, tripleMass]
  · intro k hk
    have zero (x : E) (hx : x ∈ cell B) (y : E) (hy : y ∈ cell B) :
        (voronoi B).term k x y = 0 := by
      apply Set.indicator_of_notMem
      intro hz
      exact hk (no_nonzero_period B (cell_nearest B hx) (cell_nearest B hy)
        (cell_nearest B hz) k (by module))
    have innerZero (x : E) (hx : x ∈ cell B) :
        (∫⁻ y in cell B, (voronoi B).term k x y ∂μ) = 0 := by
      calc
        _ = ∫⁻ _ in cell B, (0 : ℝ≥0∞) ∂μ :=
          setLIntegral_congr_fun (cell_measurable B) (zero x hx)
        _ = _ := by simp
    calc
      _ = ∫⁻ _ in cell B, (0 : ℝ≥0∞) ∂μ :=
        setLIntegral_congr_fun (cell_measurable B) innerZero
      _ = _ := by simp

omit [MeasurableAdd₂ E] [MeasurableSub₂ E] in
theorem nearest_count (s t : E) :
    (∑ q : Input n, score (voronoi B) (voronoi B) (voronoi B) q s t) ≤ (N n : ℝ≥0∞) := by
  classical
  let A := (voronoi B).player s
  let D := (voronoi B).player t
  let C := (voronoi B).player (-s-t)
  have he : (∑ q : Input n, score (voronoi B) (voronoi B) (voronoi B) q s t) =
      ((wins A.answer D.answer C.answer).card : ℝ≥0∞) := by
    unfold score wins
    exact Finset.sum_boole _ _
  rw [he, nearest_wins B s t A D C (voronoi_nearest B s) (voronoi_nearest B t)
    (voronoi_nearest B (-s-t))]
  exact Nat.cast_le.mpr (exact_le_N A D C)

theorem tripleMass_bound (hF : IsAddFundamentalDomain (lattice B).range F μ)
    (hvol : μ F = 1) :
    (4 : ℝ≥0∞)^n * tripleMass B μ ≤ (N n : ℝ≥0∞) := by
  let f := fun q : Input n => score (voronoi B) (voronoi B) (voronoi B) q
  have hm (q : Input n) : Measurable (Function.uncurry (f q)) :=
    Domain.score_measurable _ _ _ _
  let ν := (μ.restrict F).prod (μ.restrict F)
  have hint (q : Input n) : (∫⁻ p, Function.uncurry (f q) p ∂ν) = tripleMass B μ := by
    rw [lintegral_prod _ (hm q).aemeasurable]
    exact nearest_integral B hF q
  calc
    _ = ∑ _ : Input n, tripleMass B μ := by
      rw [Finset.sum_const, Finset.card_univ, input_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ∑ q : Input n, ∫⁻ p, Function.uncurry (f q) p ∂ν :=
      Finset.sum_congr rfl fun q _ => (hint q).symm
    _ = ∫⁻ p, ∑ q : Input n, Function.uncurry (f q) p ∂ν :=
      (lintegral_finsetSum _ (fun q _ => hm q)).symm
    _ ≤ ∫⁻ _p, (N n : ℝ≥0∞) ∂ν := lintegral_mono fun p => nearest_count B p.1 p.2
    _ = _ := by
      unfold ν
      rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod]
      simp [hvol]

end NearestIntegral

#print axioms nearest_integral
#print axioms tripleMass_bound

end GHZ

namespace GHZ

/-! ## Completing rankings on exceptional cosets -/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : (Fin n → ℝ) ≃L[ℝ] E}

def minima (B : (Fin n → ℝ) ≃L[ℝ] E) (r : E → ℝ) : Set E :=
  {x | ∀ k, r x ≤ r (lattice B k + x)}

def regular (B : (Fin n → ℝ) ≃L[ℝ] E) (S : Set E) : Set E :=
  {x | ∃! k, lattice B k + x ∈ S}

theorem regular_shift (S : Set E) (x : E) (l : Vec n) :
    lattice B l + x ∈ regular B S ↔ x ∈ regular B S := by
  constructor
  · rintro ⟨k, hk, hu⟩
    refine ⟨k + l, by dsimp only; rw [map_add, add_assoc]; exact hk, ?_⟩
    intro j hj
    have he := hu (j - l) (by dsimp only; rw [← add_assoc, ← map_add, sub_add_cancel]; exact hj)
    exact sub_eq_iff_eq_add.mp he
  · rintro ⟨k, hk, hu⟩
    refine ⟨k - l, by dsimp only; rw [← add_assoc, ← map_add, sub_add_cancel]; exact hk, ?_⟩
    intro j hj
    rw [← add_assoc, ← map_add] at hj
    exact eq_sub_iff_add_eq.mpr (hu _ hj)

variable [MeasurableSpace E] [MeasurableAdd₂ E]

theorem minima_measurable {r : E → ℝ} (hr : Measurable r) :
    MeasurableSet (minima B r) := by
  unfold minima
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    measurableSet_le hr (hr.comp (measurable_const.add measurable_id))

theorem regular_measurable {S : Set E} (hs : MeasurableSet S) :
    MeasurableSet (regular B S) := by
  unfold regular ExistsUnique
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (hs.preimage (measurable_const.add measurable_id)).inter (MeasurableSet.iInter ?_)
  intro l
  exact (hs.preimage (measurable_const.add measurable_id)).imp (by
    by_cases h : l = k <;> simp [h])

/-- Replace only whole exceptional cosets, using an arbitrary exact domain as fallback. -/
theorem patch (D : Domain B) {S : Set E} (hs : MeasurableSet S) :
    ∃ U : Domain B, ∀ x ∈ regular B S, (x ∈ U.cell ↔ x ∈ S) := by
  let T := (regular B S ∩ S) ∪ ((regular B S)ᶜ ∩ D.cell)
  have hm := regular_measurable (B := B) hs
  have hex (x : E) : ∃! k, lattice B k + x ∈ T := by
    by_cases h : x ∈ regular B S
    · simp only [T, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, regular_shift, h,
        true_and, not_true_eq_false, false_and, or_false]
      exact h
    · simp only [T, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, regular_shift, h,
        false_and, not_false_eq_true, true_and, false_or]
      exact ⟨D.pick x, D.inside x, D.unique x⟩
  let U : Domain B :=
    ⟨T, (hm.inter hs).union (hm.compl.inter D.measurable),
      fun x => (hex x).choose, fun x => (hex x).choose_spec.1, fun x => (hex x).choose_spec.2⟩
  refine ⟨U, ?_⟩
  intro x hx
  change x ∈ T ↔ _
  simp [T, hx]

variable {μ : Measure E}

structure Ranking (B : (Fin n → ℝ) ≃L[ℝ] E) (μ : Measure E) where
  rank : E → ℝ
  measurable : Measurable rank
  unique_ae : ∀ᵐ x ∂μ, x ∈ regular B (minima B rank)

namespace Ranking

variable (R : Ranking B μ) (D : Domain B)

noncomputable def resolve : Domain B := (patch D (minima_measurable (B := B) R.measurable)).choose

theorem agrees : (R.resolve D).cell =ᵐ[μ] minima B R.rank := by
  filter_upwards [R.unique_ae] with x hx
  exact ((patch D (minima_measurable (B := B) R.measurable)).choose_spec x hx)


variable [μ.IsAddLeftInvariant]

theorem minimizes (u : Bits n) :
    ∀ᵐ s ∂μ, point B s (((R.resolve D).player s).val u) ∈ minima B R.rank := by
  have ha := (measurePreserving_add_left μ (point B 0 (binary u))).quasiMeasurePreserving.ae
    R.unique_ae
  filter_upwards [ha] with s hs
  rw [Domain.chosen]
  have hg := (regular_shift (B := B) (minima B R.rank) _
    ((R.resolve D).pick (point B 0 (binary u) + s))).mpr hs
  exact ((patch D (minima_measurable (B := B) R.measurable)).choose_spec _ hg).mp
    ((R.resolve D).inside _)

variable [MeasurableSub₂ E] [MeasurableNeg E] [μ.IsNegInvariant] [SFinite μ]

/-- The probability formula uses the original minimum sets, even though
the implemented strategy uses completed representatives on exceptional cosets. -/
theorem modular_formula (R₁ R₂ R₃ : Ranking B μ) (q : Input n)
    {F : Set E} (hF : IsAddFundamentalDomain (lattice B).range F μ) :
    ((μ.restrict F).prod (μ.restrict F))
      (winEvent (R₁.resolve D) (R₂.resolve D) (R₃.resolve D) q) =
      ∑' k, ∫⁻ x in minima B R₁.rank, ∫⁻ y in minima B R₂.rank,
        (minima B R₃.rank).indicator (fun _ => (1 : ℝ≥0∞))
          (lattice B k + lattice B k - x - y) ∂μ ∂μ := by
  rw [Domain.win_mass _ _ _ _ hF, Measure.restrict_congr_set (R₁.agrees D),
    Measure.restrict_congr_set (R₂.agrees D)]
  apply tsum_congr
  intro k
  apply lintegral_congr
  intro x
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  have he := (μ.measurePreserving_sub_left (lattice B k + lattice B k - x)).quasiMeasurePreserving.ae
    (R₃.agrees D)
  filter_upwards [he] with y hy
  change (lattice B k + lattice B k - x - y ∈ (R₃.resolve D).cell) ↔
    (lattice B k + lattice B k - x - y ∈ minima B R₃.rank) at hy
  by_cases h : lattice B k + lattice B k - x - y ∈ (R₃.resolve D).cell
  · simp [Domain.term, h, hy.mp h]
  · simp [Domain.term, h, mt hy.mpr h]

#print axioms minimizes
#print axioms modular_formula

end Ranking
end GHZ

namespace GHZ

/-! ## Averaging exact wins with a separate domain per local question -/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {B : (Fin n → ℝ) ≃L[ℝ] E}
  (U V D : Bits n → Domain B)

noncomputable def localLift (s : E) : Lift n where
  val u := ((U u).player s).val u
  valid u := ((U u).player s).valid u

noncomputable def exactScore (q : Input n) (s t : E) : ℝ≥0∞ :=
  (D (third q)).term 0 ((U q.1).rep (point B 0 (binary q.1) + s))
    ((V q.2).rep (point B 0 (binary q.2) + t))

theorem exactScore_eq (q : Input n) (s t : E) :
    exactScore U V D q s t =
      (exactInputs (localLift U s) (localLift V t) (localLift D (-s-t)) : Set (Input n)).indicator
        (fun _ => 1) q := by
  let A := localLift U s
  let L := localLift V t
  let C := localLift D (-s-t)
  have hz : point B (-s-t) (C.val (third q)) ∈ (D (third q)).cell := by
    change point B (-s-t) (((D (third q)).player (-s-t)).val (third q)) ∈ _
    rw [Domain.chosen]
    exact (D (third q)).inside _
  have hit := (D (third q)).hit_iff hz (pointSum_mem B s t A L C q) 0
  have he : lattice B 0 + lattice B 0 - point B s (A.val q.1) - point B t (L.val q.2)
      ∈ (D (third q)).cell ↔ q ∈ exactInputs A L C := by
    rw [hit, map_zero, add_zero, mem_exact, ← exact_iff B s t]
    rfl
  unfold exactScore Domain.term
  rw [← Domain.chosen, ← Domain.chosen]
  change (D (third q)).cell.indicator (fun _ => (1 : ℝ≥0∞))
    (lattice B 0 + lattice B 0 - point B s (A.val q.1) - point B t (L.val q.2)) =
    (exactInputs A L C : Set (Input n)).indicator (fun _ => 1) q
  by_cases h : q ∈ exactInputs A L C
  · rw [Set.indicator_of_mem (he.mpr h), Set.indicator_of_mem (show q ∈
        (exactInputs A L C : Set (Input n)) from h)]
  · rw [Set.indicator_of_notMem (mt he.mp h), Set.indicator_of_notMem (show q ∉
        (exactInputs A L C : Set (Input n)) from h)]

theorem exactScore_bound (s t : E) :
    ∑ q, exactScore U V D q s t ≤ (N n : ℝ≥0∞) := by
  simp_rw [exactScore_eq]
  rw [Finset.sum_indicator_subset _ (Finset.subset_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr (exact_le_N _ _ _)

variable [MeasurableAdd₂ E] [MeasurableSub₂ E] {μ : Measure E} [μ.IsAddLeftInvariant]
  [SFinite μ] {F : Set E}

/-- The sum over all inputs of the zero-period terms is bounded by the
integer-triple maximum, even with question-dependent domains. -/
theorem exact_integral_bound (hF : IsAddFundamentalDomain (lattice B).range F μ)
    (hvol : μ F = 1) :
    (∑ q : Input n, ∫⁻ x in (U q.1).cell, ∫⁻ y in (V q.2).cell,
      (D (third q)).term 0 x y ∂μ ∂μ) ≤ (N n : ℝ≥0∞) := by
  let ν := (μ.restrict F).prod (μ.restrict F)
  let f := fun q => Function.uncurry (exactScore U V D q)
  have hm (q : Input n) : Measurable (f q) :=
    ((D (third q)).term_measurable 0).comp
      (((U q.1).rep_measurable.comp (measurable_const.add measurable_fst)).prodMk
        ((V q.2).rep_measurable.comp (measurable_const.add measurable_snd)))
  calc
    _ = ∑ q, ∫⁻ p, f q p ∂ν := by
      apply Finset.sum_congr rfl
      intro q _
      rw [lintegral_prod _ (hm q).aemeasurable]
      exact ((U q.1).two_shifts (V q.2) hF (point B 0 (binary q.1))
        (point B 0 (binary q.2)) ((D (third q)).term 0)).symm
    _ = ∫⁻ p, ∑ q, f q p ∂ν := (lintegral_finsetSum _ (fun q _ => hm q)).symm
    _ ≤ ∫⁻ _p, (N n : ℝ≥0∞) ∂ν := lintegral_mono fun p => exactScore_bound U V D p.1 p.2
    _ = _ := by
      unfold ν
      rw [lintegral_const, ← Set.univ_prod_univ, Measure.prod_prod]
      simp [hvol]

#print axioms exact_integral_bound

end GHZ
