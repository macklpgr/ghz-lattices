import AngleChange
import VoidSelection

open Real Filter MeasureTheory Set Metric
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

variable {n : ℕ} {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- The two-radius and cosine law in units where the unit ball has mass one.
The test is arbitrary and involves no lattice. -/
def PolarLaw (μ : Measure E) (n : ℕ) : Prop :=
  ∀ F : ℝ → ℝ → ℝ → ℝ≥0∞, Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) →
  (∫⁻ x, ∫⁻ y, F (‖x‖^n) (‖y‖^n) (‖-x-y‖^n) ∂μ ∂μ) =
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ∫⁻ z : ℝ,
      angleDensity n z * F u v (thirdVol n u v z)

variable {μ : Measure E} {P : Measure Ω} {B : Ω → (Fin n → ℝ) ≃L[ℝ] E} {L δ : ℝ}
  [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [IsProbabilityMeasure P]

theorem scaled_lower (hn : 1 < (n:ℝ)) (hdim : Module.finrank ℝ E = n)
    (hm : μ (ball 0 1) = 1) (hpolar : PolarLaw μ n)
    (hb : ∀ k, Measurable (fun a => lattice (B a) k))
    (h : VoidBound μ P B L δ) :
    radialBound L δ n ≤ ENNReal.ofReal (scale n) * ∫⁻ a, tripleMass (B a) μ ∂P := by
  have hv := expected_lower h hb (obstacle_volume hdim hm)
  have hp := hpolar (fun u v w => cost L δ (u+v+w)) (by
    unfold cost
    apply Measurable.ite
    · apply measurableSet_le <;> fun_prop
    · fun_prop
    · exact measurable_const)
  rw [hp] at hv
  refine le_trans ?_ (mul_le_mul_right hv _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro u
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (angle_lower hn L δ u)

def nearestCount (A : (Fin n → ℝ) ≃L[ℝ] E) (s t : E) :=
  (wins ((voronoi A).player s).answer ((voronoi A).player t).answer
    ((voronoi A).player (-s-t)).answer).card

theorem nearest_average (A : (Fin n → ℝ) ≃L[ℝ] E) {F : Set E}
    (hf : IsAddFundamentalDomain (lattice A).range F μ) :
    (∫⁻ p, (nearestCount A p.1 p.2 : ℝ≥0∞) ∂(μ.restrict F).prod (μ.restrict F)) =
      4^n * tripleMass A μ := by
  classical
  let f := fun q : Input n => Function.uncurry (score (voronoi A) (voronoi A) (voronoi A) q)
  have hm (q : Input n) : Measurable (f q) := Domain.score_measurable _ _ _ _
  have he (p : E × E) : (nearestCount A p.1 p.2 : ℝ≥0∞) = ∑ q, f q p := by
    unfold nearestCount wins f Function.uncurry score
    exact (Finset.sum_boole _ _).symm
  simp_rw [he]
  rw [lintegral_finsetSum _ (fun q _ => hm q)]
  have heq (q : Input n) :
      (∫⁻ p, f q p ∂(μ.restrict F).prod (μ.restrict F)) = tripleMass A μ := by
    rw [lintegral_prod _ (hm q).aemeasurable]
    exact nearest_integral A hf q
  simp_rw [heq]
  rw [Finset.sum_const, Finset.card_univ, input_count, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma extract_lt {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (hm : ν univ = 1) (f : X → ℝ≥0∞) {c r : ℝ≥0∞}
    (hr : r ≠ ⊤) (h : c < r * ∫⁻ x, f x ∂ν) : ∃ x, c < r * f x := by
  rw [← lintegral_const_mul' _ _ hr] at h
  by_contra! he
  refine (not_le.mpr h) ((lintegral_mono (g := fun _ => c) he).trans ?_)
  rw [lintegral_const, hm, mul_one]


def target (n : ℕ) (c : ℝ) := c * (2 * √3)^n / √(n:ℝ)

theorem rounded {c : ℝ} (hn : 1 < (n:ℝ))
    (hf : ∀ a, ∃ F, IsAddFundamentalDomain (lattice (B a)).range F μ ∧ μ F = 1)
    (h : ENNReal.ofReal c < ENNReal.ofReal (scale n) * ∫⁻ a, tripleMass (B a) μ ∂P) :
    ∃ a s t, target n c < (nearestCount (B a) s t : ℝ) ∧
      nearestCount (B a) s t ≤ N n ∧ N n ≤ W n := by
  have hp : (0:ℝ) < n := by linarith
  have hg := g_pos
  have hs : 0 < scale n := by unfold scale; positivity
  obtain ⟨a, ha⟩ := extract_lt (show P univ = 1 by simp) (fun a => tripleMass (B a) μ)
    ENNReal.ofReal_ne_top h
  obtain ⟨F, hF, hm⟩ := hf a
  have he := ENNReal.mul_lt_mul_right (show (4:ℝ≥0∞)^n ≠ 0 by positivity)
    (by finiteness) ha
  rw [mul_left_comm _ (ENNReal.ofReal (scale n)), ← nearest_average _ hF] at he
  have hv : ((μ.restrict F).prod (μ.restrict F)) univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp [hm]
  obtain ⟨⟨s,t⟩, ht⟩ := extract_lt hv (fun p => (nearestCount (B a) p.1 p.2 : ℝ≥0∞))
    ENNReal.ofReal_ne_top he
  refine ⟨a,s,t,?_,?_,N_le_W n⟩
  · have iden : (4:ℝ≥0∞)^n * ENNReal.ofReal c =
        ENNReal.ofReal (scale n) * ENNReal.ofReal (target n c) := by
      rw [← ENNReal.ofReal_mul hs.le,
        show scale n * target n c = 4^n * c by
          rw [target, scale, show 2 * √3 = 4*g by unfold g; ring, mul_pow]
          field_simp,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    rw [iden] at ht
    by_contra! hbad
    apply (not_le.mpr ht)
    apply mul_le_mul_right
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hbad
  · unfold nearestCount
    rw [nearest_wins (B a) s t _ _ _ (voronoi_nearest _ _) (voronoi_nearest _ _)
      (voronoi_nearest _ _)]
    exact exact_le_N _ _ _

theorem K_pos : 0 < K := by
  have hp := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 2/3)
  have hg := g_pos
  unfold K
  positivity

/-- The quantifier over the experiment is inside the dimension bound. -/
theorem sharp_nearest (L δ : ℕ → ℝ) (hl : Tendsto L atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0)) {c : ℝ} (hk : c < K) :
    ∀ᶠ m : ℕ in atTop, ∀ {X A : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace A] [FiniteDimensional ℝ X]
      (ν : Measure X) [ν.IsAddHaarMeasure] (Q : Measure A) [IsProbabilityMeasure Q]
      (D : A → (Fin m → ℝ) ≃L[ℝ] X),
      Module.finrank ℝ X = m → ν (ball 0 1) = 1 → PolarLaw ν m →
      (∀ k, Measurable (fun a => lattice (D a) k)) →
      VoidBound ν Q D (L m) (δ m) →
      (∀ a, ∃ F, IsAddFundamentalDomain (lattice (D a)).range F ν ∧ ν F = 1) →
      ENNReal.ofReal c < ENNReal.ofReal (scale m) * (∫⁻ a, tripleMass (D a) ν ∂Q) ∧
      ∃ a s t, target m c < (nearestCount (D a) s t : ℝ) ∧
        nearestCount (D a) s t ≤ N m ∧ N m ≤ W m := by
  have he := eventually_lt_of_lt_liminf
    (((ENNReal.ofReal_lt_ofReal_iff K_pos).mpr hk).trans_le (radial_liminf L δ hl hd))
  filter_upwards [he, eventually_gt_atTop 1] with m hm hn
  intro X A _ _ _ _ _ _ ν _ Q _ D hdim hu hpolar hb hv hf
  have hn' : 1 < (m:ℝ) := by exact_mod_cast hn
  have h := hm.trans_le (scaled_lower hn' hdim hu hpolar hb hv)
  exact ⟨h, rounded hn' hf h⟩

#print axioms scaled_lower
#print axioms nearest_average
#print axioms rounded
#print axioms sharp_nearest
end GHZ.Radial
