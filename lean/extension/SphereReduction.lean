import SharpNearest
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open Real Filter MeasureTheory Set Metric
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma power_change (hn : n ≠ 0) (G : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(n-1)) * (n * G (r^n))) =
      ∫⁻ u in Ioi (0:ℝ), G u := by
  have hi : (fun r : ℝ => r^n) '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact pow_pos (show 0 < y from hy) n
    · intro hx
      exact ⟨x ^ ((n:ℝ)⁻¹), rpow_pos_of_pos hx _, rpow_inv_natCast_pow (le_of_lt hx) hn⟩
  have hp := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (s := Ioi (0:ℝ))
    measurableSet_Ioi (fun r _ => (hasDerivAt_pow n r).hasDerivWithinAt)
    (fun x hx y _ h => pow_le_pow_left₀ (le_of_lt hx) h n) G
  rw [hi] at hp
  rw [hp]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc, mul_left_comm]

lemma volume_coordinates (hn : n ≠ 0) (hdim : Module.finrank ℝ E = n)
    {f : E → ℝ≥0∞} (hf : Measurable f) (G : ℝ → ℝ≥0∞)
    (hs : ∀ r : ℝ, 0 < r →
      (∫⁻ x, f (r • (x : E)) ∂μ.toSphere) = n * G (r^n)) :
    (∫⁻ x, f x ∂μ) = ∫⁻ u in Ioi (0:ℝ), G u := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (hdim.symm ▸ Nat.pos_of_ne_zero hn)
  let F := fun p : sphere (0:E) 1 × Ioi (0:ℝ) => f (p.2.val • p.1.val)
  have hm : Measurable F := hf.comp (by fun_prop)
  have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun p => f ((homeomorphUnitSphereProd E).symm p).val)
  simp only [Homeomorph.symm_apply_apply] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton,
    hdim] at h
  rw [h]
  change (∫⁻ z, F z ∂μ.toSphere.prod (Measure.volumeIoiPow (n-1))) = _
  rw [lintegral_prod_symm' _ hm, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [← power_change hn G, ← lintegral_subtype_comap measurableSet_Ioi]
  apply lintegral_congr
  intro r
  exact congrArg (ENNReal.ofReal (r.val ^ (n-1)) * ·) (hs r.val r.property)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma third_formula (hn : n ≠ 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (x y : sphere (0:E) 1) :
    ‖-(r • (x:E)) - s • (y:E)‖^n = thirdVol n (r^n) (s^n) (inner ℝ (x:E) (y:E)) := by
  have hx := mem_sphere_zero_iff_norm.mp x.property
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have ha (a : ℝ) (h : 0 < a) : exp (log (a^n)*(n:ℝ)⁻¹) = a := by
    rw [← rpow_def_of_pos (pow_pos h n), pow_rpow_inv_natCast h.le hn]
  unfold thirdVol
  dsimp only
  rw [add_mul, sub_mul, sub_mul, exp_add, exp_sub, exp_sub, ha r hr, ha s hs]
  rw [show -(r • (x:E)) - s • (y:E) = -(r • (x:E) + s • (y:E)) by abel, norm_neg]
  have he : r*s*(2*inner ℝ (x:E) (y:E) + r/s + s/r) =
      ‖r • (x:E) + s • (y:E)‖^2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, hx, hy, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hs.le, real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  rw [he, ← rpow_natCast_mul (norm_nonneg _), show (↑(2:ℕ):ℝ)*(n/2:ℝ) = n by push_cast; ring,
    rpow_natCast]

/-- One scalar projection of the spherical measure, for every fixed unit axis. -/
def SphereLaw (μ : Measure E) (n : ℕ) : Prop :=
  ∀ x : sphere (0:E) 1, ∀ H : ℝ → ℝ≥0∞, Measurable H →
    (∫⁻ y, H (inner ℝ (x:E) (y:E)) ∂μ.toSphere) =
      n * ∫⁻ z : ℝ, angleDensity n z * H z

theorem polar_of_sphere (hn : n ≠ 0) (hdim : Module.finrank ℝ E = n)
    (hu : μ (ball 0 1) = 1) (hs : SphereLaw μ n) : PolarLaw μ n := by
  intro F hf
  let f := fun (x y : E) => F (‖x‖^n) (‖y‖^n) (‖-x-y‖^n)
  have hm : Measurable (Function.uncurry f) :=
    hf.comp (show Measurable (fun p : E × E =>
      (‖p.1‖^n, ‖p.2‖^n, ‖-p.1-p.2‖^n)) by fun_prop)
  apply volume_coordinates hn hdim hm.lintegral_prod_right
  intro r hr
  let G := fun u v => ∫⁻ z : ℝ, angleDensity n z * F u v (thirdVol n u v z)
  have slice (x : sphere (0:E) 1) :
      (∫⁻ y, f (r • (x:E)) y ∂μ) = ∫⁻ v in Ioi (0:ℝ), G (r^n) v := by
    have hx : Measurable (f (r • (x:E))) := hm.comp (measurable_const.prodMk measurable_id)
    apply volume_coordinates hn hdim hx
    intro s hpos
    let H := fun z => F (r^n) (s^n) (thirdVol n (r^n) (s^n) z)
    have hH : Measurable H := by
      have hT : Measurable (thirdVol n (r^n) (s^n)) := by
        unfold thirdVol
        dsimp only
        fun_prop
      exact hf.comp (measurable_const.prodMk (measurable_const.prodMk hT))
    refine Eq.trans ?_ (hs x H hH)
    apply lintegral_congr
    intro y
    unfold f H
    rw [third_formula hn hr hpos, norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp y.property, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hpos.le, mul_one, mul_one]
  simp_rw [slice]
  rw [lintegral_const, Measure.toSphere_apply_univ, hdim, hu, mul_one, mul_comm]

#print axioms volume_coordinates
#print axioms polar_of_sphere
end GHZ.Radial
