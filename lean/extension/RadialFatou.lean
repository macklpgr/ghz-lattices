import AngleLimit

open Real Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

def cost (L δ s : ℝ) : ℝ≥0∞ :=
  if s ≤ L then ENNReal.ofReal (exp (-s) - δ) else 0

def jac (u v w t : ℝ) := exp ((2*log w-log u-log v)*t) / w

def pref (n : ℕ) := (1 - (n:ℝ)⁻¹) / √(2*π) / g^3

def weight (n : ℕ) (u v w : ℝ) :=
  exp (log (shape u v w (n:ℝ)⁻¹) * (((n:ℝ)-3)/2))

def kernel (L δ : ℝ) (n : ℕ) (u v w : ℝ) : ℝ≥0∞ :=
  if cosine u v w (n:ℝ)⁻¹ ^ 2 < 1 then
    ENNReal.ofReal (pref n * jac u v w (n:ℝ)⁻¹ * weight n u v w) *
      cost L δ (u+v+w)
  else 0

def gammaTerm (u : ℝ) := exp (-u) * u ^ ((2:ℝ)/3 - 1)

def density (u : ℝ) := ENNReal.ofReal (gammaTerm u)

def coeff := 1 / √(2*π) / g^3

lemma density_integral : (∫⁻ u in Ioi (0 : ℝ), density u) =
    ENNReal.ofReal (Gamma (2/3)) := by
  have hp : (0:ℝ) < 2/3 := by norm_num
  rw [Gamma_eq_integral hp, ofReal_integral_eq_lintegral_ofReal (GammaIntegral_convergent hp)]
  · rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    change 0 ≤ exp (-u) * u ^ ((2:ℝ)/3 - 1)
    positivity

private lemma combine {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    coeff * (1/w) * exp ((2*log w-log u-log v)/3) * exp (-(u+v+w)) =
      coeff * gammaTerm u * gammaTerm v * gammaTerm w := by
  unfold gammaTerm
  rw [rpow_def_of_pos hu, rpow_def_of_pos hv, rpow_def_of_pos hw,
    show 1/w = exp (-log w) by rw [exp_neg, exp_log hw, one_div]]
  simp only [mul_assoc, ← exp_add]
  ring_nf

lemma kernel_limit (L δ : ℕ → ℝ) (hl : Tendsto L atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0)) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun n => kernel (L n) (δ n) n u v w) atTop
      (𝓝 (ENNReal.ofReal coeff * density u * density v * density w)) := by
  have hi := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc := ((cos_deriv u v w).continuousAt.tendsto.comp hi).pow 2
  rw [cos_zero] at hc
  have hj : Tendsto (fun n : ℕ => jac u v w (n:ℝ)⁻¹) atTop (𝓝 (1/w)) := by
    simpa [jac] using ((hi.const_mul (2*log w-log u-log v)).rexp.div_const w)
  have hp : Tendsto pref atTop (𝓝 coeff) := by
    unfold pref
    simpa [coeff] using (((hi.const_sub 1).div_const (√(2*π))).div_const (g^3))
  have h := ENNReal.tendsto_ofReal (((hp.mul hj).mul (shape_limit u v w)).mul
    (hd.const_sub (exp (-(u+v+w)))))
  rw [sub_zero, combine hu hv hw] at h
  have hg := g_pos
  have ho : 0 ≤ coeff := by unfold coeff; positivity
  have h₁ : 0 ≤ gammaTerm u := by unfold gammaTerm; positivity
  have h₂ : 0 ≤ gammaTerm v := by unfold gammaTerm; positivity
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ho] at h
  apply h.congr'
  filter_upwards [hl.eventually (eventually_ge_atTop (u+v+w)),
    hc.eventually (gt_mem_nhds (show (-1/2:ℝ)^2 < 1 by norm_num)),
    eventually_ge_atTop 1] with n hn hz hn'
  change cosine u v w (n:ℝ)⁻¹ ^ 2 < 1 at hz
  rw [kernel, ite_eq_left hz, cost, ite_eq_left hn, ENNReal.ofReal_mul]
  · rfl
  · have hnn : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hpos := sub_nonneg.mpr (inv_le_one_of_one_le₀ hnn)
    unfold pref jac
    positivity

def radialBound (L δ : ℝ) (n : ℕ) :=
  ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ∫⁻ w in Ioi (0 : ℝ), kernel L δ n u v w

lemma kernel_measurable (L δ : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ => kernel L δ n p.1 p.2.1 p.2.2) := by
  unfold kernel cosine cost jac weight shape
  unfold cosine
  apply Measurable.ite
  · apply measurableSet_lt <;> fun_prop
  · apply Measurable.mul
    · fun_prop
    apply Measurable.ite
    · apply measurableSet_le <;> fun_prop
    · fun_prop
    · exact measurable_const
  · exact measurable_const

abbrev positiveLine := (volume : Measure ℝ).restrict (Ioi 0)

theorem radial_liminf (L δ : ℕ → ℝ) (hl : Tendsto L atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0)) :
    ENNReal.ofReal K ≤ liminf (fun n => radialBound (L n) (δ n) n) atTop := by
  let ν := positiveLine.prod (positiveLine.prod positiveLine)
  let f := fun n (p : ℝ × ℝ × ℝ) => kernel (L n) (δ n) n p.1 p.2.1 p.2.2
  have hm (n : ℕ) : Measurable (f n) := kernel_measurable _ _ _
  have split (n : ℕ) : (∫⁻ p, f n p ∂ν) = radialBound (L n) (δ n) n := by
    rw [lintegral_prod _ (hm n).aemeasurable]
    apply lintegral_congr
    intro u
    exact lintegral_prod _ (((hm n).comp (measurable_const.prodMk measurable_id)).aemeasurable)
  simp_rw [← split]
  refine le_trans ?_ (lintegral_liminf_le hm)
  have hm' : Measurable (fun p => liminf (fun n => f n p) atTop) :=
    Measurable.liminf hm
  rw [lintegral_prod _ hm'.aemeasurable]
  have hg := g_pos
  have hc : 0 ≤ coeff := by unfold coeff; positivity
  have hp := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 2/3)
  rw [show K = coeff * Gamma (2/3) * Gamma (2/3) * Gamma (2/3) by unfold K coeff; ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hc, ← density_integral]
  have eq (a : ℝ≥0∞) :
      a * (∫⁻ u, density u ∂positiveLine) * (∫⁻ u, density u ∂positiveLine) *
        (∫⁻ u, density u ∂positiveLine) =
      ∫⁻ u, ∫⁻ v, ∫⁻ w, a * density u * density v * density w ∂positiveLine
        ∂positiveLine ∂positiveLine := by
    have dm : Measurable density := by unfold density gammaTerm; fun_prop
    have H (b : ℝ≥0∞) := lintegral_const_mul (μ := positiveLine) b dm
    have T : (∫⁻ u, density u ∂positiveLine) ≠ ⊤ := by
      rw [positiveLine, density_integral]; exact ENNReal.ofReal_ne_top
    simp only [H, lintegral_mul_const' _ _ T]
  rw [eq _]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hmu : Measurable (fun y => liminf (fun n => f n (u,y)) atTop) :=
    hm'.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hmu.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  exact (kernel_limit L δ hl hd hu hv hw).liminf_eq.ge

#print axioms radial_liminf
end GHZ.Radial
