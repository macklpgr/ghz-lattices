import RadialFatou

open Real Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

/-- Volume coordinate of the third side by the cosine rule. -/
def thirdVol (n : ℕ) (u v z : ℝ) :=
  let t := (n : ℝ)⁻¹
  (exp ((log u + log v)*t) *
    (2*z + exp ((log u-log v)*t) + exp ((log v-log u)*t))) ^ ((n:ℝ)/2)

lemma vol_cos (u v : ℝ) {w : ℝ} (hw : 0 < w) {n : ℕ} (hn : 0 < (n : ℝ)) :
    thirdVol n u v (cosine u v w (n:ℝ)⁻¹) = w := by
  unfold thirdVol cosine
  dsimp only
  rw [show ∀ a b c : ℝ, 2 * ((a-b-c)/2) + b + c = a by intros; ring,
    ← exp_add, rpow_def_of_pos (exp_pos _), log_exp, ← exp_log hw]
  rw [log_exp]
  congr 1
  field_simp
  ring

lemma deriv_cos (u v t : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun x => cosine u v x t) (jac u v w t * t) w := by
  have h := (((((hasDerivAt_log hw.ne').const_mul 2).sub_const (log u)).sub_const
    (log v)).mul_const t).exp
  convert ((h.sub_const (exp ((log u-log v)*t))).sub_const
    (exp ((log v-log u)*t))).div_const 2 using 1
  · rfl
  unfold jac
  ring

lemma angular_identity {n : ℕ} {u v w : ℝ}
    (hz : cosine u v w (n:ℝ)⁻¹ ^ 2 < 1) :
    (1 - cosine u v w (n:ℝ)⁻¹ ^ 2) ^ (((n:ℝ)-3)/2) =
      (g^n / g^3) * weight n u v w := by
  have hg := g_pos
  have hs : 0 < shape u v w (n:ℝ)⁻¹ := div_pos (sub_pos.mpr hz) (by norm_num)
  rw [show 1 - cosine u v w (n:ℝ)⁻¹ ^ 2 = g^2 * shape u v w (n:ℝ)⁻¹ by
        rw [shape, g_sq]; ring,
    mul_rpow (by positivity) hs.le, rpow_def_of_pos hs, ← rpow_natCast_mul hg.le,
    show (↑(2:ℕ) : ℝ) * (((n:ℝ)-3)/2) = n - 3 by push_cast; ring,
    rpow_sub hg, rpow_natCast, show g ^ (3:ℝ) = g ^ (3:ℕ) by norm_cast]
  rfl

def angleDensity (n : ℕ) (z : ℝ) : ℝ≥0∞ :=
  if z ^ 2 < 1 then ENNReal.ofReal (angular n * (1-z^2) ^ (((n:ℝ)-3)/2)) else 0

lemma pointwise_lower {n : ℕ} (hn : 1 < (n:ℝ)) (L δ u v : ℝ) {w : ℝ} (hw : 0 < w) :
    kernel L δ n u v w ≤ ENNReal.ofReal (jac u v w (n:ℝ)⁻¹ * (n:ℝ)⁻¹) *
      (ENNReal.ofReal (scale n) * (angleDensity n (cosine u v w (n:ℝ)⁻¹) *
        cost L δ (u+v+thirdVol n u v (cosine u v w (n:ℝ)⁻¹)))) := by
  have hp : (0:ℝ) < n := by linarith
  have hg := g_pos
  have hj : 0 < jac u v w (n:ℝ)⁻¹ := by unfold jac; positivity
  have hs : 0 < scale n := by unfold scale; positivity
  have hm : 0 < weight n u v w := exp_pos _
  by_cases hz : cosine u v w (n:ℝ)⁻¹ ^ 2 < 1
  · rw [kernel, ite_eq_left hz, angleDensity, ite_eq_left hz, angular_identity hz,
      vol_cos u v hw hp, ← mul_assoc (ENNReal.ofReal (scale n)), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ angular n / √(n:ℝ) / g^3 * jac u v w (n:ℝ)⁻¹ * weight n u v w := by
        unfold pref
        gcongr ?_ / _ * _ * _
        exact angular_lower n hn
      _ = _ := by
        unfold scale
        field_simp
        rw [sq_sqrt hp.le]
  · simp [kernel, hz]

theorem angle_lower {n : ℕ} (hn : 1 < (n:ℝ)) (L δ u v : ℝ) :
    (∫⁻ w in Ioi (0 : ℝ), kernel L δ n u v w) ≤
      ENNReal.ofReal (scale n) * ∫⁻ z : ℝ, angleDensity n z *
        cost L δ (u+v+thirdVol n u v z) := by
  let f := fun w => cosine u v w (n:ℝ)⁻¹
  let F := fun z => ENNReal.ofReal (scale n) * (angleDensity n z *
    cost L δ (u+v+thirdVol n u v z))
  have hp : (0:ℝ) < n := by linarith
  have hi : InjOn f (Ioi 0) := by
    intro w hw x hx he
    have H := congrArg (thirdVol n u v) he
    unfold f at H
    rwa [vol_cos u v hw hp, vol_cos u v hx hp] at H
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (f '' Ioi 0) F)
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun w hw => (deriv_cos u v (n:ℝ)⁻¹ hw).hasDerivWithinAt) hi]
  apply setLIntegral_mono' measurableSet_Ioi
  intro w hw
  change 0 < w at hw
  rw [abs_of_pos (by unfold jac; positivity)]
  exact pointwise_lower hn L δ u v hw


#print axioms angle_lower
end GHZ.Radial
