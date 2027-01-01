import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp

open Real Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

def g : ℝ := √3 / 2

def K : ℝ := Gamma (2/3) ^ 3 / (g ^ 3 * √(2 * π))

def angular (n : ℕ) := Gamma (n / 2 : ℝ) / (√π * Gamma (((n : ℝ) - 1) / 2))

def scale (n : ℕ) := √(n : ℝ) / g ^ n

theorem g_pos : 0 < g := by unfold g; positivity

theorem g_sq : g ^ 2 = 3/4 := by
  rw [g, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

private lemma half_step {x : ℝ} (hx : 0 < x) :
    Gamma (x + 1/2) ≤ √x * Gamma x := by
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx (show 0 < x+1 by linarith)
    one_half_pos one_half_pos (by norm_num)
  rw [show 1/2*x + 1/2*(x+1) = x + 1/2 by ring, Gamma_add_one hx.ne',
    ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_mul hx.le, mul_left_comm,
    ← sq, sq_sqrt (Gamma_pos_of_pos hx).le] at h
  exact h

theorem angular_lower (n : ℕ) (hn : 1 < (n : ℝ)) :
    (1 - (n : ℝ)⁻¹) / √(2*π) ≤ angular n / √(n : ℝ) := by
  have hp : 0 < (n : ℝ) := by linarith
  have hx : 0 < ((n : ℝ)-1)/2 := by linarith
  have H := half_step (show 0 < (n : ℝ)/2 by positivity)
  rw [show (n : ℝ)/2 + 1/2 = (n-1:ℝ)/2 + 1 by ring, Gamma_add_one hx.ne',
    sqrt_div hp.le] at H
  have ha := Gamma_pos_of_pos hx
  rw [angular, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  field_simp at H
  have h := mul_le_mul_of_nonneg_right H (show 0 ≤ √(n:ℝ) * √2 by positivity)
  have he : ∀ a : ℝ, a * √2 * (√(n:ℝ)*√2) = 2*a*√(n:ℝ) := by
    intro a
    linear_combination a * √(n:ℝ) * (sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  rw [he, show 2 * √(n:ℝ) * Gamma ((n:ℝ)/2) * (√(n:ℝ)*√2) =
    2 * n * √2 * Gamma ((n:ℝ)/2) by
      linear_combination 2 * √2 * Gamma ((n:ℝ)/2) * sq_sqrt hp.le] at h
  linarith only [h]

/-- Cosine for the three lengths u^t, v^t, w^t, expressed in log coordinates. -/
def cosine (u v w t : ℝ) :=
  (exp ((2*log w-log u-log v)*t) - exp ((log u-log v)*t) -
    exp ((log v-log u)*t))/2

def shape (u v w t : ℝ) := (1 - cosine u v w t ^ 2) / (3/4)

lemma cos_zero (u v w : ℝ) : cosine u v w 0 = -1/2 := by
  simp [cosine]


lemma shape_zero (u v w : ℝ) : shape u v w 0 = 1 := by
  rw [shape, cos_zero]; norm_num

lemma cos_deriv (u v w : ℝ) :
    HasDerivAt (cosine u v w) ((2*log w-log u-log v)/2) 0 := by
  have lin (a : ℝ) : HasDerivAt (fun t => exp (a*t)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
  convert (((lin (2*log w-log u-log v)).sub (lin (log u-log v))).sub
    (lin (log v-log u))).div_const 2 using 1
  <;> first | rfl | ring

lemma log_shape_deriv (u v w : ℝ) :
    HasDerivAt (fun t => log (shape u v w t)) (2*(2*log w-log u-log v)/3) 0 := by
  have h := (((cos_deriv u v w).pow 2).const_sub 1).div_const (3/4)
  have he := h.log (by norm_num [Pi.pow_apply, cos_zero])
  convert he using 1
  <;> first | rfl | (norm_num [Pi.pow_apply, cos_zero]; ring)

lemma shape_limit (u v w : ℝ) :
    Tendsto (fun n : ℕ => exp (log (shape u v w (n : ℝ)⁻¹) * (((n:ℝ)-3)/2)))
      atTop (𝓝 (exp ((2*log w-log u-log v)/3))) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h := (log_shape_deriv u v w).tendsto_slope_zero_right.comp hi
  simp only [Function.comp_def, zero_add, shape_zero, log_one, sub_zero, smul_eq_mul, inv_inv] at h
  have h' := (log_shape_deriv u v w).continuousAt.tendsto.comp
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [Function.comp_def, shape_zero, log_one] at h'
  convert ((h.sub (h'.const_mul 3)).div_const 2).rexp using 2
  <;> ring_nf

#print axioms shape_limit
#print axioms angular_lower
end GHZ.Radial
