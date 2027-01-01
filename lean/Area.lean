/-
Selected algebra in the random lattice argument. Work with arbitrary
integer representatives in the parity test. The area comparison is
normalized so that XY + YZ + ZX = 3. The last two identities give the
quadratic term of the centered expansion and the sum of squares.
No analysis or probability here.
-/
import Std

namespace LatticeGHZ
open Lean.Grind Std
set_option maxHeartbeats 1500000

theorem parity (u v a b c : Int)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (u + v + ((u+v)%2) + 2*(a+b+c)) % 4 = 0 ↔
      (a+b+c)%2 = max u v := by
  omega

theorem difference (x y z a b c : Int)
    (s : x + y + z = 0) (t : a + b + c = 0)
    (d : x - y = a - b) : z%2 = c%2 ∧ (z = c → x = a ∧ y = b) := by
  omega

variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R]
  [LawfulOrderLT R] [OrderedRing R]
open OrderedRing

theorem normalized_amgm (a b c : R) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c = 3) : a*b*c ≤ 1 := by
  have e : 4 - 4*(a*b*c) = (4-a)*(a-1)^2 + a*(b-c)^2 := by grind
  have h₁ := mul_nonneg (show 0 ≤ 4-a by grind) (sq_nonneg (a := a-1))
  have h₂ := mul_nonneg ha (sq_nonneg (a := b-c))
  grind

theorem product (x y z : R) (hx : 0 ≤ x+y) (hy : 0 ≤ y+z) (hz : 0 ≤ z+x)
    (h : x*y+y*z+z*x = 3) : x*y*z ≤ 1 := by
  by_cases h₁ : x ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg h₁
      (mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ z by grind))
    grind
  by_cases h₂ : y ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg h₂
      (mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ z by grind))
    grind
  by_cases h₃ : z ≤ 0
  · have := mul_nonpos_of_nonpos_of_nonneg h₃
      (mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y by grind))
    grind
  have px : 0 ≤ x := by grind
  have py : 0 ≤ y := by grind
  have pz : 0 ≤ z := by grind
  have := normalized_amgm _ _ _ (mul_nonneg px py) (mul_nonneg py pz)
    (mul_nonneg pz px) h
  have := sq_nonneg (a := x*y*z-1)
  grind

theorem area (x y z : R) (hx : 0 ≤ x+y) (hy : 0 ≤ y+z) (hz : 0 ≤ z+x)
    (h : x*y+y*z+z*x = 3) : 8 ≤ (x+y)*(y+z)*(z+x) := by
  have e : (x+y)*(y+z)*(z+x) = 3*(x+y+z)-x*y*z := by grind
  have a := sq_nonneg (a := x-y)
  have b := sq_nonneg (a := y-z)
  have c := sq_nonneg (a := z-x)
  have s : 3 ≤ x+y+z := by
    by_cases hn : 3 ≤ x+y+z
    · exact hn
    have := mul_pos (show 0 < 3-(x+y+z) by grind) (show 0 < 3+(x+y+z) by grind)
    grind
  have := product x y z hx hy hz h
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem determinant (x y z : R) :
    4*((x+y)*(y+z)) - ((z+x)-(x+y)-(y+z))^2 = 4*(x*y+y*z+z*x) := by
  grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem centered_quadratic (x y z : R) (hc : x+y+z = 0) :
    2*((1-2*x+2*x^2)+(1-2*y+2*y^2)+(1-2*z+2*z^2)) -
    ((1+4*x+8*x^2)+(1+4*y+8*y^2)+(1+4*z+8*z^2)) =
    3 - 4*(x^2+y^2+z^2) := by grind

omit [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem centered_squares (x y z m : R) (hc : x+y+z = 3*m) :
    3*((x-m)^2+(y-m)^2+(z-m)^2) = (x-y)^2+(y-z)^2+(z-x)^2 := by grind

#print axioms centered_quadratic
#print axioms centered_squares
#print axioms parity
#print axioms difference
#print axioms area
#print axioms determinant
end LatticeGHZ
