import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
Deterministic reductions in Section 2 of *Random lattice representatives for
repeated GHZ*. A lift stores the integral vector u + 2a for each local question.
All counts below are unnormalised.
-/

namespace GHZ

abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Input (n : ℕ) := Bits n × Bits n
abbrev Strategy (n : ℕ) := Bits n → Bits n

variable {n : ℕ}

def bit (z : ℤ) : Fin 2 := ⟨(z % 2).toNat, by omega⟩

theorem bit_val (z : ℤ) : ((bit z).val : ℤ) = z % 2 := by
  unfold bit
  dsimp
  omega

def parity (z : Vec n) : Bits n := fun i => bit (z i)
def binary (u : Bits n) : Vec n := fun i => (u i).val
def half (z : Vec n) : Vec n := fun i => z i / 2
def encode (u : Bits n) (a : Vec n) : Vec n := binary u + a + a

theorem parity_encode (u : Bits n) (a : Vec n) : parity (encode u a) = u := by
  funext i
  apply Fin.ext
  simp only [parity, encode, binary, Pi.add_apply, bit]
  omega

theorem half_encode (u : Bits n) (a : Vec n) : half (encode u a) = a := by
  funext i
  simp only [half, encode, binary, Pi.add_apply]
  omega

theorem encode_half (z : Vec n) : encode (parity z) (half z) = z := by
  funext i
  simp only [encode, binary, parity, half, Pi.add_apply, bit_val]
  omega

/-- The third question is fixed by the promised even input parity. -/
def third (q : Input n) : Bits n := fun i => bit ((q.1 i).val + (q.2 i).val)

/-- Coordinatewise XOR of the three answers equals OR of the first two questions. -/
def Wins (f g h : Strategy n) (q : Input n) : Prop :=
  ∀ i, ((f q.1 i).val + (g q.2 i).val + (h (third q) i).val) % 2 =
    max (q.1 i).val (q.2 i).val

noncomputable def wins (f g h : Strategy n) : Finset (Input n) := by
  classical
  exact Finset.univ.filter (Wins f g h)

@[simp] theorem mem_wins {f g h : Strategy n} {q : Input n} :
    q ∈ wins f g h ↔ Wins f g h q := by
  classical
  simp [wins]

theorem input_count (n : ℕ) : Fintype.card (Input n) = 4^n := by
  simp [Input, Bits, ← mul_pow]

structure Lift (n : ℕ) where
  val : Bits n → Vec n
  valid : ∀ u, parity (val u) = u

def Lift.answer (A : Lift n) : Strategy n := fun u => parity (half (A.val u))

def fromOffsets (a : Bits n → Vec n) : Lift n :=
  ⟨fun u => encode u (a u), fun u => parity_encode u _⟩

theorem answer_offsets (a : Bits n → Vec n) (u : Bits n) :
    (fromOffsets a).answer u = parity (a u) := by
  simp [fromOffsets, Lift.answer, half_encode]

theorem Lift.residue (A : Lift n) (u : Bits n) (i : Fin n) :
    A.val u i % 2 = (u i).val := by
  rw [← bit_val]
  exact congrArg (fun v : Bits n => ((v i).val : ℤ)) (A.valid u)

def total (A B C : Lift n) (q : Input n) : Vec n :=
  A.val q.1 + B.val q.2 + C.val (third q)

theorem wins_iff_four (A B C : Lift n) (q : Input n) :
    Wins A.answer B.answer C.answer q ↔ ∃ k : Vec n, total A B C q = k + k + (k + k) := by
  have coord (i : Fin n) :
      ((A.answer q.1 i).val + (B.answer q.2 i).val + (C.answer (third q) i).val) % 2 =
        max (q.1 i).val (q.2 i).val ↔ total A B C q i % 4 = 0 := by
    have ha := A.residue q.1 i
    have hb := B.residue q.2 i
    have hc := C.residue (third q) i
    simp only [third, bit_val] at hc
    simp only [Lift.answer, parity, half, total, Pi.add_apply, bit]
    omega
  unfold Wins
  simp_rw [coord]
  constructor
  · intro h
    refine ⟨fun i => total A B C q i / 4, ?_⟩
    funext i
    simp only [Pi.add_apply]
    have := h i
    omega
  · rintro ⟨k, hk⟩ i
    rw [hk]
    simp only [Pi.add_apply]
    omega

#print axioms wins_iff_four

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (B : (Fin n → ℝ) ≃L[ℝ] E)

noncomputable def lattice : Vec n →+ E where
  toFun z := B (fun i => (z i : ℝ))
  map_zero' := by simp; rfl
  map_add' a b := by
    change B (fun i => ((a i + b i : ℤ) : ℝ)) = _
    simp only [Int.cast_add]
    exact B.map_add (fun i => (a i : ℝ)) (fun i => (b i : ℝ))

theorem lattice_embedding : Topology.IsClosedEmbedding (lattice B) := by
  have hc : Topology.IsClosedEmbedding (fun z : Vec n => fun i => (z i : ℝ)) :=
    Topology.IsClosedEmbedding.piMap (fun _ : Fin n => Int.isClosedEmbedding_coe_real)
  exact B.toHomeomorph.isClosedEmbedding.comp hc

noncomputable def point (t : E) (z : Vec n) : E := t + (2 : ℝ)⁻¹ • lattice B z

theorem point_encode (t : E) (u : Bits n) (a : Vec n) :
    point B t (encode u a) = point B t (binary u) + lattice B a := by
  simp only [point, encode, map_add]
  module

/-- Global minimality on the shifted coset, with ties allowed. -/
def Nearest (x : E) : Prop := ∀ k, ‖x‖ ≤ ‖x - lattice B k‖

theorem exists_nearest (t : E) (u : Bits n) :
    ∃ a : Vec n, Nearest B (point B t (encode u a)) := by
  let : FiniteDimensional ℝ E := B.toLinearEquiv.finiteDimensional
  let := FiniteDimensional.proper_real E
  let f := fun a => point B t (binary u) + lattice B a
  have hc : IsClosed (Set.range f) :=
    ((Homeomorph.addLeft _).isClosedEmbedding.comp (lattice_embedding B)).isClosed_range
  obtain ⟨x, ⟨a, rfl⟩, h⟩ := hc.exists_infDist_eq_dist (Set.range_nonempty f) 0
  refine ⟨a, ?_⟩
  rw [point_encode]
  intro k
  have hle : dist 0 (f a) ≤ dist 0 (f (a - k)) :=
    h ▸ Metric.infDist_le_dist_of_mem (Set.mem_range_self (f := f) (a - k))
  simpa only [dist_zero_left, f, map_sub, add_sub_assoc] using hle

theorem nearest_strategy (t : E) :
    ∃ A : Lift n, ∀ u, Nearest B (point B t (A.val u)) := by
  choose a ha using exists_nearest B t
  exact ⟨fromOffsets a, ha⟩

theorem nearest_bound {x : E} (hx : Nearest B x) (k : Vec n) :
    2 * inner ℝ x (lattice B k) ≤ ‖lattice B k‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg x) (hx k) 2
  rw [norm_sub_sq_real] at h
  linarith

theorem no_nonzero_period {x y z : E}
    (hx : Nearest B x) (hy : Nearest B y) (hz : Nearest B z)
    (k : Vec n) (h : x + y + z = lattice B k + lattice B k) : k = 0 := by
  have he := congrArg (fun v => inner ℝ v (lattice B k)) h
  simp only [inner_add_left, real_inner_self_eq_norm_sq] at he
  apply (lattice_embedding B).injective
  rw [map_zero, ← norm_eq_zero]
  nlinarith [nearest_bound B hx k, nearest_bound B hy k, nearest_bound B hz k]

variable (s t : E) (A D C : Lift n) (q : Input n)

noncomputable def pointSum : E :=
  point B s (A.val q.1) + point B t (D.val q.2) + point B (-s-t) (C.val (third q))

theorem double_sum :
    pointSum B s t A D C q + pointSum B s t A D C q = lattice B (total A D C q) := by
  simp only [pointSum, point, total, map_add]
  module

theorem exact_iff :
    pointSum B s t A D C q = 0 ↔ total A D C q = 0 := by
  have he := double_sum B s t A D C q
  constructor
  · intro h
    apply (lattice_embedding B).injective
    rw [← he, h, map_zero, add_zero]
  · intro h
    rw [h, map_zero] at he
    exact (show pointSum B s t A D C q = (2 : ℝ)⁻¹ •
      (pointSum B s t A D C q + pointSum B s t A D C q) by module).trans
      (by rw [he, smul_zero])

theorem modular_iff :
    Wins A.answer D.answer C.answer q ↔
      ∃ k, pointSum B s t A D C q = lattice B k + lattice B k := by
  rw [wins_iff_four]
  have he := double_sum B s t A D C q
  constructor
  · rintro ⟨k, hk⟩
    rw [hk, map_add, map_add] at he
    refine ⟨k, ?_⟩
    calc
      _ = (2 : ℝ)⁻¹ • (pointSum B s t A D C q + pointSum B s t A D C q) := by module
      _ = _ := by rw [he]; module
  · rintro ⟨k, hk⟩
    refine ⟨k, (lattice_embedding B).injective ?_⟩
    rw [← he, hk, map_add, map_add]

theorem nearest_win_iff
    (ha : Nearest B (point B s (A.val q.1)))
    (hd : Nearest B (point B t (D.val q.2)))
    (hc : Nearest B (point B (-s-t) (C.val (third q)))) :
    Wins A.answer D.answer C.answer q ↔ pointSum B s t A D C q = 0 := by
  rw [modular_iff B s t]
  constructor
  · rintro ⟨k, hk⟩
    rw [no_nonzero_period B ha hd hc k hk, map_zero, add_zero] at hk
    exact hk
  · intro h
    exact ⟨0, by rw [h, map_zero, add_zero]⟩

#print axioms nearest_strategy
#print axioms exact_iff
#print axioms modular_iff
#print axioms nearest_win_iff

end Geometry

/-! ## Finite families and game values -/

abbrev Triple (n : ℕ) := Vec n × Vec n × Vec n

def Determines (S : Finset (Triple n)) (p : Triple n → Vec n) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, parity (p x) = parity (p y) → p x = p y

structure Admissible (S : Finset (Triple n)) : Prop where
  zero : ∀ x ∈ S, x.1 + x.2.1 + x.2.2 = 0
  left : Determines S Prod.fst
  middle : Determines S (fun x => x.2.1)
  right : Determines S (fun x => x.2.2)

variable {S : Finset (Triple n)}

theorem Determines.extend {p : Triple n → Vec n} (hp : Determines S p) :
    ∃ A : Lift n, ∀ x ∈ S, A.val (parity (p x)) = p x := by
  classical
  have pick (u : Bits n) : ∃ z, parity z = u ∧ ∀ x ∈ S, parity (p x) = u → z = p x := by
    by_cases h : ∃ y ∈ S, parity (p y) = u
    · obtain ⟨y, hy, rfl⟩ := h
      exact ⟨p y, rfl, fun x hx he => hp y hy x hx he.symm⟩
    · exact ⟨encode u 0, parity_encode u _, fun x hx he => (h ⟨x, hx, he⟩).elim⟩
  choose f hf hg using pick
  exact ⟨⟨f, hf⟩, fun x hx => hg _ x hx rfl⟩

def inputOf (x : Triple n) : Input n := (parity x.1, parity x.2.1)

theorem third_of_zero {x : Triple n} (h : x.1 + x.2.1 + x.2.2 = 0) :
    third (inputOf x) = parity x.2.2 := by
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at hi
  apply Fin.ext
  simp only [third, inputOf, parity, bit]
  omega

theorem Admissible.input_inj (h : Admissible S) : Set.InjOn (inputOf (n := n)) (↑S) := by
  intro x hx y hy he
  have ha := h.left x hx y hy (congrArg Prod.fst he)
  have hb := h.middle x hx y hy (congrArg Prod.snd he)
  have hc := h.right x hx y hy (by
    rw [← third_of_zero (h.zero x hx), ← third_of_zero (h.zero y hy), he])
  exact Prod.ext ha (Prod.ext hb hc)

def exactInputs (A B C : Lift n) : Finset (Input n) :=
  Finset.univ.filter (fun q => total A B C q = 0)

@[simp] theorem mem_exact {A B C : Lift n} {q : Input n} :
    q ∈ exactInputs A B C ↔ total A B C q = 0 := by
  simp [exactInputs]

theorem exact_subset (A B C : Lift n) :
    exactInputs A B C ⊆ wins A.answer B.answer C.answer := by
  intro q hq
  rw [mem_wins, wins_iff_four]
  exact ⟨0, by rw [mem_exact.mp hq, add_zero, add_zero]⟩

theorem Admissible.realize (h : Admissible S) :
    ∃ A B C : Lift n, S.card ≤ (exactInputs A B C).card := by
  obtain ⟨A, ha⟩ := h.left.extend
  obtain ⟨B, hb⟩ := h.middle.extend
  obtain ⟨C, hc⟩ := h.right.extend
  refine ⟨A, B, C, Finset.card_le_card_of_injOn inputOf ?_ h.input_inj⟩
  intro x hx
  change inputOf x ∈ exactInputs A B C
  rw [mem_exact, total, third_of_zero (h.zero x hx)]
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (ha x hx) (hb x hx)) (hc x hx)).trans
    (h.zero x hx)

def selected (A B C : Lift n) (q : Input n) : Triple n :=
  (A.val q.1, B.val q.2, C.val (third q))

theorem exact_family (A B C : Lift n) :
    ∃ T : Finset (Triple n), Admissible T ∧ T.card = (exactInputs A B C).card := by
  let T := (exactInputs A B C).image (selected A B C)
  have recovers : Function.LeftInverse inputOf (selected A B C) := by
    intro q
    simp [selected, inputOf, Lift.valid]
  have det (p : Triple n → Vec n) (D : Lift n) (f : Input n → Bits n)
      (hp : ∀ q, p (selected A B C q) = D.val (f q)) : Determines T p := by
    intro x hx y hy he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    rw [hp, hp, D.valid, D.valid] at he
    rw [hp, hp, he]
  refine ⟨T, ⟨?_, det _ A Prod.fst (fun _ => rfl), det _ B Prod.snd (fun _ => rfl),
    det _ C third (fun _ => rfl)⟩, Finset.card_image_iff.mpr recovers.injective.injOn⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  exact mem_exact.mp hq

def familySizes (n : ℕ) : Set ℕ :=
  {m | ∃ T : Finset (Triple n), Admissible T ∧ T.card = m}

noncomputable def N (n : ℕ) : ℕ := sSup (familySizes n)

noncomputable def W (n : ℕ) : ℕ :=
  sSup {m | ∃ f g h : Strategy n, (wins f g h).card = m}

theorem sizes_bounded (n : ℕ) : BddAbove (familySizes n) := by
  refine ⟨4^n, ?_⟩
  rintro m ⟨T, ht, rfl⟩
  rw [← input_count, ← Finset.card_univ]
  exact Finset.card_le_card_of_injOn inputOf (fun _ _ => Finset.mem_univ _) ht.input_inj

theorem N_attained (n : ℕ) : ∃ T : Finset (Triple n), Admissible T ∧ T.card = N n := by
  let A : Lift n := fromOffsets (fun _ => 0)
  exact Nat.sSup_mem ⟨_, exact_family A A A⟩ (sizes_bounded n)

theorem exact_le_N (A B C : Lift n) : (exactInputs A B C).card ≤ N n :=
  le_csSup (sizes_bounded n) (exact_family A B C)

theorem N_exact (n : ℕ) :
    ∃ A B C : Lift n, (exactInputs A B C).card = N n := by
  obtain ⟨T, ht, he⟩ := N_attained n
  obtain ⟨A, B, C, h⟩ := ht.realize
  exact ⟨A, B, C, le_antisymm (exact_le_N A B C) (he ▸ h)⟩

theorem N_le_W (n : ℕ) : N n ≤ W n := by
  obtain ⟨A, B, C, he⟩ := N_exact n
  rw [← he]
  refine (Finset.card_le_card (exact_subset A B C)).trans ?_
  unfold W
  refine le_csSup ?_ ⟨A.answer, B.answer, C.answer, rfl⟩
  refine ⟨Fintype.card (Input n), ?_⟩
  rintro _ ⟨f, g, h, rfl⟩
  exact Finset.card_le_univ _

section GeometryCounts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (B : (Fin n → ℝ) ≃L[ℝ] E) (s t : E)

noncomputable def zeroSums (A D C : Lift n) : Finset (Input n) := by
  classical
  exact Finset.univ.filter (fun q => pointSum B s t A D C q = 0)

theorem zeroSums_eq (A D C : Lift n) :
    zeroSums B s t A D C = exactInputs A D C := by
  classical
  ext q
  simp [zeroSums, exact_iff]

theorem lattice_maximum :
    IsGreatest {m | ∃ A D C : Lift n, (zeroSums B s t A D C).card = m} (N n) := by
  constructor
  · obtain ⟨A, D, C, h⟩ := N_exact n
    exact ⟨A, D, C, by rw [zeroSums_eq, h]⟩
  · rintro _ ⟨A, D, C, rfl⟩
    rw [zeroSums_eq]
    exact exact_le_N A D C

theorem nearest_wins (A D C : Lift n)
    (ha : ∀ u, Nearest B (point B s (A.val u)))
    (hd : ∀ u, Nearest B (point B t (D.val u)))
    (hc : ∀ u, Nearest B (point B (-s-t) (C.val u))) :
    wins A.answer D.answer C.answer = exactInputs A D C := by
  ext q
  rw [mem_wins, mem_exact, nearest_win_iff B s t A D C q (ha _) (hd _) (hc _), exact_iff]

end GeometryCounts

#print axioms Admissible.realize
#print axioms exact_family
#print axioms N_le_W
#print axioms lattice_maximum
#print axioms nearest_wins

/-! ## Compressing the three projections to integers -/

def diff (x : Triple n) := x.1 - x.2.1

theorem Admissible.diff_inj (h : Admissible S) : Set.InjOn (diff (n := n)) (↑S) := by
  intro x hx y hy he
  have eqs (i : Fin n) :
      x.1 i + x.2.1 i + x.2.2 i = 0 ∧ y.1 i + y.2.1 i + y.2.2 i = 0 ∧
      x.1 i - x.2.1 i = y.1 i - y.2.1 i :=
    ⟨congrFun (h.zero x hx) i, congrFun (h.zero y hy) i, congrFun he i⟩
  have hc : x.2.2 = y.2.2 := by
    apply h.right x hx y hy
    funext i
    apply Fin.ext
    have := eqs i
    simp only [parity, bit]
    omega
  have hab (i : Fin n) : x.1 i = y.1 i ∧ x.2.1 i = y.2.1 i := by
    have := eqs i
    have := congrFun hc i
    omega
  exact Prod.ext (funext fun i => (hab i).1) (Prod.ext (funext fun i => (hab i).2) hc)

/-- Adjust a linear form one vector at a time. Each previously protected
nonzero vector rules out at most one integer coefficient. -/
theorem avoid_zero (T : Finset (Vec n)) :
    ∃ f : Vec n →ₗ[ℤ] ℤ, ∀ x ∈ T, x ≠ 0 → f x ≠ 0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x T _ ih =>
    obtain ⟨f, hf⟩ := ih
    by_cases h : x ≠ 0 ∧ f x = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h.1
      let bad := fun y : Vec n => {k : ℤ | y ≠ 0 ∧ y i + k * f y = 0}
      have fin : (⋃ y ∈ (T : Set (Vec n)), bad y).Finite := by
        apply T.finite_toSet.biUnion
        intro y hy
        apply Set.Subsingleton.finite
        rintro k ⟨hn, hk⟩ l ⟨_, hl⟩
        exact mul_right_cancel₀ (hf y hy hn) (add_left_cancel (hk.trans hl.symm))
      obtain ⟨k, hk⟩ := fin.exists_notMem
      refine ⟨LinearMap.proj i + k • f, ?_⟩
      intro y hy hn
      change y i + k * f y ≠ 0
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [h.2, mul_zero, add_zero]
        exact hi
      · exact fun hz => hk (Set.mem_biUnion hy (show k ∈ bad y from ⟨hn, hz⟩))
    · refine ⟨f, ?_⟩
      intro y hy hn
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact fun he => h ⟨hn, he⟩
      · exact hf y hy hn

theorem separate (T : Finset (Vec n)) :
    ∃ f : Vec n →ₗ[ℤ] ℤ, Set.InjOn f (↑T) := by
  obtain ⟨f, hf⟩ := avoid_zero ((T ×ˢ T).image (fun p => p.1 - p.2))
  refine ⟨f, ?_⟩
  intro x hx y hy he
  by_contra hn
  exact hf (x - y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
    (sub_ne_zero.mpr hn) (by rw [map_sub, he, sub_self])

theorem Determines.card_bound {p : Triple n → Vec n} (hp : Determines S p)
    (g : Vec n → ℤ) : (S.image (fun x => g (p x))).card ≤ 2^n := by
  obtain ⟨A, ha⟩ := hp.extend
  have hs : S.image (fun x => g (p x)) ⊆ Finset.univ.image (fun u => g (A.val u)) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨parity (p x), Finset.mem_univ _, congrArg g (ha x hx)⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  simp [Bits]

def PairBounds (n m : ℕ) (P : Finset (ℤ × ℤ)) : Prop :=
  (P.image Prod.fst).card ≤ 2^n ∧ (P.image Prod.snd).card ≤ 2^n ∧
  (P.image (fun p => p.1 + p.2)).card ≤ 2^n ∧
  (P.image (fun p => p.1 - p.2)).card = m

theorem Admissible.pairs (h : Admissible S) :
    ∃ P : Finset (ℤ × ℤ), PairBounds n S.card P := by
  obtain ⟨f, hf⟩ := separate (S.image diff)
  let pair := fun x : Triple n => (f x.1, f x.2.1)
  refine ⟨S.image pair, ?_⟩
  unfold PairBounds
  simp only [Finset.image_image, Function.comp_def, pair]
  refine ⟨h.left.card_bound f, h.middle.card_bound f, ?_, ?_⟩
  · have hs : S.image (fun x => f x.1 + f x.2.1) = S.image (fun x => -f x.2.2) := by
      apply Finset.image_congr
      intro x hx
      dsimp only
      rw [← map_add, eq_neg_of_add_eq_zero_left (h.zero x hx), map_neg]
    rw [hs]
    exact h.right.card_bound (fun z => -f z)
  · apply Finset.card_image_iff.mpr
    intro x hx y hy he
    apply h.diff_inj hx hy
    apply hf (Finset.mem_image_of_mem diff hx) (Finset.mem_image_of_mem diff hy)
    simpa only [diff, map_sub] using he

theorem integer_pairs (n : ℕ) : ∃ P : Finset (ℤ × ℤ), PairBounds n (N n) P := by
  obtain ⟨T, ht, he⟩ := N_attained n
  rw [← he]
  exact ht.pairs

#print axioms Admissible.diff_inj
#print axioms separate
#print axioms integer_pairs

end GHZ
