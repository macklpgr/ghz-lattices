import SphereReduction

open Real Filter MeasureTheory Set Metric
open scoped ENNReal Topology

noncomputable section
namespace GHZ.Radial

variable {n : ℕ} {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- The only lattice statistic used is a lower bound for void probabilities
of symmetric open sets of bounded volume. -/
def OpenVoid (μ : Measure E) (P : Measure Ω) (B : Ω → (Fin n → ℝ) ≃L[ℝ] E)
    (R ε : ℝ) : Prop :=
  ∀ S : Set E, IsOpen S → (∀ x ∈ S, -x ∈ S) → μ S ≤ ENNReal.ofReal R →
    ENNReal.ofReal (exp (-(μ.real S)/2) - ε) ≤ P (avoid B S)

variable {μ : Measure E} {P : Measure Ω} {B : Ω → (Fin n → ℝ) ≃L[ℝ] E}

omit [BorelSpace E] in
lemma closed_void [μ.OuterRegular] {L ε : ℝ} (h : OpenVoid μ P B (2*(L+1)) ε) :
    VoidBound μ P B L ε := by
  intro S _ hs s hp hle hvol
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (exp (-t) - ε))
      (𝓝[>] s) (𝓝 (ENNReal.ofReal (exp (-s) - ε))) :=
    ENNReal.tendsto_ofReal (((continuous_id.neg.rexp.sub continuous_const).tendsto s).mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show s < L + 1 by linarith))] with t ht hu
  change s < t at ht
  change t < L + 1 at hu
  have htp : 0 < 2*t := by linarith
  obtain ⟨V, hSV, ho, hV⟩ := S.exists_isOpen_lt_of_lt (ENNReal.ofReal (2*t))
    (hvol.trans_lt ((ENNReal.ofReal_lt_ofReal_iff htp).mpr (by linarith)))
  let U := V ∩ (fun x : E => -x) ⁻¹' V
  have hop : IsOpen U := ho.inter (ho.preimage continuous_neg)
  have sym : ∀ x ∈ U, -x ∈ U := by
    intro x hx
    exact ⟨hx.2, by simpa using hx.1⟩
  have hU : μ U ≤ ENNReal.ofReal (2*t) :=
    (measure_mono inter_subset_left).trans hV.le
  have hu' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
  rw [ENNReal.toReal_ofReal htp.le] at hu'
  have hreal : μ.real U ≤ 2*t := hu'
  refine le_trans ?_ ((h U hop sym (hU.trans (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_)
  · exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (exp_le_exp.mpr (by linarith)) ε)
  · apply measure_mono
    intro a ha k hk he
    exact ha k hk ⟨hSV he, hSV (hs _ he)⟩

lemma radial_mono {L L' ε ε' : ℝ} (hl : L ≤ L') (he : ε' ≤ ε) (m : ℕ) :
    radialBound L ε m ≤ radialBound L' ε' m := by
  apply lintegral_mono
  intro u
  apply lintegral_mono
  intro v
  apply lintegral_mono
  intro w
  dsimp only [kernel]
  split
  · apply mul_le_mul_right
    unfold cost
    split
    next h => rw [ite_eq_left (h.trans hl)]; exact ENNReal.ofReal_le_ofReal (by linarith)
    next => exact zero_le
  · exact le_rfl

/-- For any strictly smaller constant, one fixed cutoff and error suffice
for all large dimensions. No uniform quantitative convergence rate is needed. -/
theorem fixed_cutoff {c : ℝ} (hc : c < K) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
      ∀ᶠ m in atTop, ENNReal.ofReal c < radialBound L ε m := by
  by_contra! bad
  have pick (j : ℕ) : ∃ m : ℕ, j ≤ m ∧
      radialBound (j+1) ((j:ℝ)+1)⁻¹ m ≤ ENNReal.ofReal c := by
    have hb := bad ((j:ℝ)+1) ((j:ℝ)+1)⁻¹ (by positivity) (by positivity)
    obtain ⟨m,hm,he⟩ := (hb.and_eventually (eventually_ge_atTop j)).exists
    exact ⟨m,he,hm⟩
  choose N hN hbad using pick
  have existsIndex (m : ℕ) : ∃ j, m ≤ N j := ⟨m,hN m⟩
  let k := fun m => Nat.find (existsIndex m)
  have ht : Tendsto k atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro i
    filter_upwards [eventually_gt_atTop (∑ j ∈ Finset.range i, N j)] with m hm
    by_contra! hk
    exact (not_le.mpr hm) (le_trans (Nat.find_spec (existsIndex m))
      (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)))
  have hL : Tendsto (fun m => (k m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp ht)
  have hl := radial_liminf _ _ hL (tendsto_inv_atTop_zero.comp hL)
  have h := eventually_lt_of_lt_liminf (((ENNReal.ofReal_lt_ofReal_iff K_pos).mpr hc).trans_le hl)
  obtain ⟨j,hj⟩ := ((tendsto_atTop_mono hN tendsto_id).eventually h).exists
  have hk : (k (N j):ℝ) + 1 ≤ (j:ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.find_min' (existsIndex (N j)) le_rfl) 1
  exact (not_le.mpr hj) ((radial_mono hk (inv_anti₀ (by positivity) hk) _).trans (hbad j))


#print axioms closed_void
#print axioms fixed_cutoff
end GHZ.Radial
