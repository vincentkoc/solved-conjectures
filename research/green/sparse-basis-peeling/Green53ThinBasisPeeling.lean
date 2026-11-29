import Green53GeometricColourDepth

/-! # Logarithmically many colours for bases with bounded row width -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

/-- A deterministic depth bound, depending only on dimension, row width and
the number of bases. -/
noncomputable def depth (B K n : ℕ) : ℕ :=
  let C := peelCost B K
  1+⌈Real.log (n+1)/Real.log ((C:ℝ)/(C-1:ℕ))⌉₊

theorem depth_bound (B K n L : ℕ)
    (geom : L=0 ∨ (peelCost B K)^(L-1) ≤ n*(peelCost B K-1)^(L-1)) :
    L ≤ depth B K n := by
  classical
  let C := peelCost B K
  have hc : 1<C := by dsimp [C,peelCost]; omega
  have cp : 0<(C:ℝ) := by exact_mod_cast (by omega : 0<C)
  have dp : 0<((C-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0<C-1)
  have gap : ((C-1:ℕ):ℝ)<(C:ℝ) := by exact_mod_cast (by omega : C-1<C)
  have pos : 0<Real.log ((C:ℝ)/((C-1:ℕ):ℝ)) := Real.log_pos ((one_lt_div dp).mpr gap)
  rcases L with _|l
  · exact Nat.zero_le _
  rcases geom with bad|bound
  · omega
  simp only [Nat.add_one_sub_one] at bound
  have bound' : C^l ≤ (n+1)*(C-1)^l := bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have realbound : (C:ℝ)^l ≤ ((n:ℝ)+1)*((C-1:ℕ):ℝ)^l := by exact_mod_cast bound'
  have logs := Real.log_le_log (pow_pos cp l) realbound
  rw [Real.log_mul (by positivity) (pow_pos dp l).ne',Real.log_pow,Real.log_pow] at logs
  have le : (l:ℝ) ≤ Real.log ((n:ℝ)+1)/Real.log ((C:ℝ)/((C-1:ℕ):ℝ)) := by
    apply (le_div_iff₀ pos).mpr
    rw [Real.log_div cp.ne' dp.ne',mul_sub]
    linarith only [logs]
  have nat : l ≤ ⌈Real.log ((n:ℝ)+1)/Real.log ((C:ℝ)/((C-1:ℕ):ℝ))⌉₊ := by
    exact_mod_cast le.trans (Nat.le_ceil _)
  simpa [depth,C,Nat.add_comm] using Nat.succ_le_succ nat

theorem thin_orientation (b : I → (J → F) ≃ₗ[F] (J → F)) (B : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B) :
    ∃ (col : J → ℕ) (v : I×J → J),
      (∀ j, col j < depth B (Fintype.card I) (Fintype.card J)) ∧
      oriented (frameSupport b) v col ∧ ∀ j, (fiber v j).card ≤ 2*(B*Fintype.card I) := by
  classical
  let S := frameSupport b
  obtain ⟨L,⟨s⟩,geo⟩ := geometric_schedule S (fun e => row_nonempty (b e.1) e.2) B (Fintype.card I)
    width (internal_frame_rank b) univ
  have same : internalRows S univ=univ := by ext e; simp [internalRows]
  have lim := depth_bound B (Fintype.card I) (Fintype.card J) L (by simpa only [card_univ] using geo)
  refine ⟨s.col,s.pivot,fun j => (s.small j (mem_univ _)).trans_le lim,?_,?_⟩
  · intro e
    exact s.orient e (by rw [same]; exact mem_univ _)
  · intro j
    simpa only [same,fiber] using s.load j
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.depth
#print axioms Green53ThinBasisPeeling.depth_bound
#print axioms Green53ThinBasisPeeling.thin_orientation
