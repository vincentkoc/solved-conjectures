import Green33SquareFiberReadout

/-! The simultaneous mask observations imposed by a finite quotient. -/
namespace Green33PolynomialRigidity
open Finset Green33CoreSpectrum Green33SquareRootSieve Green33AbelianDefect
open scoped Pointwise Classical
variable (K:Type*) [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- Every fiber sees the same sign pattern and the same congruence class. -/
def compatible (half:∀ z:K,∃ u,u+u=z) (H k:ℕ) (S:Finset (Freq K)):Prop:=
  ∀ a:K,∃ z:ℤ,(Fintype.card K:ℤ)∣z+k ∧
    ‖(z:ℂ)-(Real.sqrt k:ℂ)*mask (pattern S) a-mask (offset half S) a‖ ≤
      (Fintype.card (Freq K):ℝ)*(((H:ℝ)+6)/2)/Real.sqrt k

/-- Every sufficiently large full ordinary witness at fixed deficit
gives simultaneous observations in any nontrivial odd-order quotient. -/
theorem quotient_compatible (half:∀ z:K,∃ u,u+u=z) (non:1<Fintype.card K) (H:ℕ) :
    ∃ L:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
      (A:Finset G) (π:G→+K),Function.Surjective π → L≤A.card → A+A=univ → A.card^2≤2*Fintype.card G+H →
      ∃ S,compatible K half H A.card S := by
  obtain ⟨R,cut⟩:=reflection_cutoff H
  refine ⟨max R ((H+6)^2),fun G _ _ _ A π onto late full budget=>?_⟩
  obtain ⟨c,stable⟩:=cut G A ((le_max_left ..).trans late) full budget
  let k:=A.card
  have pos:(H:ℝ)+6≤Real.sqrt k:=by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (le_max_right R ((H+6)^2)).trans late
  have mass:(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4+|(A.card:ℝ)-(Real.sqrt k)^2|≤(H:ℝ)+4:=by
    have bg:(A.card:ℝ)^2≤2*Fintype.card G+H:=by exact_mod_cast budget
    simp only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero,
      Real.sq_sqrt (Nat.cast_nonneg k),k,sub_self,abs_zero]
    linarith
  obtain ⟨S,all⟩:=real_readout_congruent A c stable π onto half non _ ((H:ℝ)+4) (by positivity) (by linarith only [pos]) mass
  refine ⟨S,fun a=>?_⟩
  obtain ⟨z,dv,near⟩:=all a
  exact ⟨z,dv,by convert near using 1;ring⟩

#print axioms quotient_compatible
end Green33PolynomialRigidity
