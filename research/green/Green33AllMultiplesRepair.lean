import Green33AllCofactorCost
import Green33RealCofactorPadding

/-! Every sufficiently large multiple of M, with the divisor independent
of tolerance, attains the repaired ordinary two-basis coefficient. -/
namespace Green33AllCofactorRepair
open Finset Filter Green33ApproximateCovers
open scoped Pointwise
variable {M : ℕ+}

theorem repaired_strict_ratio (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ N:ℕ+ in atTop,M.val∣N.val→∃ B:Finset (ZMod N),Green33StrictReduction.StrictCover B ∧
      |(B.card:ℝ)/Real.sqrt N-
        ((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)/Real.sqrt M|<ε := by
  classical
  let c:ℝ:=(A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card
  have k : (1:ℝ)≤A.card:=by exact_mod_cast card_pos.mpr nonempty
  have c0 : 0≤c:=by dsimp [c];linarith [Real.sqrt_nonneg ((strictSums A)ᶜ.card:ℝ)]
  obtain ⟨K,caps⟩:=all_cofactor_strict A nonempty missing
  obtain ⟨P₀,all⟩:=eventually_atTop.mp (caps.and (real_cofactor_padding M c c0 K ε eps))
  filter_upwards [eventually_ge_atTop (M*P₀)] with N high
  rintro ⟨p,eq⟩
  have pos : 0<p:=by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,mul_zero] at eq
    exact N.pos.ne' eq
  let P:ℕ+:=⟨p,pos⟩
  have same : N=M*P:=Subtype.ext eq
  subst N
  obtain ⟨⟨B,full,size⟩,b,above,fit,near⟩:=all P (Nat.le_of_mul_le_mul_left high M.pos)
  have small : B.card≤b:=by exact_mod_cast size.trans above
  obtain ⟨T,inc,_,card⟩:=exists_subsuperset_card_eq (subset_univ B) small
    (show b≤(univ:Finset (ZMod (M*P))).card by rw [card_univ,ZMod.card];exact fit)
  refine ⟨T,fun z=> ?_,card ▸ near⟩
  obtain ⟨s,hs,t,ht,ne,eq⟩ := mem_strictSums.mp (show z∈strictSums B by rw [full];exact mem_univ _)
  exact ⟨s,inc hs,t,inc ht,ne,eq⟩

theorem repaired_ratio (A : Finset (ZMod M)) (nonempty : A.Nonempty)
    (missing : 0<(strictSums A)ᶜ.card) (ε : ℝ) (eps : 0<ε) :
    ∀ᶠ N:ℕ+ in atTop,M.val∣N.val→∃ B:Finset (ZMod N),B+B=univ ∧
      |(B.card:ℝ)/Real.sqrt N-
        ((A.card:ℝ)-1+2*Real.sqrt (strictSums A)ᶜ.card)/Real.sqrt M|<ε := by
  filter_upwards [repaired_strict_ratio A nonempty missing ε eps] with N all
  intro divides
  obtain ⟨B,full,cap⟩ := all divides
  refine ⟨B,eq_univ_of_forall (fun z => ?_),cap⟩
  obtain ⟨s,hs,t,ht,_,eq⟩ := full z
  exact mem_add.mpr ⟨s,hs,t,ht,eq⟩

#print axioms repaired_strict_ratio
#print axioms repaired_ratio
end Green33AllCofactorRepair
