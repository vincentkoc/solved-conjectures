import Green33MixedQuotientTrace
import Green33AbelianBoundedDefect

/-! Full cyclic bases at multiples of 4p for every prime p equal to
three modulo four. -/
namespace Green33TraceParity
open Finset Green33ReflectionRigidity Green33CoreSpectrum Green33AbelianDefect
open scoped Pointwise
universe u

/-- The reflected trace lower bound extends to all full abelian bases
with a quotient of order four and any prime factor p = 3 mod 4. -/
theorem prime_mixed_order :
    ∃ L:ℕ,∀ (G:Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      L ≤ A.card → A+A=univ → ∀ h:G→+ZMod 4,Function.Surjective h →
      ∀ p:ℕ,p.Prime → p%4=3 → p∣Fintype.card G →
      Real.sqrt A.card/((p:ℝ)-1)-Real.sqrt (Real.sqrt A.card)/2-6  ≤
        (A.card:ℝ)^2-2*Fintype.card G := by
  have lt:(1:ℝ)/4 < Green33AsymmetricGap.threshold := by
    unfold Green33AsymmetricGap.threshold;linarith only [Real.sqrt_nonneg 41]
  obtain ⟨L,cut⟩:=Green33AsymmetricGap.asymmetric_order.{u} lt
  refine ⟨L,?_⟩
  intro G _ _ _ A large full h four p prime cls dv
  have idx:p=4*(p/4)+3 := by omega
  have odd:Odd p:=⟨2*(p/4)+1,by omega⟩
  let pn:ℕ+:=⟨p,prime.pos⟩
  letI:NeZero p:=⟨prime.ne_zero⟩
  by_cases symm:∃ c,reflectedPart A c=A
  · obtain ⟨c,stable⟩:=symm
    obtain ⟨π,onto⟩:=prime_quotient G prime dv
    have order:Fintype.card (ZMod p)=4*(p/4)+3 := by rw [ZMod.card,←idx]
    have bound:=mixed_quotients A c stable π onto (cyclic_half pn odd) order h four
    simp only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] at bound
    have scale:(p:ℝ)=4*((p/4:ℕ):ℝ)+3:=by exact_mod_cast idx
    rwa [show ((p:ℝ)-1)=4*((p/4:ℕ):ℝ)+2 by linarith only [scale]]
  · have gap:=cut G A large full (not_exists.mp symm)
    change 1/4*(A.card:ℝ)<(A.card:ℝ)^2-2*Fintype.card G at gap
    have den:1 ≤ (p:ℝ)-1:=by exact_mod_cast (show (1:ℤ) ≤ (p:ℤ)-1 by omega)
    have div:=div_le_self (Real.sqrt_nonneg (A.card:ℝ)) den
    have sq:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) A.card)
    nlinarith only [div,gap,sq,sq_nonneg (Real.sqrt A.card-2),Real.sqrt_nonneg (Real.sqrt A.card)]

/-- Every full ordinary basis of Z/qZ at 4p | q incurs the mixed trace
deficit at size k, once k exceeds an absolute cutoff. -/
theorem cyclic_mixed_order : ∃ L:ℕ,∀ {q:ℕ+} (A:Finset (ZMod q)),L ≤ A.card → A+A=univ →
    4∣q.val → ∀ p:ℕ,p.Prime → p%4=3 → p∣q.val →
    Real.sqrt A.card/((p:ℝ)-1)-Real.sqrt (Real.sqrt A.card)/2-6 ≤ (A.card:ℝ)^2-2*q.val := by
  obtain ⟨L,cut⟩:=prime_mixed_order.{0}
  refine ⟨L,?_⟩
  intro q A large full four p prime cls dv
  have bound:=cut (ZMod q) A large full (ZMod.castHom four (ZMod 4)).toAddMonoidHom
    (ZMod.castHom_surjective four) p prime cls (by rwa [ZMod.card])
  rwa [ZMod.card] at bound

#print axioms prime_mixed_order
#print axioms cyclic_mixed_order
end Green33TraceParity
