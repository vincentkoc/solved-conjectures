import Green33SquareOrderProjectedLaws
import Green33SquareOrderRootFactors

/-! Prime quotients force a triangular budget. For an odd root of the order,
one of the two factors then forces a negative mass in a larger odd quotient. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem Profile.prime_budget (m p:ℕ) (P:Profile G (2*m:ℕ)) (size:Fintype.card G=m^2)
    (prime:p.Prime) (odd:Odd p) (div:p∣m):∃ t:ℕ,t*(t+1)=2*m:=by
  let _ : Fact p.Prime:=⟨prime⟩
  obtain ⟨S,card⟩:=quotient_of_size p G (size ▸ div.trans (dvd_pow_self _ (by decide : 2≠0)))
  let Q:=G⧸S
  let _ : Fintype Q:=Fintype.ofFinite Q
  let B:=P.project (QuotientAddGroup.mk' S) (QuotientAddGroup.mk'_surjective S)
  have ct:Fintype.card Q=p:=by rwa [←Nat.card_eq_fintype_card]
  obtain ⟨A,_,mass,law⟩:=B.odd_center (ct ▸ odd)
  have dv:p∣2*m:=div.trans (dvd_mul_left m 2)
  obtain ⟨a,root⟩:=prime_root A _ _ p odd ct (by exact_mod_cast dv) mass law
  exact natural_root root

theorem Profile.odd_impossible (m:ℕ) (P:Profile G (2*m:ℕ)) (size:Fintype.card G=m^2)
    (large:2 < m) (odd:Odd m):False:=by
  obtain ⟨p,prime,pd⟩:=Nat.exists_prime_and_dvd (show m≠1 by omega)
  have op:Odd p:=by obtain ⟨b,h⟩:=pd;rw [h,Nat.odd_mul] at odd;exact odd.1
  obtain ⟨t,root⟩:=P.prime_budget m p size prime op pd
  obtain ⟨d,j,od,dm,fact,j12⟩:=odd_divisor m t odd root
  obtain ⟨S,card⟩:=quotient_of_size (d^2) G (size ▸ pow_dvd_pow_of_dvd dm 2)
  let Q:=G⧸S
  let _ : Fintype Q:=Fintype.ofFinite Q
  let B:=P.project (QuotientAddGroup.mk' S) (QuotientAddGroup.mk'_surjective S)
  have ct:Fintype.card Q=d^2:=by rwa [←Nat.card_eq_fintype_card]
  obtain ⟨A,pos,mass,law⟩:=B.odd_center (ct ▸ od.pow)
  have r:(t:ℤ)*(t+1)=(2*m:ℕ):=by exact_mod_cast root
  have dv:(Fintype.card Q:ℤ)∣(-((t:ℤ)+1))^2:=by
    refine ⟨(j:ℤ)^2,?_⟩
    have f:(t:ℤ)+1=d*j:=by exact_mod_cast fact
    rw [ct,Nat.cast_pow,f];ring
  have bd:=root_mass_bound A _ (-((t:ℤ)+1)) _ (by nlinarith only [r])
    (ct ▸ od.pow) dv (pos 0) mass law
  rw [ct,Nat.cast_pow] at bd
  exact negative_contradiction m t d j large root od fact j12 bd

#print axioms Profile.prime_budget
#print axioms Profile.odd_impossible
end
end Green33SquareOrder
