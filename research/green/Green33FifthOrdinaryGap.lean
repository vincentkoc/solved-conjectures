import Green33RegularFifthBound
import Green33FifthCenterArithmetic

/-! At orders two below the sharp reflected order, a fifth-power
obstruction raises the minimum ordinary basis size on an infinite progression. -/
namespace Green33FifthDeficit
open Finset Green33ReflectionRigidity
open scoped Classical Pointwise

/-- If m is sufficiently large and one modulo five, every ordinary
two-basis of every abelian group of order 2m²−1 has at least 2m+1 labels. -/
theorem ordinary_fifth_gap :
    ∃ M:ℕ, ∀ m≥M, m%5=1 →
      ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G], Fintype.card G+1=2*m^2 →
      ∀ D:Finset G, D+D=univ → 2*m+1≤D.card := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  obtain ⟨L,cubic⟩:=Green33DilatedProfile.coprime_six_cubic_deficit
  refine ⟨max (max K L) 5120002,?_⟩
  intro m big phase G _ _ _ order D full
  by_contra! few
  have vol:=order_bound D full
  have card:D.card=2*m:=by
    by_contra neq
    let t:=m-1
    have sm:2 ≤ m:=by omega
    have split:m=t+1:=by dsimp [t];omega
    have lo:D.card≤2*t+1:=by omega
    have sq:=Nat.mul_le_mul lo lo
    rw [split] at order
    nlinarith only [order,vol,sq,show 1≤t by omega]
  have size:D.card^2=2*Fintype.card G+2:=by rw [card];nlinarith only [order]
  obtain ⟨cop,m5,q5⟩:=order_arithmetic m (Fintype.card G) order phase
  rw [←Nat.card_eq_fintype_card] at cop
  by_cases singular:D.card%3=1
  · have limit:=cubic G cop D (by omega) full singular
    rw [size,Nat.add_sub_cancel_left] at limit
    norm_num at limit
    omega
  obtain ⟨c,ref⟩:=reflect 2 G D (by omega) full size.le
  have bij:Function.Bijective (fun x:G=>x+x):=by
    simpa only [two_nsmul] using (cop.of_dvd_right (show 2∣6 by decide)).nsmul_right_bijective
  obtain ⟨A,ac,st,af⟩:=centered_translate D c ref full bij.2
  have k5:(A.card:ZMod 5)=2:=by rw [ac,card,Nat.cast_mul,Nat.cast_ofNat];exact m5
  have bound:=regular_fifth_bound A st af (by rw [ac,card];exact dvd_mul_right ..) bij
    (ac ▸ size) k5 q5 (ac ▸ singular)
  omega

/-- The same lower bound for the cyclic groups in Green's question. -/
theorem cyclic_fifth_gap :
    ∃ M:ℕ, ∀ m≥M, m%5=1 → ∀ q:ℕ+, q.val+1=2*m^2 →
      ∀ D:Finset (ZMod q), D+D=univ → 2*m+1≤D.card := by
  obtain ⟨M,h⟩:=ordinary_fifth_gap
  refine ⟨M,fun m big ph q ord=>h m big ph (ZMod q) ?_⟩
  simpa only [ZMod.card] using ord

#print axioms ordinary_fifth_gap
#print axioms cyclic_fifth_gap
end Green33FifthDeficit
