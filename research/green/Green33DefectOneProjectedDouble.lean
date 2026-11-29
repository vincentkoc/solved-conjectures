import Green33DefectOneCoprimeProjections

/-! Doubling on an odd quotient can be lifted to a dilation coprime
to either tile size, including even tile sizes. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem lift_double (a:ℕ) (pos:0<a) (odd:Odd (Fintype.card K)):
    ∃ n:ℕ,0<n ∧ a.Coprime n ∧ scale n K=doubling K:=by
  obtain ⟨j,b,ob,h⟩:=Nat.exists_eq_two_pow_mul_odd pos.ne'
  let n:=2+b*Fintype.card K
  have on:Odd n:=by
    have t:=ob.mul odd
    obtain ⟨v,hv⟩:=t
    exact ⟨v+1,by dsimp [n];omega⟩
  refine ⟨n,by dsimp [n];omega,?_,?_⟩
  · rw [h,Nat.coprime_mul_iff_left]
    exact ⟨on.coprime_two_left.pow_left _,(Nat.coprime_add_mul_left_right ..).mpr ob.coprime_two_right⟩
  apply AddMonoidHom.ext
  intro x
  change (2+b*Fintype.card K) • x=x+x
  rw [add_nsmul,mul_comm b _,mul_nsmul,card_nsmul_eq_zero,nsmul_zero,add_zero,two_nsmul]

theorem projected_double (A B:Mask G) (a:ℕ) (pos:0<a) (mass:total A=a)
    (pa:∀ z,0≤A.coeff z) (pb:∀ z,0≤B.coeff z) (tile:A*B=whole G)
    (φ:G→+K) (onto:Function.Surjective φ) (odd:Odd (Fintype.card K)):
    push (doubling K) (push φ A)*push φ B=((groupFiber φ 0).card:Mask K)*whole K:=by
  obtain ⟨n,np,cp,eq⟩:=lift_double a pos odd
  have h:=congrArg (push φ) (coprime_tile B pb a n np cp A mass pa tile)
  simpa only [map_mul,push_scale,eq,push_whole φ onto] using h

#print axioms lift_double
#print axioms projected_double
end
end Green33FiniteDefectOne
