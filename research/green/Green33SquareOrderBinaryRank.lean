import Green33EvenOrderDoublingCosets

/-! With a unique nonzero involution the fibres of iterated doubling
grow by at most two per step. The resulting abelian two-group is cyclic. -/
namespace Green33SquareOrder
open Finset Green33EvenOrderDefect Green33TorsionDeficit
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem binary_fibers (bound:(twoTorsion G).card≤2) (n:ℕ) (z:G):
    (univ.filter (fun x:G=>2^n • x=z)).card≤2^n:=by
  induction n generalizing z with
  | zero=>simp only [pow_zero,one_nsmul];exact card_le_one.mpr (fun x hx y hy=>(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  | succ n ih=>
    let J:=groupFiber (doubling G) z
    have small:J.card≤2:=by
      dsimp only [J];rw [doubling_fiber_count];split_ifs <;> omega
    let B (u:G):=univ.filter (fun x:G=>2^n • x=u)
    have cover:univ.filter (fun x:G=>2^(n+1) • x=z)⊆J.biUnion B:=by
      intro x hx
      have same:2 • (2^n • x)=z:=by simpa only [pow_succ,mul_nsmul] using (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨2^n • x,mem_filter.mpr ⟨mem_univ _,by simpa [doubling,two_nsmul] using same⟩,
        mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    calc _≤_:=card_le_card cover
         _≤_:=card_biUnion_le
         _≤∑ _u∈J,2^n:=sum_le_sum (fun u _=>ih u)
         _≤2^(n+1):=by
           simp only [sum_const,nsmul_eq_mul,pow_succ']
           exact Nat.mul_le_mul_right _ small

theorem cyclic_binary_group (s:ℕ) (card:Fintype.card G=2^s) (bound:(twoTorsion G).card≤2):
    IsAddCyclic G:=by
  obtain ⟨x,hx⟩:=AddMonoid.exists_addOrderOf_eq_exponent (G:=G) (AddMonoid.exponent_ne_zero.mp (NeZero.ne _))
  have dv:addOrderOf x∣2^s:=card ▸ addOrderOf_dvd_card
  obtain ⟨j,_,hj⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp dv
  have cap:=binary_fibers bound j (0:G)
  have all (y:G):2^j • y=0:=by rw [←hj,hx];exact AddMonoid.exponent_nsmul_eq_zero y
  simp [all] at cap
  apply isAddCyclic_of_card_le_addOrderOf x
  simpa only [Nat.card_eq_fintype_card,hj] using cap

#print axioms binary_fibers
#print axioms cyclic_binary_group
end Green33SquareOrder
