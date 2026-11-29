import Green33SquareOrderBinaryRank
import Green33EvenSquareOrders

/-! When the square root of the order is a power of two, a two-rank
bound forces cyclicity and the cyclic tiling obstruction applies. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33TorsionDeficit Green33TilingObstruction
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem pure_binary_minimum (m:ℕ) (large:2 < m) (size:Fintype.card G=2*m^2)
    (small:(twoTorsion G).card≤2) (only:∀ p:ℕ,p.Prime → p∣m → p=2)
    (D:Finset G) (full:D+D=univ):2*m+1≤D.card:=by
  let _ : NeZero m:=⟨by omega⟩
  have pw:=Nat.eq_prime_pow_of_unique_prime_dvd (n:=m) (by omega) (fun {p} hp hd=>only p hp hd)
  have gs:Fintype.card G=2^(m.primeFactorsList.length*2+1):=by
    calc _=2*m^2:=size
         _=2*(2^m.primeFactorsList.length)^2:=congrArg (fun a:ℕ=>2*a^2) pw
         _=_:=by rw [←pow_mul,pow_succ']
  have hs:Nat.card G=2*m^2:=by rwa [Nat.card_eq_fintype_card]
  let e:G≃+ZMod (2*m^2):=(zmodAddCyclicAddEquiv (cyclic_binary_group _ gs small)).symm.trans (ZMod.ringEquivCongr hs).toAddEquiv
  let B:=D.image e
  have ct:B.card=D.card:=card_image_of_injective _ e.injective
  have cover:B+B=univ:=by
    apply eq_univ_of_forall
    intro z
    have hz:e.symm z∈D+D:=full ▸ mem_univ _
    obtain ⟨a,ha,b,hb,h⟩:=mem_add.mp hz
    exact mem_add.mpr ⟨e a,mem_image_of_mem _ ha,e b,mem_image_of_mem _ hb,by rw [←map_add,h,e.apply_symm_apply]⟩
  have inc:m.primeFactors⊆{2}:=fun p hp=>mem_singleton.mpr (only p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have few:m.primeFactors.card≤2:=by have h:=card_le_card inc;simp only [card_singleton] at h;omega
  exact ct ▸ even_square_minimum m large few B cover

#print axioms pure_binary_minimum
end
end Green33SquareOrder
