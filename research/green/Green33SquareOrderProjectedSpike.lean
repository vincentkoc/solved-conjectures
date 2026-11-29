import Green33SquareOrderSpike
import Green33SquareOrderMaskQuotients
import Green33SquareOrderFiberPowers

/-! A quotient with p-divisible fibre masses forces its parent mask to
be constant away from zero when its law is invariant under doubling. -/
namespace Green33SquareOrder
noncomputable section
open Finset Green33EvenOrderDefect
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]

theorem total_spike (a C:ℤ):
    (∑ z:G,((a:Mask G)+(C:Mask G)*whole G).coeff z)=a+Fintype.card G*C:=by
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalar_coeff,whole,vector_coeff,mul_one,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp only [AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
    sum_ite_eq,mem_univ,if_true,Int.cast_id]

theorem projected_spike (A:Mask G) (k L:ℤ) (p n:ℕ) [Fact p.Prime] (φ:G→K)
    (odd:Odd (Fintype.card G))
    (eq:A^2+push (doubling G) A=(k:Mask G)+(L:Mask G)*whole G) (pk:(p:ℤ)∣k)
    (same:∀ x y,φ x=φ y → p^n • x=p^n • y)
    (mass:∀ v:K,(p:ℤ)∣∑ x∈univ.filter (fun t=>φ t=v),A.coeff x)
    (v:G) (hv:v≠0):∃ a C:ℤ,A=(a:Mask G)+(C:Mask G)*whole G ∧ a^2+a=k ∧ (p:ℤ)∣a:=by
  have cp:(Nat.card G).Coprime 2:=by rwa [Nat.card_eq_fintype_card,Nat.coprime_two_right]
  have bij:Function.Bijective (doubling G):=by simpa [doubling,two_nsmul] using cp.nsmul_right_bijective (G:=G)
  let e:=AddEquiv.ofBijective (doubling G) bij
  have law:A^2+move e A=(k:Mask G)+(L:Mask G)*whole G:=eq
  exact mask_spike e A k L p (Fact.out : p.Prime).two_le law pk
    ⟨p^n,collapsed_power A p n φ same mass⟩ v hv

#print axioms projected_spike
end
end Green33SquareOrder
