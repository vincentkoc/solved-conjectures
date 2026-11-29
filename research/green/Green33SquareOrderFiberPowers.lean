import Green33SquareOrderIntegralMasks

/-! An integral mask with p-divisible projected fibre masses becomes
nilpotent modulo p if the collapsed fibres are killed by a p-power. -/
namespace Green33SquareOrder
noncomputable section
open Finset
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K]

set_option backward.isDefEq.respectTransparency false in
theorem collapsed_power (A:Mask G) (p n:ℕ) [Fact p.Prime] (φ:G→K)
    (same:∀ x y,φ x=φ y → p^n • x=p^n • y)
    (mass:∀ v:K,(p:ℤ)∣∑ x∈univ.filter (fun t=>φ t=v),A.coeff x):
    (p:Mask G)∣A^(p^n):=by
  let W:=AddMonoidAlgebra (ZMod p) G
  let red:Mask G→+*W:=AddMonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))
  let _ : CharP W p:=charP_of_injective_algebraMap (algebraMap (ZMod p) W).injective p
  have form:red A=∑ x:G,AddMonoidAlgebra.single x (A.coeff x:ZMod p):=by
    conv_lhs=>rw [←expand A,vector,map_sum]
    apply sum_congr rfl;intro x _
    exact AddMonoidAlgebra.mapRingHom_single ..
  have pow:red (A^(p^n))=∑ x:G,AddMonoidAlgebra.single (p^n • x) (A.coeff x:ZMod p):=by
    rw [map_pow,form,sum_pow_char_pow]
    apply sum_congr rfl;intro x _
    rw [AddMonoidAlgebra.single_pow,ZMod.pow_card_pow]
  have fiber (v:K) (z:G):(∑ x∈univ.filter (fun t=>φ t=v),
      if p^n • x=z then (A.coeff x:ZMod p) else 0)=0:=by
    by_cases hit:∃ y,φ y=v ∧ p^n • y=z
    · obtain ⟨y,hy,hz⟩:=hit
      have val:= (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (mass v)
      rw [Int.cast_sum] at val
      apply Eq.trans _ val
      exact sum_congr rfl (fun x hx=>if_pos ((same x y ((mem_filter.mp hx).2.trans hy.symm)).trans hz))
    apply sum_eq_zero;intro x hx
    exact if_neg (fun h=>hit ⟨x,(mem_filter.mp hx).2,h⟩)
  have zero:red (A^(p^n))=0:=by
    rw [pow];ext z
    simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=φ) (fun _ _=>mem_univ _)]
    exact sum_eq_zero (fun v _=>fiber v z)
  have dv (z:G):(p:ℤ)∣(A^(p^n)).coeff z:=by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have eq:=congrArg (fun V:W=>V.coeff z) zero
    change (red (A^(p^n))).coeff z=0 at eq
    exact (AddMonoidAlgebra.coeff_mapRingHom (Int.castRingHom (ZMod p)) (A^(p^n)) z).symm.trans eq
  refine ⟨vector (fun z=>(A^(p^n)).coeff z/p),?_⟩
  ext z
  rw [show (p:Mask G)=((p:ℤ):Mask G) by simp,scalar_coeff,vector_coeff,Int.mul_ediv_cancel' (dv z)]

#print axioms collapsed_power
end
end Green33SquareOrder
