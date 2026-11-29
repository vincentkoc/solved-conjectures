import Green33ExceptionalDoubleInvariance
import Green33FifthCenterArithmetic

/-! At the exceptional order the doubling multiplier makes every label,
and hence every group element, ternary. This includes unrestricted bases. -/
namespace Green33ExceptionalOrder
noncomputable section
open Finset Green33ReflectionRigidity Green33TopOrders Green33FifthDeficit Green33Multiplicity
open Green33CrossDilation Green33SparseReflection Green33FiniteDefectOne
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem exponent_three (order:Fintype.card G=243) (D:Finset G) (budget:D.card≤22)
    (full:D+D=univ) : ∀ x:G,(3:ℕ) • x=0 := by
  have lower:=order_bound D full
  have k : D.card=22 := by
    by_contra ne
    have h:=Nat.pow_le_pow_left (show D.card≤21 by omega) 2
    rw [order] at lower;omega
  have size : 2*Fintype.card G=D.card^2+2 := by rw [order,k];decide
  obtain ⟨c,sc,_,_⟩:=extremal_profile D full size
  have two : Function.Bijective (twice:G→G) := double_bijective (K:=G) (show Odd (Fintype.card G) by rw [order];decide)
  obtain ⟨B,bc,st,all⟩:=centered_translate D c sc full two.2
  have bk : B.card=22 := bc.trans k
  have pr := exact_profile B st all two.1 (by rw [bk,order];decide)
  have prof : ∀ z:G,reps B z+diagonalReps B z=if z=0 then 22 else 2 := by simpa only [bk] using pr
  have mul:=doubled_invariant B order bk st prof
  have img : move G (mask 487 B)=mask 487 (B.image twice) := by
    change (move G)^[1] (mask 487 B)=_
    rw [iter_mask,mask,sum_image (fun a _ b _ e=>two.1 e)]
    simp only [pow_one,two_nsmul,twice]
  rw [img] at mul
  have closed (a:G) (ha:a∈B) : twice a∈B := by
    have p:=congrArg (fun M:A G=>M.coeff (twice a)) mul
    rw [mask_coeff,mask_coeff,if_pos (mem_image.mpr ⟨a,ha,rfl⟩)] at p
    by_contra h;rw [if_neg h] at p;exact one_ne_zero p
  have killed (a:G) (ha:a∈B) : 3 • a=0 := by
    by_cases az:a=0
    · simp [az]
    have nz : twice a≠0 := fun e=>az (two.1 (e.trans (show twice (0:G)=0 by simp [twice]).symm))
    have d0:0<diagonalReps B (twice a) := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
    have count:=prof (twice a);rw [if_neg nz] at count
    have le : reps B (twice a)≤1 := by omega
    have nmem : -(twice a)∈B := (show -(twice a)∈B ↔ twice a∈B by
      simpa only [st,zero_sub] using reflect_mem_iff B 0 (twice a)).mpr (closed a ha)
    have e:=card_le_one.mp le (twice (twice a),-twice a)
      (mem_filter.mpr ⟨mem_product.mpr ⟨closed _ (closed a ha),nmem⟩,by dsimp only [twice];abel⟩)
      (a,a) (mem_filter.mpr ⟨mem_product.mpr ⟨ha,ha⟩,rfl⟩)
    have iden : twice (twice a)=a := congrArg Prod.fst e
    calc 3 • a = twice (twice a)-a := by dsimp only [twice];abel
         _ = 0 := by rw [iden,sub_self]
  intro x
  obtain ⟨a,ha,b,hb,e⟩:=mem_add.mp (show x∈B+B by rw [all];exact mem_univ x)
  rw [←e,nsmul_add,killed a ha,killed b hb,zero_add]

theorem cyclic_minimum (D:Finset (ZMod 243)) (full:D+D=univ) : 23≤D.card := by
  by_contra! h
  have bad:=exponent_three (ZMod.card 243) D (by omega) full (1:ZMod 243)
  exact (by decide : (3:ℕ) • (1:ZMod 243) ≠ 0) bad

#print axioms exponent_three
#print axioms cyclic_minimum
end
end Green33ExceptionalOrder
