import Green33AnchoredCyclicLift

/-! Use one of the existing seed arms for the long radix interval.
The lift pays only for its extra length above Q. -/
namespace Green33AnchoredRepair
open Finset Green33ApproximateCovers
open scoped Pointwise
variable {M : ℕ+}

theorem single_anchor_lift {s Q l : ℕ} [NeZero Q] (A : Finset (ZMod M)) (a : ZMod M)
    (ha : a∈A) (hs : s=A.card.factorial*M.val) (width : s*l+1=Q)
    (d : ℕ) (fit : Q≤d) :
    ∃ N:ℕ+, N.val=Q^2*M.val ∧ ∃ B:Finset (ZMod N),B+B=univ ∧
      B.card≤ A.card*(s+Q)+(d-Q)+(strictSums A)ᶜ.card*(Q^2/d+1) := by
  let E:=(strictSums A)ᶜ
  let L:=E.image (fun z=>z-a)
  let length (v:ZMod M):=s+Q+if v=a then d-Q else 0
  let stride:ZMod M→ZMod (Q^2):=fun _=>weight s Q (index A a)*(d:ZMod (Q^2))
  have hL : L.card=E.card:=card_image_of_injective _ (Equiv.subRight a).injective
  have wide (v:ZMod M) (_:v∈A):s+Q≤length v:=Nat.le_add_right ..
  have seed (z:ZMod M) (h:z∉strictSums A) : ∃ v∈A,∃ u∈L,
      v+u=z ∧ 0<d ∧ d≤length v ∧ stride u=weight s Q (index A v)*(d:ZMod (Q^2)) := by
    refine ⟨a,ha,z-a,mem_image_of_mem _ (mem_compl.mpr h),by abel,(NeZero.pos Q).trans_le fit,?_,rfl⟩
    simp [length]
    omega
  obtain ⟨N,order,B,full,bound⟩:=cyclic_lift A L hs width length (fun _=>d) stride wide seed
  have total : ∑ v∈A,length v=A.card*(s+Q)+(d-Q) := by
    simp [length,sum_add_distrib,ha]
  simp only [total,sum_const,nsmul_eq_mul,hL] at bound
  exact ⟨N,order,B,full,bound⟩

#print axioms single_anchor_lift
end Green33AnchoredRepair
