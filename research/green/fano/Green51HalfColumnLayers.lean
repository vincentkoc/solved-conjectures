import Green51SmallColumnPacking
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Equality in the binary column packing bound -/

namespace Green51SmallColumns
open Finset
open scoped Classical
variable {ι K : Type*} [Fintype ι] [Fintype K] [AddCommGroup K]

theorem equal_layers (v : ι → K) (inj : Function.Injective v)
    (tri : ∀ i j k, v i+v j ≠ v k) (eq : 2*Fintype.card ι = Fintype.card K)
    (f : K →+ ZMod 2) (z w : ι) (hz : f (v z)=0) (hw : f (v w)=1) :
    2*((univ : Finset ι).filter (fun i => f (v i)=1)).card=Fintype.card ι := by
  classical
  let e : ι ⊕ ι ≃ K := Equiv.ofBijective (split v z) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨split_injective v z inj tri,by simpa [two_mul] using eq⟩)
  let b (x : K) : ℤ := if f x=1 then 1 else 0
  have bit (x : K) : f x=0 ∨ f x=1 := (show ∀ a:ZMod 2, a=0 ∨ a=1 by decide) _
  have flip (x : K) : b (x+v w)=1-b x := by
    rcases bit x with h|h <;> simp [b,map_add,h,hw,show (1+1:ZMod 2)=0 by decide]
  have same (i : ι) : b (v i+v z)=b (v i) := by simp [b,map_add,hz]
  have a := Equiv.sum_comp (Equiv.addRight (v w)) b
  change (∑ x : K, b (x+v w))=∑ x : K,b x at a
  simp only [flip,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at a
  have c := e.sum_comp b
  change (∑ i : ι ⊕ ι, b (split v z i))=∑ x : K,b x at c
  simp only [Fintype.sum_sum_type,split,Sum.elim_inl,Sum.elim_inr,same] at c
  have cnt : (∑ i : ι,b (v i))=(((univ : Finset ι).filter (fun i => f (v i)=1)).card:ℤ) := by
    simp [b]
  rw [cnt] at c
  omega
end Green51SmallColumns

#print axioms Green51SmallColumns.equal_layers
