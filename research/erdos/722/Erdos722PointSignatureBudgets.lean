import Erdos722SeparatedCircleSwaps

/-! The empty and singleton point signatures give the separating-system
incidence bound used by Beke for Möbius planes. -/
namespace Erdos722.CircleTestDistance
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def signature (T : Finset (Finset V)) (x : V) := T.filter (fun B ↦ x∈B)

theorem signature_incidence (T : Finset (Finset V)) (k : ℕ) (sizes : ∀ B∈T,B.card=k) :
    (∑ x : V,(signature T x).card)=T.card*k := by
  classical
  simp only [signature,card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _B∈T,k := sum_congr rfl fun B hB ↦ by simp [sizes B hB]
    _ = _ := by simp

theorem signature_budget (T : Finset (Finset V)) (k : ℕ) (sizes : ∀ B∈T,B.card=k)
    (separates : Function.Injective (signature T)) : 2*Fintype.card V≤T.card*(k+1)+2 := by
  classical
  let low := univ.filter fun x : V ↦ (signature T x).card≤1
  let zero := univ.filter fun x : V ↦ (signature T x).card=0
  have zeros : zero.card≤1 := card_le_one.mpr fun x hx y hy ↦ separates
    ((card_eq_zero.mp (mem_filter.mp hx).2).trans (card_eq_zero.mp (mem_filter.mp hy).2).symm)
  have subs : low.image (signature T)⊆insert ∅ (T.image (fun B ↦ {B})) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have bound := (mem_filter.mp hx).2
    by_cases z : (signature T x).card=0
    · rw [card_eq_zero.mp z]
      exact mem_insert_self ..
    obtain ⟨B,eq⟩ := card_eq_one.mp (show (signature T x).card=1 by omega)
    have hB : B∈signature T x := eq ▸ mem_singleton_self B
    exact eq ▸ mem_insert_of_mem (mem_image.mpr ⟨B,(mem_filter.mp hB).1,rfl⟩)
  have lows : low.card≤T.card+1 := calc
    _ = (low.image (signature T)).card := (card_image_of_injective _ separates).symm
    _ ≤ _ := card_le_card subs
    _ ≤ (T.image (fun B ↦ ({B} : Finset (Finset V)))).card+1 := card_insert_le ..
    _ ≤ _ := Nat.add_le_add_right card_image_le 1
  have point (x : V) : 2≤(signature T x).card+(if (signature T x).card≤1 then 1 else 0)+(if (signature T x).card=0 then 1 else 0) := by
    split_ifs <;> omega
  have total := sum_le_sum fun x (_ : x∈(univ : Finset V)) ↦ point x
  simp only [sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,signature_incidence T k sizes] at total
  change Fintype.card V*2≤T.card*k+low.card+zero.card at total
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm 2]
  omega

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.signature
#print axioms Erdos722.CircleTestDistance.signature_incidence
#print axioms Erdos722.CircleTestDistance.signature_budget
