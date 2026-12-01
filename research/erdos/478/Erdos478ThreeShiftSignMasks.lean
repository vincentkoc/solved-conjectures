import Erdos478LiteralLegendreWordCounts

/-! Compatibility of three translated requests, and the number of
starting triples which remain after deleting any given set of indices. -/
namespace Erdos478.FactorialSignWords
open Finset
open scoped BigOperators Classical

def threeMask (S : Finset ℕ) := (S ×ˢ range 3).image (fun b ↦ b.1+b.2)

def consistent (S : Finset ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ i∈S,∀ j∈S,∀ a<3,∀ b<3,i+a=j+b → e i=e j

theorem extend_signs (S : Finset ℕ) (e : ℕ → ℤ) (signed : ∀ i∈S,e i=1 ∨ e i= -1) :
    consistent S e ↔ ∃ g : ℕ → ℤ,(∀ k∈threeMask S,g k=1 ∨ g k= -1) ∧
      ∀ i∈S,∀ a<3,g (i+a)=e i := by
  classical
  constructor
  · intro cc
    have repr (k : ℕ) (hk : k∈threeMask S) : ∃ b : ℕ × ℕ,b.1∈S ∧ b.2<3 ∧ b.1+b.2=k := by
      obtain ⟨b,hb,h⟩ := mem_image.mp hk
      exact ⟨b,(mem_product.mp hb).1,mem_range.mp (mem_product.mp hb).2,h⟩
    let g := fun k ↦ if hk : k∈threeMask S then e (repr k hk).choose.1 else 1
    refine ⟨g,fun k hk ↦ ?_,fun i hi a ha ↦ ?_⟩
    · simp only [g,dif_pos hk]
      exact signed _ (repr k hk).choose_spec.1
    · have hk : i+a∈threeMask S := mem_image.mpr ⟨(i,a),mem_product.mpr ⟨hi,mem_range.mpr ha⟩,rfl⟩
      rw [show g (i+a)=_ from dif_pos hk]
      obtain ⟨hi',ha',eq⟩ := (repr (i+a) hk).choose_spec
      exact cc _ hi' i hi _ ha' a ha eq
  · rintro ⟨g,_,ext⟩ i hi j hj a ha b hb eq
    rw [←ext i hi a ha,eq,ext j hj b hb]

theorem mask_height (S : Finset ℕ) (K : ℕ) (height : ∀ i∈S,i≤K) :
    ∀ k∈threeMask S,k≤K+2 := by
  intro k hk
  obtain ⟨⟨i,a⟩,hb,rfl⟩ := mem_image.mp hk
  obtain ⟨hi,ha⟩ := mem_product.mp hb
  have := height i hi
  have lt := mem_range.mp ha
  change i+a≤K+2
  omega

theorem triple_starts {p K : ℕ} [Fact p.Prime] (S : Finset ℕ) (e g : ℕ → ℤ)
    (ext : ∀ i∈S,∀ a<3,g (i+a)=e i) (n : ℕ) (hn : n∈starts p (K+2) (threeMask S) g) :
    ∀ a<3,n+a∈starts p K S e := by
  intro a ha
  obtain ⟨index,hits⟩ := mem_filter.mp hn
  obtain ⟨lo,up⟩ := mem_Ico.mp index
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun i hi ↦ ?_⟩
  have hk : i+a∈threeMask S := mem_image.mpr ⟨(i,a),mem_product.mpr ⟨hi,mem_range.mpr ha⟩,rfl⟩
  have eq := (hits _ hk).trans (ext i hi a ha)
  simpa only [Nat.add_assoc,Nat.add_comm a i] using eq

def intact (T D : Finset ℕ) := T.filter (fun n ↦ n∉D ∧ n+1∉D ∧ n+2∉D)

theorem intact_loss (T D : Finset ℕ) : T.card≤(intact T D).card+3*D.card := by
  let B := fun i : ℕ ↦ T.filter (fun n ↦ n+i∈D)
  have size (i : ℕ) : (B i).card≤D.card := card_le_card_of_injOn (fun n ↦ n+i) (fun _ hh ↦ (mem_filter.mp hh).2)
    (fun _ _ _ _ eq ↦ Nat.add_right_cancel eq)
  have cover : T⊆intact T D ∪ (B 0 ∪ (B 1 ∪ B 2)) := by
    intro n hn
    simp only [intact,B,mem_union,mem_filter,hn,true_and,Nat.add_zero]
    tauto
  have cls := (card_le_card cover).trans (card_union_le ..)
  have left := card_union_le (B 0) (B 1 ∪ B 2)
  have right := card_union_le (B 1) (B 2)
  have := size 0;have := size 1;have := size 2
  omega

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.threeMask
#print axioms Erdos478.FactorialSignWords.consistent
#print axioms Erdos478.FactorialSignWords.extend_signs
#print axioms Erdos478.FactorialSignWords.mask_height
#print axioms Erdos478.FactorialSignWords.triple_starts
#print axioms Erdos478.FactorialSignWords.intact
#print axioms Erdos478.FactorialSignWords.intact_loss
