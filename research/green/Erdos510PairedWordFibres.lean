import Mathlib

/-! A paired word contains both choices of sign of each selected index,
once each. Its order records a permutation of these labelled letters. -/

open Finset

namespace Erdos510PairedWordFibres

variable {ι : Type*} [Fintype ι]

abbrev Supports (ι : Type*) [Fintype ι] (r : ℕ) := ↥((univ : Finset ι).powersetCard r)

def code {r : ℕ} (s : Supports ι r) (e : Fin (2*r) ≃ ↥s.val × Bool) (j : Fin (2*r)) : ι × Bool :=
  ((e j).1.val,(e j).2)

theorem occurs {r : ℕ} (s : Supports ι r) (e : Fin (2*r) ≃ ↥s.val × Bool) (i : ι) :
    i ∈ s.val ↔ ∃ j, (code s e j).1=i := by
  constructor
  · intro hi
    exact ⟨e.symm (⟨i,hi⟩,false),by simp [code]⟩
  · rintro ⟨j,rfl⟩
    exact (e j).1.property

def packed {r : ℕ} (u : Σ s : Supports ι r, Fin (2*r) ≃ ↥s.val × Bool) :
    Fin (2*r) → ι × Bool := code u.1 u.2

theorem packed_injective (r : ℕ) : Function.Injective (packed (ι:=ι) (r:=r)) := by
  rintro ⟨s,e⟩ ⟨t,f⟩ h
  change code s e=code t f at h
  have same : s=t := Subtype.ext (Finset.ext (fun i => by rw [occurs s e,occurs t f,h]))
  subst t
  have ef : e=f := by
    apply Equiv.ext
    intro j
    exact Prod.ext (Subtype.ext (congrArg Prod.fst (congrFun h j))) (congrArg (fun p : ι × Bool => p.2) (congrFun h j))
  subst f
  rfl

theorem balanced {r : ℕ} (s : Supports ι r) (e : Fin (2*r) ≃ ↥s.val × Bool)
    (a : ι → ℤ) :
    ∑ j, (if (code s e j).2 then a (code s e j).1 else -a (code s e j).1)=0 := by
  change (∑ j, (fun p : ↥s.val × Bool => if p.2 then a p.1 else -a p.1) (e j))=0
  rw [e.sum_comp (fun p : ↥s.val × Bool => if p.2 then a p.1 else -a p.1),Fintype.sum_prod_type]
  simp

theorem weight {r : ℕ} (s : Supports ι r) (e : Fin (2*r) ≃ ↥s.val × Bool)
    (w : ι → ℝ) :
    ∏ j,w (code s e j).1 = ∏ i ∈ s.val,(w i)^2 := by
  change (∏ j,(fun p : ↥s.val × Bool => w p.1) (e j))=_
  rw [e.prod_comp (fun p : ↥s.val × Bool => w p.1),Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,← sq]
  exact (Finset.prod_coe_sort s.val (fun i => (w i)^2))

noncomputable def enumeration {r : ℕ} (s : Supports ι r) : Fin (2*r) ≃ ↥s.val × Bool :=
  Fintype.equivOfCardEq (by
    have hr := (mem_powersetCard.mp s.property).2
    simp [hr,Nat.mul_comm])

theorem count [DecidableEq ι] {r : ℕ} (s : Supports ι r) :
    Fintype.card (Fin (2*r) ≃ ↥s.val × Bool)=(2*r).factorial := by
  simpa using Fintype.card_equiv (enumeration s)

end Erdos510PairedWordFibres
