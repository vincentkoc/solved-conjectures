import Erdos478SignedInversionSlots

/-! # Signed inversion at each anchor of a finite field -/
namespace Erdos478.SignedProducts

open Finset

variable {K : Type*} [Field K]

def signed (b : Bool) (x : K) := if b then -x else x
def raised (b : Bool) (x : K) := if b then x⁻¹ else x
def act (t : Slot) (x : K) := signed t.1 (raised t.2 x)

theorem act_act (t : Slot) (x : K) : act t (act t x) = x := by
  obtain ⟨n,i⟩ := t
  cases n <;> cases i <;> simp [act,signed,raised]

def shape [DecidableEq K] (E O : Finset K) (x : K) : Shape :=
  ((decide (x∈E),decide (-x∈E)),(decide (x∈O),decide (-x∈O)))

/-- The closure conditions supplied by Wilson reflection. -/
structure Reflected (E O : Finset K) : Prop where
  even_mem : ∀ {x}, x∈E → -x⁻¹∈E
  odd_mem : ∀ {x}, x∈O → x⁻¹∈O

variable {E O : Finset K}

theorem Reflected.even_iff (h : Reflected E O) (x : K) : -x⁻¹∈E ↔ x∈E :=
  ⟨fun hx => by simpa using h.even_mem hx, h.even_mem⟩

theorem Reflected.odd_iff (h : Reflected E O) (x : K) : x⁻¹∈O ↔ x∈O :=
  ⟨fun hx => by simpa using h.odd_mem hx, h.odd_mem⟩

variable [DecidableEq K]

theorem Reflected.evenAt_iff (h : Reflected E O) (x : K) (t : Slot) :
    evenAt (shape E O x) t = true ↔ act t x ∈ E := by
  obtain ⟨n,i⟩ := t
  cases n <;> cases i <;> simp [evenAt,pick,shape,act,signed,raised,h.even_iff]
  simpa using (h.even_iff (-x)).symm

theorem Reflected.oddAt_iff (h : Reflected E O) (x : K) (t : Slot) :
    oddAt (shape E O x) t = true ↔ act t x ∈ O := by
  obtain ⟨n,i⟩ := t
  cases n <;> cases i <;> simp [oddAt,pick,shape,act,signed,raised,h.odd_iff]
  simpa using (h.odd_iff (-x)).symm

theorem Reflected.mem_occupied (h : Reflected E O) (x : K) (t : Slot) :
    t ∈ occupied (shape E O x) ↔ act t x ∈ E ∪ O := by
  simp [occupied,h.evenAt_iff,h.oddAt_iff]

variable [Fintype K]

theorem Reflected.total_weight (h : Reflected E O) :
    ∑ x : K, weight (kind (shape E O x)) = 4 * (E∪O).card := by
  have term (x : K) : weight (kind (shape E O x)) =
      ∑ t : Slot, if act t x ∈ E∪O then 1 else 0 := by
    rw [← slot_count,card_eq_sum_ones]
    simp only [occupied,sum_filter]
    apply sum_congr rfl
    intro t _
    simp [h.evenAt_iff,h.oddAt_iff]
  have column (t : Slot) : ∑ x : K, (if act t x ∈ E∪O then 1 else 0 : ℕ) = (E∪O).card := by
    let e : K ≃ K := ⟨act t,act t,act_act t,act_act t⟩
    calc
      _ = ∑ x : K, if x∈E∪O then 1 else 0 :=
        e.sum_comp (fun x => if x∈E∪O then (1:ℕ) else 0)
      _ = _ := by rw [sum_ite_mem]; simp
  simp_rw [term]
  rw [sum_comm]
  simp only [column,sum_const,card_univ,nsmul_eq_mul,show Fintype.card Slot = 4 by decide]
  rfl

#print axioms act_act
#print axioms Reflected.evenAt_iff
#print axioms Reflected.oddAt_iff
#print axioms Reflected.total_weight
end Erdos478.SignedProducts
