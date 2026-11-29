import Erdos478SignedInversionAnchors

/-! # Signed inversion certificates for a mixed product -/
namespace Erdos478.SignedProducts

open Finset

variable {K : Type*} [Field K]

abbrev Ticket (K : Type*) := (K × K) × Code

def ticket (x y : K) (q : Slot × Slot) : Ticket K :=
  ((act q.1 x,act q.2 y), code q.1 q.2)

/-- Inversion is recorded; each factor's sign is determined only up to a shared sign. -/
def first (c : Ticket K) := raised c.2.1 c.1.1
def second (c : Ticket K) := raised c.2.2.1 c.1.2
def raw (c : Ticket K) := signed c.2.2.2 (first c * second c)

theorem raised_act (t : Slot) (x : K) : raised t.2 (act t x) = signed t.1 x := by
  obtain ⟨n,i⟩ := t
  cases n <;> cases i <;> simp [raised,act,signed]

theorem first_ticket (x y : K) (q : Slot × Slot) : first (ticket x y q) = signed q.1.1 x :=
  raised_act q.1 x

theorem second_ticket (x y : K) (q : Slot × Slot) : second (ticket x y q) = signed q.2.1 y :=
  raised_act q.2 y

theorem raw_ticket (x y : K) (q : Slot × Slot) : raw (ticket x y q) = x*y := by
  obtain ⟨⟨n,i⟩,⟨m,j⟩⟩ := q
  unfold raw
  rw [first_ticket,second_ticket]
  cases n <;> cases m <;> simp [ticket,code,signed]

private theorem signed_injective {x : K} (hx : -x ≠ x) : Function.Injective (fun b => signed b x) := by
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (hx hab.symm).elim
  · exact (hx hab).elim
  · rfl

theorem ticket_injective {x y : K} (hx : -x ≠ x) (hy : -y ≠ y) :
    Function.Injective (ticket x y) := by
  intro a b h
  have h₁ := congrArg (@first K _) h
  have h₂ := congrArg (@second K _) h
  simp only [first_ticket,second_ticket] at h₁ h₂
  exact Prod.ext (Prod.ext (signed_injective hx h₁) (congrArg (fun c => c.2.1) h))
    (Prod.ext (signed_injective hy h₂) (congrArg (fun c => c.2.2.1) h))

theorem swapped_ne {x y : K} (hne : y ≠ x) (hneg : y ≠ -x) (a b : Slot × Slot) :
    ticket x y a ≠ ticket y x b := by
  intro h
  have eq := congrArg (@first K _) h
  simp only [first_ticket] at eq
  cases ha : a.1.1 <;> cases hb : b.1.1 <;> simp_all [signed]

variable [Fintype K] [DecidableEq K]

/-- All valid anchor pairs and labels, including both orders of the mixed rectangle. -/
def certificates (E O : Finset K) : Finset (Ticket K) :=
  univ.filter (fun c => c.2 ∈ codes (shape E O c.1.1) (shape E O c.1.2))

theorem Reflected.ticket_mem {E O : Finset K} (h : Reflected E O) {x y : K}
    (hxy : (x∈E ∧ y∈O) ∨ (x∈O ∧ y∈E)) (q : Slot × Slot) :
    ticket x y q ∈ certificates E O := by
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  apply mem_image.mpr ⟨q,?_,rfl⟩
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [ticket,Bool.or_eq_true,Bool.and_eq_true,h.evenAt_iff,h.oddAt_iff,act_act] using hxy

#print axioms raw_ticket
#print axioms ticket_injective
#print axioms swapped_ne
#print axioms Reflected.ticket_mem
end Erdos478.SignedProducts
