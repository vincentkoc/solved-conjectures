import Erdos722PencilAcceptanceRatio

/-! A single prescribed pencil always admits false positives for every
proper subfield of order greater than two and extension degree at least two. -/
namespace Erdos722.SublinePencils
open OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem one_pencil_strict (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (E F : Subfield K) [Fintype E] [Fintype F] (ep : E≠⊤) (fp : F≠⊤)
    (ec : 2<Fintype.card E) (fc : 2<Fintype.card F) {e m : ℕ} (hm : 0<m)
    (size : Fintype.card E=p^e) (dim : Module.finrank E K=m+1)
    {t s : OnePoint K} (ts : t≠s) :
    Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ sendsPencil F u s} <
      Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t} := by
  let T := {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ sendsPencil F u s}
  let O := {u : Equiv.Perm (OnePoint K) // sendsPencil E u t}
  have nt : Nonempty T := ⟨⟨Equiv.refl _,fun B hb _ ↦ by simpa using hb,fun B hb _ ↦ by simpa using hb⟩⟩
  have pos : 0<Nat.card T := Nat.card_pos
  have q : Fintype.card K=Fintype.card E^(m+1) := (Module.card_eq_pow_finrank (K:=E) (V:=K)).trans (dim ▸ rfl)
  have tail := tail_exceeds_degree ec hm
  rw [←q] at tail
  have prod := Nat.mul_lt_mul_of_pos_left tail pos
  have ratio := pencil_acceptance_ratio p E F ep fp ec fc size dim ts
  change Nat.card T * _=(m+1)*Nat.card O at ratio
  rw [ratio,Nat.mul_comm (Nat.card T) (m+1)] at prod
  exact Nat.lt_of_mul_lt_mul_left prod

theorem exists_false_positive (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (E F : Subfield K) [Fintype E] [Fintype F] (ep : E≠⊤) (fp : F≠⊤)
    (ec : 2<Fintype.card E) (fc : 2<Fintype.card F) {e m : ℕ} (hm : 0<m)
    (size : Fintype.card E=p^e) (dim : Module.finrank E K=m+1)
    {t s : OnePoint K} (ts : t≠s) :
    ∃ u : Equiv.Perm (OnePoint K),sendsPencil E u t ∧ ¬sendsPencil F u s := by
  classical
  by_contra! h
  have eq := Nat.card_congr (Equiv.subtypeEquivRight (fun u : Equiv.Perm (OnePoint K) ↦
    (show sendsPencil E u t ∧ sendsPencil F u s ↔ sendsPencil E u t from
      ⟨And.left,fun hu ↦ ⟨hu,h u hu⟩⟩)))
  exact (one_pencil_strict p E F ep fp ec fc hm size dim ts).ne eq

#print axioms one_pencil_strict
#print axioms exists_false_positive
end Erdos722.SublinePencils
