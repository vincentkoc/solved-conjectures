import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Checking finite contradictions among required binary relations -/

open scoped Pointwise

namespace Green51PossibleRootFibres

def branches (visit : List ℕ → List ℕ → Option (List ℕ)) (bad : ℕ→Bool) (known : List ℕ) :
    List ℕ → List ℕ → Option (List ℕ)
  | [], cert => some cert
  | z::zs, cert => if known.any (fun v => bad (v ^^^ z)) then branches visit bad known zs cert else
      (visit (known++known.map (fun v => v ^^^ z)) cert).bind (branches visit bad known zs)

def refute (edges : List (List ℕ)) (bad : ℕ→Bool) : ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _+1, _, [] => none
  | n+1, known, i::cert =>
      (edges[i]?).bind (fun E => branches (refute edges bad n) bad known E cert)

theorem branches_fail {Z : ℕ→Prop} {bad : ℕ→Bool} {known : List ℕ} {E : List ℕ}
    (visit : List ℕ → List ℕ → Option (List ℕ))
    (plus : ∀ a b, Z a → Z b → Z (a ^^^ b)) (exclude : ∀ n, bad n=true → ¬Z n)
    (truth : ∀ z∈known, Z z) (next : ∀ K, (∀ v∈K,Z v) → ∀ c, visit K c=none)
    (hit : ∃ z∈E, Z z) (cert : List ℕ) : branches visit bad known E cert=none := by
  induction E generalizing cert with
  | nil => simpa using hit
  | cons z zs ih =>
    rw [branches]
    by_cases hz : Z z
    · have allowed : known.any (fun v => bad (v ^^^ z))=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨a,ha,contra⟩ := List.any_eq_true.mp h
        exact exclude _ contra (plus _ _ (truth _ ha) hz)
      rw [allowed]
      simp only [Bool.false_eq_true,ite_false]
      have q := next (known++known.map (fun v => v ^^^ z)) (by
        intro v hv
        rcases List.mem_append.mp hv with hold|hnew
        · exact truth _ hold
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hnew
          exact plus _ _ (truth _ ha) hz) cert
      rw [q]; rfl
    · have rest : ∃ a∈zs, Z a := by
        obtain ⟨a,ha,az⟩ := hit
        exact ⟨a,(List.mem_cons.mp ha).resolve_left (fun eq => hz (eq ▸ az)),az⟩
      split
      · exact ih rest cert
      · cases visit (known++known.map (fun v => v ^^^ z)) cert with
        | none => rfl
        | some l => exact ih rest l

theorem refute_sound {Z : ℕ→Prop} {bad : ℕ→Bool} (edges : List (List ℕ))
    (plus : ∀ a b, Z a → Z b → Z (a ^^^ b)) (exclude : ∀ n, bad n=true → ¬Z n)
    (hits : ∀ E∈edges, ∃ z∈E,Z z) (fuel : ℕ) (known cert : List ℕ)
    (truth : ∀ z∈known,Z z) : refute edges bad fuel known cert=none := by
  induction fuel generalizing known cert with
  | zero => rfl
  | succ n ih =>
    cases cert with
    | nil => rfl
    | cons i c =>
      rw [refute]
      cases he : edges[i]? with
      | none => rfl
      | some E =>
        apply branches_fail _ plus exclude truth _ (hits _ (List.mem_of_getElem? he))
        intro K hk c'
        exact ih K c' hk

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.branches
#print axioms Green51PossibleRootFibres.refute
#print axioms Green51PossibleRootFibres.branches_fail
#print axioms Green51PossibleRootFibres.refute_sound
