import Green95CarryWordEnumeration

/-! Full digit words expressed with adjacent inequalities, in their path order. -/

open Green95CarryPathBudgets Green95CarryWordEnumeration

namespace Green95CarryPathConstraints

def flags (n : ℕ) (f : ℕ → Bool) := List.ofFn (fun i : Fin n => f i)
def digits (n : ℕ) (w : ℕ → ℕ) := List.ofFn (fun i : Fin n => w i)

theorem triangle_iff (g n : ℕ) (f : ℕ → Bool) (w : ℕ → ℕ) :
    Triangles g (flags n f) (w 0) (digits n fun i => w (i+1)) ↔
      ∀ i < n, w (i+1) < g ∧ reflect g (f i) (w i) + reflect g (f i) (w (i+1)) < g := by
  induction n generalizing f w with
  | zero => simp [flags, digits, Triangles]
  | succ n ih =>
    rw [show flags (n+1) f = f 0 :: flags n (fun i => f (i+1)) from List.ofFn_succ ..,
        show digits (n+1) (fun i => w (i+1)) =
          w 1 :: digits n (fun i => w (i+1+1)) from List.ofFn_succ ..]
    change (w 1 < g ∧ _ ∧ Triangles g (flags n (fun i => f (i+1)))
      ((fun i => w (i+1)) 0) (digits n (fun i => w (i+1+1)))) ↔ _
    rw [ih (fun i => f (i+1)) (fun i => w (i+1))]
    constructor
    · rintro ⟨h₀,h₁,hs⟩ (_|i) hi
      · exact ⟨h₀,h₁⟩
      · exact hs i (by omega)
    · intro h
      exact ⟨(h 0 (by omega)).1,(h 0 (by omega)).2,fun i hi => h (i+1) (by omega)⟩

theorem word_iff (g n : ℕ) (f : ℕ → Bool) (w : ℕ → ℕ) :
    digits (n+1) w ∈ words g (flags n f) ↔
      w 0 < g ∧ ∀ i < n, w (i+1) < g ∧
        reflect g (f i) (w i) + reflect g (f i) (w (i+1)) < g := by
  rw [show digits (n+1) w = w 0 :: digits n (fun i => w (i+1)) from List.ofFn_succ ..]
  simp [words, mem_suffixes, triangle_iff]

theorem zero_flags (n : ℕ) : flags n (fun _ => false) = List.replicate n false := by
  simp [flags]

end Green95CarryPathConstraints
