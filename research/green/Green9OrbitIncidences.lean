import Green9PermutationOrbitCubes

/-! # Averaging four-letter cubes over all coordinate permutations -/

open Green9FourTermProgressions Green9PermutationOrbitCubes Combinatorics
open scoped BigOperators

namespace Green9OrbitIncidences

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

def goodPerms (A : Finset (Word ι)) (x : Word ι) : Finset (Equiv.Perm ι) :=
  Finset.univ.filter fun g ↦ x ∘ g ∈ A

def labels (A : Finset (Word ι)) (x : Word ι) (e : Fin d × Units5 ↪ ι) (g : Equiv.Perm ι) :
    Finset (Fin d → Fin 4) := Finset.univ.filter fun w ↦ cube x e w ∘ g ∈ A

omit [Fintype ι] [DecidableEq ι] in
theorem reindex_free (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (g : Equiv.Perm ι) : ((fun x : Word ι ↦ x ∘ g) ⁻¹' (A : Set (Word ι))).IsAPOfLengthFree 4 := by
  apply (free_iff _).2
  intro a v hv ht
  have hn : v ∘ g ≠ 0 := by
    intro h
    apply hv
    funext i
    simpa [Function.comp_apply] using congrFun h (g.symm i)
  exact (free_iff _).mp hA (a ∘ g) (v ∘ g) hn ht

theorem labels_free (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    {x : Word ι} {e : Fin d × Units5 ↪ ι} {b : ZMod 5} (h : Aligned x e b)
    (g : Equiv.Perm ι) (L : Line (Fin 4) (Fin d)) : ¬∀ j, L j ∈ labels A x e g := by
  intro ht
  apply pullback_line_free h (reindex_free A hA g) L
  intro j
  exact (Finset.mem_filter.mp (ht j)).2

theorem perm_count (A : Finset (Word ι)) (x : Word ι) (g : Equiv.Perm ι) :
    (goodPerms A (x ∘ g)).card = (goodPerms A x).card := by
  apply Finset.card_bij' (fun s _ ↦ g * s) (fun t _ ↦ g⁻¹ * t)
  · intro s hs
    simpa [goodPerms, Function.comp_assoc] using hs
  · intro s hs
    have he : (x ∘ g) ∘ ⇑(g⁻¹ * s) = x ∘ s := by funext i; simp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ (Finset.mem_filter.mp hs).2⟩
  · simp
  · simp

theorem incidence_identity (A : Finset (Word ι)) (x : Word ι) (e : Fin d × Units5 ↪ ι) :
    ∑ g : Equiv.Perm ι, (labels A x e g).card = 4^d * (goodPerms A x).card := by
  classical
  calc
    _ = ∑ w : Fin d → Fin 4, (goodPerms A (cube x e w)).card := by
      simp only [labels, goodPerms, Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _ : Fin d → Fin 4, (goodPerms A x).card := by
      apply Finset.sum_congr rfl
      intro w _
      exact perm_count A x ((turn w).viaFintypeEmbedding e)
    _ = _ := by simp

noncomputable def lineFreeMax (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (fun B : Finset (Fin d → Fin 4) ↦
    ∀ L : Line (Fin 4) (Fin d), ¬∀ j, L j ∈ B)).sup Finset.card

theorem orbit_bound (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    {x : Word ι} {e : Fin d × Units5 ↪ ι} {b : ZMod 5} (h : Aligned x e b) :
    4^d * (goodPerms A x).card ≤ Fintype.card (Equiv.Perm ι) * lineFreeMax d := by
  classical
  rw [← incidence_identity A x e]
  calc
    _ ≤ ∑ _ : Equiv.Perm ι, lineFreeMax d := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.le_sup (f := Finset.card)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), labels_free A hA h g⟩
    _ = _ := by simp

end Green9OrbitIncidences
