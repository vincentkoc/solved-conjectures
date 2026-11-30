import Green88ComparableSliceSecants

/-! An unrestricted comparable family cannot fill its two-coordinate projection
when the alphabet contains at least two elements. -/

namespace Green88FullProjectionObstruction

open Arxiv.«1609.08688» Green88ComparableSliceSecants

theorem second_separates {α : Type*} [LinearOrder α] {x y : Fin 3 → α}
    {a b : Fin 3} (hab : a ≠ b) (h : IsComparable₂ x y) (ha : x a = y a) : x b ≠ y b := by
  rcases h with h | h
  · exact (strict_on_slice ha h b hab.symm).ne
  · exact (strict_on_slice ha.symm h b hab.symm).ne.symm

def project {N : ℕ} (x : Fin 3 → Fin N) := (x 0, x 1)

theorem project_inj {N : ℕ} {S : Finset (Fin 3 → Fin N)}
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂) : (S : Set (Fin 3 → Fin N)).InjOn project := by
  intro x hx y hy h
  by_contra ne
  exact second_separates (a := 0) (b := 1) (by decide) (hp hx hy ne)
    (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem weak_bound {N : ℕ} {S : Finset (Fin 3 → Fin N)}
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂) : S.card ≤ N ^ 2 := by
  rw [← Finset.card_image_of_injOn (project_inj hp)]
  simpa [pow_two] using (S.image project).card_le_univ

theorem strict_bound {N : ℕ} {S : Finset (Fin 3 → Fin N)} (hn : 1 < N)
    (hp : (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂) : S.card < N ^ 2 := by
  have weak := weak_bound hp
  by_contra! h
  have full : S.image project = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [Finset.card_image_of_injOn (project_inj hp), pow_two] using weak.antisymm h
  have has (i j : Fin N) : ∃ x ∈ S, project x = (i, j) := by
    apply Finset.mem_image.mp
    rw [full]; exact Finset.mem_univ _
  choose t mem p using has
  have fst (i j : Fin N) : t i j 0 = i := congrArg Prod.fst (p i j)
  have snd (i j : Fin N) : t i j 1 = j := congrArg Prod.snd (p i j)
  have increasing (i : Fin N) : StrictMono (fun j => t i j 2) := by
    intro a b hab
    have ne : t i a ≠ t i b := by
      intro eq
      exact hab.ne (by simpa [snd] using congrFun eq 1)
    have same : t i a 0 = t i b 0 := by rw [fst, fst]
    rcases hp (mem i a) (mem i b) ne with pos | neg
    · exact strict_on_slice same pos 2 (by decide)
    · have rev := strict_on_slice same.symm neg 1 (by decide)
      rw [snd, snd] at rev
      exact (hab.asymm rev).elim
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, hn⟩
  have ne : t i i ≠ t j i := by
    intro eq
    have bad := congrFun eq 0
    rw [fst, fst] at bad
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val bad)
  have diff := second_separates (a := 1) (b := 2) (by decide) (hp (mem i i) (mem j i) ne)
    ((snd i i).trans (snd j i).symm)
  exact diff ((congrFun (increasing i).eq_id i).trans (congrFun (increasing j).eq_id i).symm)

end Green88FullProjectionObstruction

#print axioms Green88FullProjectionObstruction.second_separates
#print axioms Green88FullProjectionObstruction.project
#print axioms Green88FullProjectionObstruction.project_inj
#print axioms Green88FullProjectionObstruction.weak_bound
#print axioms Green88FullProjectionObstruction.strict_bound
