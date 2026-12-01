import Green9OrbitIncidences
import Green9FourSymbolPopulations

/-! # Counting intersections of a set with its coordinate permutations -/

open Green9FourTermProgressions Green9OrbitIncidences Green9FourSymbolPopulations
open scoped BigOperators Classical

namespace Green9AveragePermutationOverlap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def overlap (A : Finset (Word ι)) (g : Equiv.Perm ι) : ℕ :=
  (A.filter (fun x ↦ x ∘ g ∈ A)).card

theorem sum_overlap (A : Finset (Word ι)) :
    ∑ g : Equiv.Perm ι, overlap A g = ∑ x ∈ A, (goodPerms A x).card := by
  classical
  simp only [overlap, goodPerms, Finset.card_filter]
  exact Finset.sum_comm

theorem hit_rich (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    {d : ℕ} {x : Word ι} (hx : rich d x) :
    4^d * (goodPerms A x).card ≤ Fintype.card (Equiv.Perm ι) * lineFreeMax d := by
  obtain ⟨b, e, he⟩ := alignment hx
  exact orbit_bound A hA he

theorem finite_overlap (A : Finset (Word ι)) (hA : (A : Set (Word ι)).IsAPOfLengthFree 4)
    (d : ℕ) : ∃ g : Equiv.Perm ι, 4^d * overlap A g ≤
      lineFreeMax d * A.card + 4^d * (A.filter (fun x ↦ ¬rich d x)).card := by
  classical
  let G := Fintype.card (Equiv.Perm ι)
  have h (x : Word ι) : 4^d * (goodPerms A x).card ≤
      G * (lineFreeMax d + if ¬rich d x then 4^d else 0) := by
    by_cases hx : rich d x
    · simpa [hx, G] using hit_rich A hA hx
    · simp only [hx, not_false_eq_true, if_true]
      have hc : (goodPerms A x).card ≤ G := Finset.card_le_univ _
      calc
        _ ≤ 4^d * G := Nat.mul_le_mul_left _ hc
        _ ≤ _ := by rw [Nat.mul_add, Nat.mul_comm (4^d) G]; omega
  have hs := Finset.sum_le_sum (s := A) (fun x _ ↦ h x)
  rw [← Finset.mul_sum, ← sum_overlap] at hs
  have he : (∑ x ∈ A, G * (lineFreeMax d + if ¬rich d x then 4^d else 0)) =
      G * (lineFreeMax d * A.card + 4^d * (A.filter (fun x ↦ ¬rich d x)).card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [Finset.sum_ite, Nat.mul_comm]
  rw [he, Finset.mul_sum] at hs
  by_contra! hbad
  have hh := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Equiv.Perm ι)))
    Finset.univ_nonempty (fun g _ ↦ hbad g)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  exact (Nat.not_lt_of_ge hs) hh

end Green9AveragePermutationOverlap
