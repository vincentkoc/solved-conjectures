import FormalConjectures.Wikipedia.Singmaster

/-! The first two diagonals in the original solution set. -/
namespace Singmaster.MultiplicityGaps

open Set

def shallow (t : ℕ) : Set (ℕ × ℕ) :=
  {z ∈ Singmaster.solutions t | z.2 ≤ 2 ∨ z.1 - z.2 ≤ 2}

def edge (n k : ℕ) : Finset (ℕ × ℕ) := {(n, k), (n, n-k)}

private theorem triangle_large {t n : ℕ} (ht : 6 < t) (hn : n.choose 2 = t) : 5 ≤ n := by
  by_contra! h
  have le := Nat.choose_le_choose 2 (show n ≤ 4 by omega)
  rw [show Nat.choose 4 2 = 6 by decide] at le
  omega

private theorem triangle_lt {n : ℕ} (hn : 5 ≤ n) : n < n.choose 2 := by
  rw [Nat.choose_two_right]
  have h : 4 ≤ n - 1 := by omega
  have := Nat.mul_le_mul_left n h
  omega

private theorem triangle_unique {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n)
    (eq : m.choose 2 = n.choose 2) : m = n := by
  have step : ∀ a b : ℕ, 5 ≤ a → a < b → a.choose 2 < b.choose 2 := by
    intro a b ha hab
    have h := Nat.choose_le_choose 2 (show a+1 ≤ b by omega)
    rw [show 2 = 1+1 by decide, Nat.choose_succ_succ', Nat.choose_one_right] at h
    change a + a.choose 2 ≤ b.choose 2 at h
    omega
  rcases lt_trichotomy m n with h|h|h
  · exact False.elim ((step m n hm h).ne eq)
  · exact h
  · exact False.elim ((step n m hn h).ne eq.symm)

private theorem shallow_cases {a k t : ℕ} (h : (a,k) ∈ shallow t) :
    (a=t ∧ (k=1 ∨ k=a-1)) ∨ (a.choose 2=t ∧ (k=2 ∨ k=a-2)) := by
  rcases h with ⟨⟨hk, hka, eq⟩, side⟩
  change 1 ≤ k at hk
  change k < a at hka
  change a.choose k = t at eq
  change k ≤ 2 ∨ a-k ≤ 2 at side
  have small : k=1 ∨ a-k=1 ∨ k=2 ∨ a-k=2 := by omega
  rcases small with h|h|h|h
  · subst k
    exact Or.inl ⟨by simpa using eq, Or.inl rfl⟩
  · rw [← Nat.choose_symm hka.le, h, Nat.choose_one_right] at eq
    exact Or.inl ⟨eq, Or.inr (by omega)⟩
  · subst k
    exact Or.inr ⟨eq, Or.inl rfl⟩
  · rw [← Nat.choose_symm hka.le, h] at eq
    exact Or.inr ⟨eq, Or.inr (by omega)⟩

private theorem edge_subset {a k t : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2) (ha : k < a)
    (eq : a.choose k = t) : (edge a k : Set (ℕ × ℕ)) ⊆ shallow t := by
  intro z hz
  simp only [edge, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact ⟨⟨hk, ha, eq⟩, Or.inl hk'⟩
  · exact ⟨⟨by omega, by omega, (Nat.choose_symm ha.le).trans eq⟩,
      Or.inr (by omega)⟩

theorem shallow_triangular {t n : ℕ} (ht : 6 < t) (hn : n.choose 2 = t) :
    shallow t = ↑(edge t 1 ∪ edge n 2) := by
  have h5 := triangle_large ht hn
  rw [Finset.coe_union]
  apply Subset.antisymm
  · intro ⟨a,k⟩ hz
    rcases shallow_cases hz with ⟨rfl,h⟩ | ⟨eq,h⟩
    · left; simpa [edge] using h
    · have ha := triangle_unique (triangle_large ht eq) h5 (eq.trans hn.symm)
      subst a
      right; simpa [edge] using h
  · exact union_subset (edge_subset (by decide) (by decide) (by omega) (Nat.choose_one_right t))
      (edge_subset (by decide) (by decide) (by omega) hn)

theorem shallow_nontriangular {t : ℕ} (ht : 6 < t) (hn : ¬ ∃ n : ℕ, n.choose 2 = t) :
    shallow t = ↑(edge t 1) := by
  apply Subset.antisymm
  · intro ⟨a,k⟩ hz
    rcases shallow_cases hz with ⟨rfl,h⟩ | ⟨eq,_⟩
    · simpa [edge] using h
    · exact (hn ⟨a,eq⟩).elim
  · exact edge_subset (by decide) (by decide) (by omega) (Nat.choose_one_right t)

open scoped Classical in
theorem shallow_count {t : ℕ} (ht : 6 < t) :
    (shallow t).ncard = if ∃ n : ℕ, n.choose 2=t then 4 else 2 := by
  classical
  split_ifs with h
  · obtain ⟨n,hn⟩ := h
    have h5 := triangle_large ht hn
    have hnt : n < t := hn ▸ triangle_lt h5
    rw [shallow_triangular ht hn, Set.ncard_coe_finset]
    have dis : Disjoint (edge t 1) (edge n 2) := by
      rw [Finset.disjoint_left]
      rintro ⟨a,k⟩ ha hb
      simp [edge] at ha hb
      grind
    rw [Finset.card_union_of_disjoint dis]
    simp [edge, show ¬ 1=t-1 by omega, show ¬ 2=n-2 by omega]
  · rw [shallow_nontriangular ht h, Set.ncard_coe_finset]
    simp [edge, show ¬ 1=t-1 by omega]

#print axioms Singmaster.MultiplicityGaps.shallow_triangular
#print axioms Singmaster.MultiplicityGaps.shallow_nontriangular
#print axioms Singmaster.MultiplicityGaps.shallow_count

end Singmaster.MultiplicityGaps
