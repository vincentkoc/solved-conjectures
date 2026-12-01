import Mathlib

/-! # uniform prefix counts and the least successful index -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51CubicStoppingTimes

variable {A : Type*} [Fintype A]

theorem prefix_count {k N : ℕ} (hk : k ≤ N) (S : Finset (Fin k → A)) :
    (univ.filter (fun w : Fin N → A => (fun i => w (Fin.castLE hk i))∈S)).card=
      S.card*Fintype.card (Fin (N-k) → A) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  let E := Fin.appendEquiv (α := A) k l
  have eq (a : (Fin k → A)×(Fin l → A)) : (fun i => E a (Fin.castLE hk i))=a.1 := by
    funext i
    change Fin.append a.1 a.2 (Fin.castAdd l i)=a.1 i
    simp
  have h : (S ×ˢ (univ : Finset (Fin l → A))).card=
        (univ.filter (fun w : Fin (k+l) → A => (fun i => w (Fin.castLE hk i))∈S)).card := by
    apply card_equiv E
    intro a
    simp [eq]
  simpa only [card_product,card_univ,Nat.add_sub_cancel_left] using h.symm

theorem prefix_rate [Nonempty A] {k N : ℕ} (hk : k ≤ N) (S : Finset (Fin k → A)) :
    ((univ.filter (fun w : Fin N → A => (fun i => w (Fin.castLE hk i))∈S)).card:ℝ)/
        Fintype.card (Fin N → A)=(S.card:ℝ)/Fintype.card (Fin k → A) := by
  rw [prefix_count]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have den : ((Fintype.card A:ℝ)^N)=(Fintype.card A:ℝ)^k*(Fintype.card A:ℝ)^(N-k) := by
    rw [←pow_add,Nat.add_sub_of_le hk]
  rw [den]
  have pos : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp

theorem complement_prefix [Nonempty A] {k N : ℕ} (hk : k ≤ N) (S : Finset (Fin k → A))
    (D : Finset (Fin N → A)) (pass : ∀ w,w∈D ↔ (fun i => w (Fin.castLE hk i))∉S) :
    (D.card:ℝ)/(Fintype.card A:ℝ)^N=1-(S.card:ℝ)/(Fintype.card A:ℝ)^k := by
  have eq : D=univ.filter (fun w : Fin N → A => (fun i => w (Fin.castLE hk i))∈univ \ S) := by
    ext w
    simpa only [mem_filter,mem_univ,true_and,mem_sdiff] using pass w
  have h := prefix_rate hk (univ \ S)
  rw [←eq] at h
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h
  rw [h,card_sdiff_of_subset (subset_univ S),card_univ,Nat.cast_sub (card_le_univ S),
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,sub_div,div_self]
  exact pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)

noncomputable def firstBy (N : ℕ) (ok : ℕ → Prop) : ℕ :=
  Nat.find (show ∃ k,k=N ∨ ok k from ⟨N,Or.inl rfl⟩)

theorem first_le (N : ℕ) (ok : ℕ → Prop) : firstBy N ok ≤ N :=
  Nat.find_min' _ (Or.inl rfl)

theorem before_first (N : ℕ) (ok : ℕ → Prop) (mono : Monotone ok) {k : ℕ} (hk : k < N) :
    k < firstBy N ok ↔ ¬ok k := by
  constructor
  · intro lt pass
    exact (Nat.not_le_of_lt lt) (Nat.find_min' _ (Or.inr pass))
  · intro fail
    by_contra! early
    have witness : firstBy N ok=N ∨ ok (firstBy N ok) := Nat.find_spec (show ∃ k,k=N ∨ ok k from ⟨N,Or.inl rfl⟩)
    rcases witness with eq|pass
    · omega
    · exact fail (mono early pass)

theorem first_eq_sum (N : ℕ) (ok : ℕ → Prop) (mono : Monotone ok) :
    (firstBy N ok:ℝ)=∑ k∈range N,if ok k then (0:ℝ) else 1 := by
  have diff : (range N).filter (fun k => ¬ok k)=range (firstBy N ok) := by
    ext k
    have le := first_le N ok
    simp only [mem_filter,mem_range]
    constructor
    · intro ⟨hk,h⟩
      exact (before_first N ok mono hk).mpr h
    · intro lt
      have hk : k < N := by omega
      exact ⟨hk,(before_first N ok mono hk).mp lt⟩
  rw [←card_range (firstBy N ok),←diff,←sum_boole]
  apply sum_congr rfl
  intro k _
  by_cases h : ok k <;> simp [h]

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.prefix_count
#print axioms Green51CubicStoppingTimes.prefix_rate
#print axioms Green51CubicStoppingTimes.firstBy
#print axioms Green51CubicStoppingTimes.first_le
#print axioms Green51CubicStoppingTimes.before_first
#print axioms Green51CubicStoppingTimes.first_eq_sum
#print axioms Green51CubicStoppingTimes.complement_prefix
