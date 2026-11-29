import Green51TwoSiteCounting

/-! # Counting multiple repairs at two sites -/

open Finset
namespace Green51MatchingFrequency
variable {ι σ β : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ] [DecidableEq β]
open scoped Classical

theorem count_at_two (i j : ι) (good : Finset (ι → σ)) (k : ℕ)
    (many : ∀ x : ι → σ, k ≤ (good.filter (fun y => ∀ a, a ≠ i → a ≠ j → x a=y a)).card) :
    Fintype.card (ι → σ) * k ≤ good.card * (Fintype.card σ)^2 := by
  classical
  let X := (univ : Finset (ι → σ))
  let near (x y : ι → σ) := ∀ a, a ≠ i → a ≠ j → x a=y a
  have upper (y : ι → σ) : (X.filter fun x => near x y).card ≤ (Fintype.card σ)^2 := by
    let A := X.filter fun x => near x y
    let enc (x : A) := (x.val i, x.val j)
    have inj : Function.Injective enc := by
      intro u v eq
      apply Subtype.ext
      funext a
      by_cases ai : a=i
      · subst a; exact congrArg Prod.fst eq
      by_cases aj : a=j
      · subst a; exact congrArg Prod.snd eq
      exact ((mem_filter.mp u.property).2 a ai aj).trans ((mem_filter.mp v.property).2 a ai aj).symm
    change A.card ≤ _
    simpa only [Fintype.card_coe, Fintype.card_prod, pow_two] using Fintype.card_le_of_injective enc inj
  calc
    _ = ∑ _x ∈ X, k := by simp [X]
    _ ≤ ∑ x ∈ X, (good.filter (near x)).card := sum_le_sum (fun x _ => many x)
    _ = ∑ x ∈ X, ∑ y ∈ good, if near x y then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole]
      rfl
    _ = ∑ y ∈ good, ∑ x ∈ X, if near x y then (1 : ℕ) else 0 := sum_comm
    _ = ∑ y ∈ good, (X.filter fun x => near x y).card := by
      apply sum_congr rfl
      intro y _
      rw [sum_boole]
      rfl
    _ ≤ ∑ _y ∈ good, (Fintype.card σ)^2 := sum_le_sum (fun y _ => upper y)
    _ = _ := by simp


theorem average_at_two [Nonempty σ] (D : Finset β) (dead : (ι → σ) → Finset β) (d k : ℕ)
    (cap : ∀ x, (dead x).card ≤ d)
    (repair : ∀ z ∈ D, ∃ i j : ι, ∀ x : ι → σ,
      k ≤ (univ.filter (fun y : ι → σ => z ∈ dead y ∧ ∀ a, a ≠ i → a ≠ j → x a=y a)).card) :
    D.card * k ≤ d * (Fintype.card σ)^2 := by
  classical
  let X := (univ : Finset (ι → σ))
  let E (z : β) := X.filter (fun x => z ∈ dead x)
  have freq (z : β) (hz : z ∈ D) : X.card * k ≤ (E z).card * (Fintype.card σ)^2 := by
    obtain ⟨i, j, full⟩ := repair z hz
    apply count_at_two i j
    intro x
    apply (full x).trans
    apply card_le_card
    intro y hy
    obtain ⟨_, h, away⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, away⟩
  have inc : ∑ z ∈ D, (E z).card ≤ X.card * d := by
    calc
      _ = ∑ z ∈ D, ∑ x ∈ X, if z ∈ dead x then (1 : ℕ) else 0 := by simp [E, sum_boole]
      _ = ∑ x ∈ X, ∑ z ∈ D, if z ∈ dead x then (1 : ℕ) else 0 := sum_comm
      _ ≤ ∑ _x ∈ X, d := sum_le_sum fun x _ => by
        rw [sum_boole]
        exact (card_le_card (show D.filter (fun z => z ∈ dead x) ⊆ dead x from fun z h => (mem_filter.mp h).2)).trans (cap x)
      _ = _ := by simp
  have h : D.card * (X.card * k) ≤ (∑ i ∈ D, (E i).card) * (Fintype.card σ)^2 := calc
    _ = ∑ _i ∈ D, X.card * k := by simp
    _ ≤ ∑ i ∈ D, (E i).card * (Fintype.card σ)^2 := sum_le_sum freq
    _ = _ := (sum_mul _ _ _).symm
  have combined := h.trans (Nat.mul_le_mul_right _ inc)
  have normalized : X.card * (D.card * k) ≤ X.card * (d * (Fintype.card σ)^2) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using combined
  exact Nat.le_of_mul_le_mul_left normalized (by change 0 < Fintype.card (ι → σ); exact Fintype.card_pos)

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.count_at_two
#print axioms Green51MatchingFrequency.average_at_two
