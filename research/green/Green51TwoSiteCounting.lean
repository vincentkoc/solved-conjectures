import Mathlib.Data.Fintype.BigOperators
import Green51CircuitUnionBudget

/-! # Counting assignments that can be changed at two sites -/

open Finset
open scoped Classical
namespace Green51SixBlocks
variable {ι σ β : Type*} [Fintype ι] [Fintype σ] [DecidableEq σ] [DecidableEq β]

/-- Repairing any assignment at two prescribed sites costs at most the square of the alphabet size. -/
theorem two_site_count (i j : ι) (good : Finset (ι → σ))
    (repair : ∀ x : ι → σ, ∃ y ∈ good, ∀ k, k ≠ i → k ≠ j → y k = x k) :
    Fintype.card (ι → σ) ≤ good.card * (Fintype.card σ)^2 := by
  classical
  choose y hy same using repair
  let enc (x : ι → σ) : good × (σ × σ) := (⟨y x, hy x⟩, x i, x j)
  have inj : Function.Injective enc := by
    intro a b h
    have eq : y a = y b := congrArg (fun t : good × (σ × σ) => (t.1 : ι → σ)) h
    have ai : a i = b i := congrArg (fun t : good × (σ × σ) => t.2.1) h
    have aj : a j = b j := congrArg (fun t : good × (σ × σ) => t.2.2) h
    funext k
    by_cases ik : k=i
    · simpa [ik] using ai
    by_cases jk : k=j
    · simpa [jk] using aj
    exact (same a k ik jk).symm.trans ((congrFun eq k).trans (same b k ik jk))
  simpa [pow_two] using Fintype.card_le_of_injective enc inj

theorem two_site_average [Nonempty σ] (D : Finset β) (dead : (ι → σ) → Finset β) (d : ℕ)
    (cap : ∀ x, (dead x).card ≤ d)
    (repair : ∀ z ∈ D, ∃ i j : ι, ∀ x : ι → σ,
      ∃ y : ι → σ, z ∈ dead y ∧ ∀ k, k ≠ i → k ≠ j → y k = x k) :
    D.card ≤ d * (Fintype.card σ)^2 := by
  classical
  let X := (univ : Finset (ι → σ))
  let E (z : β) := X.filter fun x => z ∈ dead x
  have freq (z) (hz : z ∈ D) : X.card ≤ (E z).card * (Fintype.card σ)^2 := by
    obtain ⟨i, j, fix⟩ := repair z hz
    apply two_site_count i j
    intro x
    obtain ⟨y, hit, away⟩ := fix x
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, hit⟩, away⟩
  have incidence : ∑ z ∈ D, (E z).card ≤ X.card * d := by
    calc
      _ = ∑ z ∈ D, ∑ x ∈ X, if z ∈ dead x then 1 else 0 := by simp [E, Finset.sum_boole]
      _ = ∑ x ∈ X, ∑ z ∈ D, if z ∈ dead x then 1 else 0 := sum_comm
      _ ≤ ∑ _x ∈ X, d := sum_le_sum fun x _ => by
        rw [sum_boole]
        exact (card_le_card (show D.filter (fun z => z ∈ dead x) ⊆ dead x from fun z h => (mem_filter.mp h).2)).trans (cap x)
      _ = _ := by simp
  have total := sum_le_sum freq
  rw [← sum_mul] at total
  simp only [sum_const, smul_eq_mul] at total
  have result := total.trans (Nat.mul_le_mul_right _ incidence)
  rw [mul_comm D.card X.card, Nat.mul_assoc] at result
  exact Nat.le_of_mul_le_mul_left result (by change 0 < Fintype.card (ι → σ); exact Fintype.card_pos)

end Green51SixBlocks
#print axioms Green51SixBlocks.two_site_count
#print axioms Green51SixBlocks.two_site_average
