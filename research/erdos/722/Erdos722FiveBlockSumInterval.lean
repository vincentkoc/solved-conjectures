import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Every total through 68m − 84 can be allocated among m local block intersections. -/
namespace Erdos722.FiveIntersectionSpectrum
open Finset

/-- Local common-block counts used in the interval construction. -/
def Allowed (a : ℕ) : Prop := a ≤ 14 ∨ a = 23 ∨ a = 24 ∨ a = 38 ∨ a = 68

private theorem three {j : ℕ} (hj : j ≤ 120) :
    ∃ a b c : ℕ, Allowed a ∧ Allowed b ∧ Allowed c ∧ a+b+c=j := by
  unfold Allowed
  by_cases h₁ : j ≤ 42
  · exact ⟨min j 14, min (j-14) 14, j-28, by omega⟩
  by_cases h₂ : j ≤ 66
  · exact ⟨38, min (j-38) 14, j-52, by omega⟩
  by_cases h₃ : j ≤ 76
  · exact ⟨38, 24, j-62, by omega⟩
  by_cases h₄ : j ≤ 96
  · exact ⟨68, min (j-68) 14, j-82, by omega⟩
  by_cases h₅ : j ≤ 105
  · exact ⟨68, 23, j-91, by omega⟩
  exact ⟨68, 38, j-106, by omega⟩

theorem allocate {m j : ℕ} (hm : 3≤m) (hj : j+84≤68*m) :
    ∃ f : Fin m → ℕ, (∀ i, Allowed (f i)) ∧ ∑ i, f i=j := by
  induction m, hm using Nat.le_induction generalizing j with
  | base =>
    obtain ⟨a,b,c,ha,hb,hc,eq⟩ := three (by omega : j≤120)
    refine ⟨![a,b,c], ?_, ?_⟩
    · intro i
      fin_cases i <;> assumption
    · simpa [Fin.sum_univ_succ,Nat.add_assoc] using eq
  | succ m hm ih =>
    let a := if j+84≤68*m then 0 else 68
    have ha : Allowed a := by unfold a Allowed; split <;> omega
    have cap : j-a+84≤68*m := by dsimp [a]; split <;> omega
    obtain ⟨f,hf,eq⟩ := ih cap
    refine ⟨Fin.cons a f, Fin.forall_fin_succ.mpr ⟨ha,hf⟩, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,eq]
    dsimp [a]
    split <;> omega

#print axioms allocate
end Erdos722.FiveIntersectionSpectrum
