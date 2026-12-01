import RefactorableRootCountBound
import RefactorableOriginalEndpoints

/-! Counts for the pinned consecutive-pair predicate and for odd refactorable endpoints. -/
namespace RefactorableNumber.SquareRootCount
open Finset Real

theorem original_count_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 16 ≤ X →
      ((max (adjacentStarts X).card (oddRefactorables X).card):ℝ) ≤
        C*sqrt X/(log X)^(1-(sqrt 3)⁻¹) := by
  obtain ⟨D,dp,rootCount⟩ := root_count_bound
  let s : ℝ := 1-(sqrt 3)⁻¹
  have sp : 0 ≤ s := sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_sqrt_of_sq_le (by norm_num)))
  refine ⟨4*D*(2:ℝ)^s,by positivity,?_⟩
  intro X large
  let B := X.sqrt+1
  have bs : 4 ≤ X.sqrt := Nat.le_sqrt'.mpr large
  have big : 4 ≤ B := by dsimp [B]; omega
  have cap : X+1 ≤ B^2 := Nat.lt_succ_sqrt' X
  have xp : 1 < (X:ℝ) := by exact_mod_cast (by omega : 1 < X)
  have br : 1 < (B:ℝ) := by exact_mod_cast (by omega : 1 < B)
  have lxp := log_pos xp
  have lbp := log_pos br
  have height : (B:ℝ) ≤ 2*sqrt X := by
    have a := Real.nat_sqrt_le_real_sqrt (a:=X)
    have b : 1 ≤ sqrt X := le_sqrt_of_sq_le (by nlinarith)
    dsimp [B]; push_cast; linarith
  have up : log (X:ℝ) ≤ 2*log B := by
    have bound : (X:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast (Nat.le_succ X).trans cap
    have h := log_le_log (by linarith) bound
    simpa only [log_pow,Nat.cast_ofNat] using h
  have den := rpow_le_rpow lxp.le up sp
  rw [mul_rpow (by norm_num : 0 ≤ (2:ℝ)) lbp.le] at den
  have denom : 1/(log B)^s ≤ (2:ℝ)^s/(log (X:ℝ))^s := by
    rw [div_le_div_iff₀ (rpow_pos_of_pos lbp _) (rpow_pos_of_pos lxp _),one_mul]
    exact den
  have size : max (adjacentStarts X).card (oddRefactorables X).card ≤ 2*(roots B).card :=
    max_le (adjacent_count cap) ((odd_endpoint_count ((Nat.le_succ X).trans cap)).trans (by omega))
  have a := Nat.cast_le (α:=ℝ).mpr size
  push_cast only [Nat.cast_mul,Nat.cast_ofNat] at a
  rw [Nat.cast_max] at a
  have b := rootCount B big
  change _ ≤ D*B/(log B)^s at b
  calc
    max ((adjacentStarts X).card:ℝ) ((oddRefactorables X).card:ℝ) ≤ 2*(D*B/(log B)^s) :=
      a.trans (mul_le_mul_of_nonneg_left b (by norm_num))
    _ = (2*D)*(B:ℝ)*(1/(log B)^s) := by ring
    _ ≤ (2*D)*(2*sqrt X)*((2:ℝ)^s/(log X)^s) := by gcongr
    _ = (4*D*(2:ℝ)^s)*sqrt X/(log X)^s := by ring

theorem mem_starts {X n : ℕ} : n∈adjacentStarts X ↔
    n ≤ X ∧ n.IsRefactorable ∧ (n+1).IsRefactorable := by
  change n ∈ (Ioc 0 X).filter _ ↔ _
  simp only [mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.1.pos,h.1⟩,h.2⟩⟩

theorem mem_odd_endpoints {X n : ℕ} : n∈oddRefactorables X ↔
    n ≤ X ∧ Odd n ∧ n.IsRefactorable := by
  change n ∈ (Ioc 0 X).filter _ ↔ _
  simp only [mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.2.pos,h.1⟩,h.2⟩⟩

#print axioms RefactorableNumber.SquareRootCount.original_count_bound
#print axioms RefactorableNumber.SquareRootCount.mem_starts
#print axioms RefactorableNumber.SquareRootCount.mem_odd_endpoints
end RefactorableNumber.SquareRootCount
