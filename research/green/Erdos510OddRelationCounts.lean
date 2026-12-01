import Erdos510OddRelationDepth

/-! Integer tuple counts and the original positive-frequency sum. -/

open Finset Erdos510CosineGridFrequencies Erdos510OddRelationDepth

namespace Erdos510OddRelationCounts

def returns (A : Finset ℕ) (m : ℕ) : Finset (Fin m → ↥A × Bool) :=
  univ.filter (fun v => (∑ j,signed (fun i : ↥A => i.val) (v j))=0)

theorem cardinal (A : Finset ℕ) (m : ℕ) :
    words (fun i : ↥A => i.val) (fun _ => 1) m=((returns A m).card:ℝ) := by
  simp [words,returns]

theorem wave_sum (A : Finset ℕ) (θ : ℝ) :
    wave (fun i : ↥A => i.val) (fun _ => 1) θ = ∑ a ∈ A,Real.cos (a*θ) := by
  simp only [wave,one_mul]
  exact sum_coe_sort A (fun a : ℕ => Real.cos (a*θ))

theorem angle_of_no_return (A : Finset ℕ) (hz : 0∉A) (r : ℕ)
    (hr : 0<r) (hrn : r≤A.card) (none : returns A (2*r+1)=∅) :
    ∃ θ : ℝ, ∑ a ∈ A,Real.cos (a*θ) ≤ -Real.sqrt (((r+1)*(A.card+1-r):ℕ):ℝ)/2 := by
  let M := ∑ x ∈ A,x
  let N := (2*r+1)*M+1
  let _ : NeZero N := ⟨by dsimp [N]; omega⟩
  obtain ⟨t,ht⟩ := sqrt_depth (N:=N) (M:=M) (fun i : ↥A => i.val)
    (fun i => Nat.pos_of_ne_zero (fun e => hz (e ▸ i.property)))
    (fun i => single_le_sum (f:=fun x : ℕ => x) (fun _ _ => Nat.zero_le _) i.property) r hr
    (by simpa using hr.trans_le hrn) (Nat.lt_succ_self _) (by rw [cardinal,none]; simp)
  exact ⟨angle t,by simpa only [wave_sum,Fintype.card_coe] using ht⟩

end Erdos510OddRelationCounts
