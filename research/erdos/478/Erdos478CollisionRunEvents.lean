import Erdos478ConditionedGapWealth

/-! Runs in the ordered gap schedule concern consecutive lengths on that
schedule. Their starting positions are ranks in the list of lengths. -/
namespace Erdos478.CollisionRuns
open StoppedGaps

def prefixEvent (n : ℕ) (P : History → Prop) : Prop :=
  ∀ x y,(∀ i<n,x i=y i) → (P x ↔ P y)

def runAt (hit : Bool) (a r : ℕ) (x : History) : Prop :=
  ∀ j<r,(0<x (a+j) ↔ hit=true)

def hasRun (hit : Bool) (T r : ℕ) (x : History) : Prop :=
  ∃ a,a+r≤T ∧ runAt hit a r x

def noAlignedHits (r m : ℕ) (x : History) : Prop :=
  ∀ i<m,¬runAt true (i*r) r x

theorem run_succ (hit : Bool) (a r : ℕ) (x : History) :
    runAt hit a (r+1) x ↔ runAt hit a r x ∧ (0<x (a+r) ↔ hit=true) := by
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (by omega),h r (by omega)⟩
  · rintro ⟨h,k⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact h j lt
    · exact k

theorem run_prefix (hit : Bool) {n a r : ℕ} (h : a+r≤n) : prefixEvent n (runAt hit a r) := by
  intro x y eq
  unfold runAt
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ by rw [eq (a+j) (by omega)]

theorem aligned_prefix (r m : ℕ) : prefixEvent (m*r) (noAlignedHits r m) := by
  intro x y eq
  unfold noAlignedHits
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have le : (i+1)*r≤m*r := Nat.mul_le_mul_right r hi
  rw [Nat.add_mul,one_mul] at le
  exact not_congr (run_prefix true le x y eq)

theorem no_run_implies_no_aligned {T r m : ℕ} (hm : m*r≤T) (x : History) :
    ¬hasRun true T r x → noAlignedHits r m x := by
  intro h i hi run
  apply h
  have hle := (Nat.mul_le_mul_right r hi).trans hm
  exact ⟨i*r,by simpa only [Nat.succ_mul] using hle,run⟩

#print axioms prefixEvent
#print axioms runAt
#print axioms hasRun
#print axioms noAlignedHits
#print axioms run_succ
#print axioms run_prefix
#print axioms aligned_prefix
#print axioms no_run_implies_no_aligned
end Erdos478.CollisionRuns
