import SquareRootShiftBitScale
import SquareRootShiftMomentDetermination
import SquareRootSpanPromise

/-! The pinned bit-scale machine compares additive clusters after cancellation of shared summands. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real RadicalSeparation

private theorem root_perm {a b : List ℕ} (h : a.Perm b) : rootSum a = rootSum b :=
  by
    induction h with
    | nil => rfl
    | cons x h ih => exact congrArg (√(x:ℝ) + ·) ih
    | swap x y l => exact add_left_comm _ _ (rootSum l)
    | trans _ _ he hf => exact he.trans hf

private theorem root_append (a b : List ℕ) : rootSum (a++b)=rootSum a+rootSum b := by
  simp [rootSum]

private theorem cancelled_scale {A B a b c : List ℕ} {r H T : ℕ} (hT : 0<T)
    (pa : A.Perm (c++translate T a)) (pb : B.Perm (c++translate T b))
    (hr : r ≤ a.length+b.length) (width : ∀ m ∈ a++b, m≤H)
    (lower : ∀ j<r, moment a j=moment b j) (diff : moment a r≠moment b r)
    (height : 2*(a.length+b.length)*H^(r+1) ≤ T) (lt : rootSum B<rootSum A) :
    1 ≤ (rootSum A-rootSum B) * (2^((inputBits A B+1)^2) : ℕ) := by
  have eqA := (root_perm pa).trans (root_append ..)
  have eqB := (root_perm pb).trans (root_append ..)
  have hlt : rootSum (translate T b) < rootSum (translate T a) := by linarith only [eqA,eqB,lt]
  have hne : a ≠ [] := by
    intro e
    rw [e] at hlt
    change rootSum (translate T b) < 0 at hlt
    have nonneg : 0 ≤ rootSum (translate T b) := List.sum_nonneg (fun z hz => by
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hz
      exact Real.sqrt_nonneg _)
    linarith
  have hbase : T ≤ 2^(inputBits A B) := by
    have sumA : A.sum = c.sum+(translate T a).sum := by simpa using pa.sum_eq
    have hmass := mass_width A B
    cases a with
    | nil => contradiction
    | cons x a =>
      change A.sum = c.sum + (T+x+(translate T a).sum) at sumA
      omega
  have hlen : r ≤ inputBits A B := by
    have lA := pa.length_eq
    have lB := pb.length_eq
    simp only [List.length_append,translate,List.length_map] at lA lB
    have len := total_length_le_bits A B
    omega
  have g := gap_units hT width lower diff height hlt
  calc
    _ ≤ _ := g
    _ = (rootSum A-rootSum B)*(2*(4*T)^r : ℕ) := by rw [eqA,eqB]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast scale_le_square hbase hlen) (sub_nonneg.mpr lt.le)

/-- The least differing offset moment gives a sufficient precision, even in the presence of
arbitrary identical summands on both sides. -/
theorem machine_at_first {A B a b c : List ℕ} {r H T : ℕ} (hT : 0<T)
    (pa : A.Perm (c++translate T a)) (pb : B.Perm (c++translate T b))
    (hr : r ≤ a.length+b.length) (width : ∀ m ∈ a++b, m≤H)
    (lower : ∀ j<r, moment a j=moment b j) (diff : moment a r≠moment b r)
    (height : 2*(a.length+b.length)*H^(r+1) ≤ T) :
    machineTest 0 (A,B)=squareRootSumTwoSided A B := by
  exact compare_of_gap (cancelled_scale hT pa pb hr width lower diff height) (by rfl)

/-- After deleting a shared list, the remaining radicands lie in a sufficiently narrow
interval. Permutations, repetitions, and unequal list lengths are allowed. -/
def Cluster (A B : List ℕ) : Prop :=
  ∃ (a b c : List ℕ) (T H : ℕ), 0<T ∧ 1≤H ∧ A.Perm (c++translate T a) ∧
    B.Perm (c++translate T b) ∧ (∀ m ∈ a++b, m≤H) ∧
    2*(a.length+b.length)*H^(distinctOffsets a b) ≤ T

theorem machine_correct {A B : List ℕ} (promise : Cluster A B) :
    machineTest 0 (A,B)=squareRootSumTwoSided A B := by
  obtain ⟨a,b,c,T,H,hT,hH,pa,pb,width,height⟩ := promise
  by_cases eq : a.Perm b
  · have e : rootSum A = rootSum B := by
      rw [root_perm pa,root_perm pb,root_append,root_append]
      exact congrArg _ (root_perm (eq.map (T+·)))
    apply compare_of_gap (t:=0) (fun h => (h.ne e.symm).elim) (by simp)
  · obtain ⟨r,hr,lower,diff⟩ := first_moment_of_not_perm eq
    apply machine_at_first hT pa pb (hr.le.trans (distinct_le_length a b)) width lower diff
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hH (by omega))).trans height

#print axioms PolyTime.RadicalShift.machine_at_first
#print axioms PolyTime.RadicalShift.machine_correct

end PolyTime.RadicalShift
