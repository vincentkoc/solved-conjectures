import Erdos478HalfPairAssembly
import Erdos478SplitCollisionStarts

/-! Both open halves of the canonical factorial domain retain a triangular collision deficit. -/
namespace Erdos478.RobustHalves
open Finset EffectiveResolvent
noncomputable section

def HalfWitness (n H p : ℕ) : Prop :=
  p.Prime ∧ ∀ J ∈ ({Ico 1 (p/2), Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ), (∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + H) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial % p)).card + pairCount n ≤ S.card + W.card

theorem complete_to_halves {n H p : ℕ} (np : 0 < n) (wit : CompleteEvenWitness n p)
    (size : (H + 2*(2*n) + 2)^((2*n)*(2*n)) < p) : HalfWitness n H p := by
  let : Fact p.Prime := ⟨wit.1⟩
  have one : 1 ≤ H + 2*(2*n) + 2 := by omega
  have exp : 2*n ≤ (2*n)*(2*n) := Nat.le_mul_of_pos_right _ (by omega)
  have fac : (2*n).factorial < p := (Nat.factorial_le_pow _).trans_lt
    ((Nat.pow_le_pow_left (by omega : 2*n ≤ H + 2*(2*n) + 2) (2*n)).trans_lt
      ((Nat.pow_le_pow_right one exp).trans_lt size))
  have two : 2 ≤ (2*n).factorial := Nat.factorial_le (by omega : 2 ≤ 2*n)
  have odd : p = 2*(p/2)+1 := by
    rcases wit.1.eq_two_or_odd with eq|modd <;> omega
  refine ⟨wit.1,?_⟩
  intro J hJ W width
  apply assemble_half wit.1 J size _ W width
  intro r
  let q := r.val + 1
  have cap : 2*q ≤ 2*n := by dsimp [q]; have := r.isLt; omega
  have fq := (Nat.factorial_le cap).trans_lt fac
  obtain ⟨low,high,_⟩ := prime_half_counts odd (Nat.succ_pos r.val) cap size fq (complete_start_count wit r fq)
  have hJ' : J = Ico 1 (p/2) ∨ J = Ioo (p/2) p := by simpa using hJ
  rcases hJ' with rfl|rfl
  · have id : inside (Ico 1 (p/2)) p (2*q) = (starts (2*q) p).filter (fun i => i + 2*q < p/2) := by
      apply filter_congr
      intro i hi
      have low := (mem_starts.mp hi).1
      simp only [mem_Ico]
      omega
    exact (id ▸ low).ge
  · have id : inside (Ioo (p/2) p) p (2*q) = (starts (2*q) p).filter (fun i => p/2 < i) := by
      apply filter_congr
      intro i hi
      have top := (mem_starts.mp hi).2.2.1
      simp only [mem_Ioo]
      omega
    exact (id ▸ high).ge

#print axioms HalfWitness
#print axioms complete_to_halves
end
end Erdos478.RobustHalves
