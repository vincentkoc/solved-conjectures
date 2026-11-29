import Green51JointPartSampling
import Green51BalancedOmissionErrors

/-! # Joint omission probabilities over prescribed colours and directions -/

open scoped Pointwise

open Real Finset Green51PartitionFailure
open scoped Classical Pointwise BigOperators
namespace Green51BalancedOmissions
variable {V ι : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V] [DecidableEq ι]

theorem missing_sample (A T : Finset V) (k : ℕ) :
    subset_fraction A k (fun C => Disjoint (C+C) T) = omission_rate A T k := by
  classical
  unfold subset_fraction omission_rate
  congr 3
  ext S
  simp [avoiding]

theorem joint_missing_bounds (I : Finset ι) (C T : ι → Finset V) (K s : ℕ) (kp : 1 ≤ K)
    (size : ∀ i∈I,K ≤ (C i).card ∧ (C i).card ≤ K+1)
    (sep : ∀ i∈I,∀ j∈I,i≠j → Disjoint (C i) (C j))
    (nz : ∀ i∈I,0∉T i) (width : ∀ i∈I,(T i).card ≤ s)
    (len : I.card ≤ s) (scale : 2*(3*s+1)*(K+1) ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    let m : ℝ := ∑ i∈I,((T i).card:ℝ)
    let E := I.card*balanced_error N K s
    let Q := event_mean (observed C (fun i B => Disjoint (B+B) (T i)) I)
    exp (-m*((K:ℝ)^2/(2*N))-E) ≤ Q ∧ Q ≤ exp (-m*((K:ℝ)^2/(2*N))+E) := by
  intro N m E Q
  let e := balanced_error N K s
  let a := (K:ℝ)^2/(2*N)
  let P := fun i (B : Finset V) => Disjoint (B+B) (T i)
  let lo := fun i => exp (-((T i).card:ℝ)*a-e)
  let hi := fun i => exp (-((T i).card:ℝ)*a+e)
  have budget : ∑ j∈I,(C j).card ≤ s*(K+1) := by
    calc _ ≤ ∑ _j∈I,(K+1) := sum_le_sum fun j hj => (size j hj).2
         _ = I.card*(K+1) := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ len
  have bound (i : ι) (mem : i∈I) (B : Finset V) (used : Fintype.card V-B.card ≤ ∑ j∈I,(C j).card) :
      lo i ≤ subset_fraction B (C i).card (P i) ∧ subset_fraction B (C i).card (P i) ≤ hi i := by
    obtain ⟨pos,key⟩ := one_cell_log B (T i) (nz i mem) K s (C i).card kp
      (size i mem).1 (size i mem).2 (width i mem) (used.trans budget) scale
    dsimp only [P]
    rw [missing_sample]
    have p := abs_le.mp key
    change -e ≤ log _ + (T i).card*K^2/(2*N) ∧ log _ + (T i).card*K^2/(2*N) ≤ e at p
    simp only [mul_div_assoc] at p
    dsimp only [lo,hi]
    rw [←exp_log pos]
    constructor <;> apply exp_le_exp.mpr <;> dsimp only [a] <;> linarith only [p.1,p.2]
  have key := joint_cell_bounds I C P lo hi (fun i _ => ⟨(exp_pos _).le,(exp_pos _).le⟩) sep bound
  have sumx : (∑ i∈I,-((T i).card:ℝ)*a) = -m*a := by
    rw [←sum_mul,←sum_neg_distrib]
  have low : ∏ i∈I,lo i=exp (-m*a-E) := by
    simp only [lo,←exp_sum,sum_sub_distrib,sumx,sum_const,nsmul_eq_mul]
    rfl
  have high : ∏ i∈I,hi i=exp (-m*a+E) := by
    simp only [hi,←exp_sum,sum_add_distrib,sumx,sum_const,nsmul_eq_mul]
    rfl
  rwa [low,high] at key

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.missing_sample
#print axioms Green51BalancedOmissions.joint_missing_bounds
