import Green37AlignedQuotientStacks

/-! # Integer bounds and exact full-period minima for the upstream arithmetic Kakeya quantity -/

open Finset Green37LiteralAPWitness Green37BalancedResidueStacks Green37AlignedQuotientStacks

namespace Green37CommonPeriodMinimum

def divisorMax (N x : ℕ) : ℕ := height (directions N) id x
def weight (N L : ℕ) : ℕ := ∑ x ∈ range L, divisorMax N x
def period (N : ℕ) : ℕ := (directions N).lcm id

theorem period_pos (N : ℕ) : 0 < period N := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun d hd => Nat.ne_of_gt (show 0 < d from (mem_Icc.mp hd).1))

theorem divides_period (N d : ℕ) (hd : d ∈ directions N) : d ∣ period N :=
  Finset.dvd_lcm (f := id) hd

theorem floor_sum (N k L : ℕ) (lp : 0 < L) (common : ∀ d ∈ directions N, d ∣ L) :
    (∑ x ∈ range L, k * divisorMax N x / L) ≤ Green37.m N k := by
  obtain ⟨A,card,cover⟩ := attained N k
  obtain ⟨a,lines⟩ := (all_lines A N k).mp cover
  have lo := floor_lower A (directions N) L k lp a common lines
  have eq (d : ℕ) (hd : d ∈ directions N) : k / (L / d) = k * d / L := by
    have dp : 0 < d := (mem_Icc.mp hd).1
    obtain ⟨n,rfl⟩ := common d hd
    simp only [Nat.mul_div_cancel_left _ dp]
    rw [Nat.mul_comm d n, Nat.mul_div_mul_right _ _ dp]
  have mono : Monotone (fun d : ℕ => k * d / L) :=
    fun _ _ pq => Nat.div_le_div_right (Nat.mul_le_mul_left _ pq)
  rw [←card]
  convert lo using 1
  apply Finset.sum_congr rfl
  intro x _
  rw [height_congr _ _ _ eq,map_height _ _ mono (by simp)]
  rfl

theorem upper_floor_sum (N k L : ℕ) (lp : 0 < L) (common : ∀ d ∈ directions N, d ∣ L) :
    (aligned N k).card ≤ (∑ x ∈ range L, k * divisorMax N x / L) + L := by
  have hi := upper_stack N k L lp (fun d => k*d/L+1) common (fun d _ => by
    have h := Nat.mod_lt (k*d) lp
    have eq := Nat.mod_add_div (k*d) L
    rw [Nat.add_mul,one_mul,Nat.mul_comm (k*d/L) L]
    omega)
  have bound (x : ℕ) : height (directions N) (fun d => k*d/L+1) x ≤ k*divisorMax N x/L+1 := by
    apply Finset.sup_le
    intro d hd
    have le : d ≤ divisorMax N x := Finset.le_sup (f := id) hd
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ le)) _
  calc
    (aligned N k).card ≤ _ := hi
    _ ≤ ∑ x ∈ range L, (k*divisorMax N x/L+1) := sum_le_sum fun x _ => bound x
    _ = _ := by simp [sum_add_distrib]

theorem exact_period (N L t : ℕ) (lp : 0 < L) (common : ∀ d ∈ directions N, d ∣ L) :
    Green37.m N (t*L) = t*weight N L ∧ (aligned N (t*L)).card = t*weight N L := by
  have hi := upper_stack N (t*L) L lp (fun d => t*d) common (fun d _ => by
    rw [Nat.mul_right_comm])
  have lo := floor_sum N (t*L) L lp common
  have hheight (x : ℕ) : height (directions N) (fun d => t*d) x = t*divisorMax N x :=
    map_height _ _ (fun _ _ pq => Nat.mul_le_mul_left _ pq) (by simp) x
  simp only [hheight,weight,Finset.mul_sum] at hi ⊢
  have cancel (d : ℕ) : t * L * d / L = t * d := by
    rw [Nat.mul_right_comm,Nat.mul_div_cancel _ lp]
  simp only [cancel] at lo
  have mid := upper N (t*L)
  exact ⟨le_antisymm (mid.trans hi) lo,le_antisymm hi (lo.trans mid)⟩

theorem exact_lcm (N t : ℕ) : Green37.m N (t*period N) = t*weight N (period N) :=
  (exact_period N (period N) t (period_pos N) (divides_period N)).1

#print axioms period_pos
#print axioms divides_period
#print axioms floor_sum
#print axioms upper_floor_sum
#print axioms exact_period
#print axioms exact_lcm

end Green37CommonPeriodMinimum
