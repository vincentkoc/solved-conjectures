import Green39GapKeyNeighborhoods
import Green39TrimmedTupleBounds

/-! # A finite binomial-moment bound for a singly punctured cyclic interval -/

open Finset Real Green39SpacingEdgeCoordinates Green39TrimmedTupleBounds
open Green39HoleGapMarginal Green39GapKeyNeighborhoods
open scoped Classical

namespace Green39LocalObstructionMoments

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem intensity_nonneg (k n m t : ℕ) : 0 ≤ intensity k n m t := by
  let r := decay k n
  have rp : 0 ≤ r := (exp_pos _).le
  have small : r ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have bound : r^(m+t) ≤ r^m := by
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg rp _) (pow_le_one₀ rp small)
  change 0 ≤ r^m+r^(m-1)-r^(m+t)
  linarith [pow_nonneg rp (m-1)]

noncomputable def moment (σ : I ≃ I) (n m t j : ℕ) : ℝ :=
  (∑ f ∈ samples I n, (((Green39SpacingSampleTrim.trim σ (keys σ m t f)).card.choose j):ℝ)) /
    (tail (Fintype.card I) n 0:ℝ)

theorem finite_bound (σ : I ≃ I) (one : ∀ i, i ≠ σ i) (two : ∀ i, i ≠ σ (σ i))
    {n m t j : ℕ} (inside : t < m) (room : j*(m+t) < n) :
    let k := Fintype.card I
    let D : ℝ := tail k n 0
    let M := intensity k n m t^j
    let E := err k n m t j
    let A := (j:ℝ)*adjacent k n m t j/D
    |moment σ n m t j-(k.choose j:ℝ)*M| ≤ (k.choose j:ℝ)*(E+A)+(allowance k j:ℝ)*M := by
  intro k D M E A
  let C := (univ : Finset I).powersetCard j
  let P := fun S : Finset I => (trimCount σ n m t S:ℝ)/D
  have kpos : 0 < k := Fintype.card_pos
  have dpos : 0 < D := by
    dsimp [D,tail]
    exact_mod_cast Nat.choose_pos (show n ≤ k+(n-0)-1 by omega)
  have mn : 0 ≤ M := pow_nonneg (intensity_nonneg ..) _
  have en : 0 ≤ E := by dsimp [E,err,decay,Green39UniformSpacingApproximation.penalty]; positivity
  have an : 0 ≤ A := by dsimp [A]; positivity
  have pn (S : Finset I) : 0 ≤ P S := by dsimp [P]; positivity
  have size : C.card=k.choose j := by simp [C,k]
  have sum_eq : moment σ n m t j=∑ S∈C,P S := by
    have h := Green39SpacingSampleTrim.binomial_moment (samples I n)
      (fun f => Green39SpacingSampleTrim.trim σ (keys σ m t f)) j
    unfold moment
    dsimp only [P]
    rw [←sum_div]
    congr 1
    exact_mod_cast h
  have high (S : Finset I) (hS : S∈C) : P S ≤ M+E := by
    have sz := (mem_powersetCard.mp hS).2
    by_cases sep : separate σ S
    · have h := (abs_le.mp (raw_error sep inside (sz ▸ room))).2
      rw [sz] at h
      have le : P S ≤ (rawCount σ n m t S:ℝ)/D :=
        div_le_div_of_nonneg_right (by exact_mod_cast trim_le σ n m t S) dpos.le
      linarith only [h,le]
    · simp only [P,zero sep,Nat.cast_zero,zero_div]
      exact add_nonneg mn en
  have low (S : Finset I) (hS : S∈C) :
      M ≤ P S+(E+A)+(if ¬distant σ S then M else 0) := by
    by_cases apart : distant σ S
    · simp only [apart,not_true_eq_false,if_false,add_zero]
      have sz := (mem_powersetCard.mp hS).2
      have h := (abs_le.mp (raw_error apart.1 inside (sz ▸ room))).1
      rw [sz] at h
      have le := loss (n:=n) apart inside
      rw [sz] at le
      have norm : (rawCount σ n m t S:ℝ)/D ≤ P S+A := by
        dsimp only [P,A]
        rw [←add_div]
        apply div_le_div_of_nonneg_right _ dpos.le
        exact_mod_cast le
      linarith only [h,norm]
    · simp only [apart,not_false_eq_true,if_true]
      linarith [pn S]
  have bad : ((C.filter fun S => ¬distant σ S).card:ℝ) ≤ (allowance k j:ℝ) := by
    exact_mod_cast bad_card σ one two j
  have lower := sum_le_sum low
  have upper := sum_le_sum high
  have count_weight : (∑ S∈C, if ¬distant σ S then M else 0)=
      ((C.filter fun S => ¬distant σ S).card:ℝ)*M := by
    rw [←sum_filter]
    simp
  simp only [sum_add_distrib,count_weight,sum_const,nsmul_eq_mul,size] at lower upper
  rw [sum_eq,abs_le]
  constructor <;> nlinarith only [lower,upper,mul_le_mul_of_nonneg_right bad mn,
    mul_nonneg (show 0 ≤ (k.choose j:ℝ) by positivity) an,
    mul_nonneg (show 0 ≤ (allowance k j:ℝ) by positivity) mn]

#print axioms intensity_nonneg
#print axioms finite_bound

end Green39LocalObstructionMoments
