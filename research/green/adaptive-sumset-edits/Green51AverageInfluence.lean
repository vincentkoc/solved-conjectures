import Green51TranslatedInfluence

/-! # A deterministic centering identity for all absent, inserted, and deleted labels -/

open scoped Pointwise

open Finset Green53BasisHoles Green51BalancedOmissions
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

def raw_score {n : ℕ} (A : Finset (Cube n)) (x : Cube n) := (A.filter fun y => x+y∉A+A).card

theorem raw_total {n : ℕ} (A : Finset (Cube n)) :
    ∑ x : Cube n,raw_score A x = A.card*(A+A)ᶜ.card := by
  classical
  have line (y : Cube n) : ∑ x : Cube n, (if x+y∉A+A then 1 else 0 : ℕ)=(A+A)ᶜ.card := by
    have eq : (univ.filter fun x : Cube n => x+y∉A+A)=Green51BalancedOmissions.translate y (A+A)ᶜ := by
      ext x;simp [mem_translate]
    rw [←card_filter,eq,translate_card]
  simp only [raw_score,card_filter]
  rw [sum_comm]
  simp only [line,sum_const,nsmul_eq_mul]
  rfl

theorem point_correction {n : ℕ} (A : Finset (Cube n)) (x : Cube n) :
    raw_score A x ≤ influence A x ∧ influence A x ≤ raw_score A x + (if x∈A then A.card else 0) := by
  by_cases mem : x∈A
  · have zero : raw_score A x=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact (mem_filter.mp hy).2 (add_mem_add mem (mem_filter.mp hy).1)
    simpa [mem,zero] using fresh_bound A x
  · simp [influence,fresh_points,raw_score,erase_eq_of_notMem mem,mem]

theorem aggregate_correction {n : ℕ} (A : Finset (Cube n)) :
    A.card*(A+A)ᶜ.card ≤ ∑ x : Cube n,influence A x ∧
      ∑ x : Cube n,influence A x ≤ A.card*(A+A)ᶜ.card+A.card^2 := by
  classical
  rw [←raw_total]
  refine ⟨sum_le_sum (fun x _ => (point_correction A x).1),?_⟩
  have h := sum_le_sum (s:=univ) (fun x _ => (point_correction A x).2)
  simpa [sum_add_distrib,sq,mul_comm] using h

theorem common_center {n : ℕ} (A : Finset (Cube n)) {m τ : ℝ}
    (close : ∀ y : Cube n, |(influence A y:ℝ)-m|≤τ) (x : Cube n) :
    |(influence A x:ℝ)-A.card*((A+A)ᶜ.card:ℝ)/(2:ℝ)^n| ≤ 2*τ+(A.card:ℝ)^2/(2:ℝ)^n := by
  let N : ℝ := 2^n
  have np : 0<N := by dsimp [N];positivity
  have order : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
  have low := sum_le_sum (s:=univ) (fun y _ => (show m-τ ≤ (influence A y:ℝ) by have h := (abs_le.mp (close y)).1;linarith))
  have high := sum_le_sum (s:=univ) (fun y _ => (show (influence A y:ℝ) ≤ m+τ by have h := (abs_le.mp (close y)).2;linarith))
  simp only [sum_const,card_univ,order,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at low high
  obtain ⟨a,b⟩ := aggregate_correction A
  have left : (A.card:ℝ)*(A+A)ᶜ.card ≤ ∑ y : Cube n,(influence A y:ℝ) := by exact_mod_cast a
  have right : (∑ y : Cube n,(influence A y:ℝ)) ≤ (A.card:ℝ)*(A+A)ᶜ.card+(A.card:ℝ)^2 := by exact_mod_cast b
  change N*(m-τ) ≤ _ at low
  change _ ≤ N*(m+τ) at high
  have h := abs_le.mp (close x)
  have a₁ := mul_le_mul_of_nonneg_left h.1 np.le
  have a₂ := mul_le_mul_of_nonneg_left h.2 np.le
  change |(influence A x:ℝ)-A.card*((A+A)ᶜ.card:ℝ)/N| ≤ 2*τ+(A.card:ℝ)^2/N
  rw [abs_le]
  constructor <;> field_simp [np.ne'] <;> nlinarith only [low,high,left,right,a₁,a₂]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.raw_score
#print axioms Green51RootedSumsetInfluence.raw_total
#print axioms Green51RootedSumsetInfluence.point_correction
#print axioms Green51RootedSumsetInfluence.aggregate_correction
#print axioms Green51RootedSumsetInfluence.common_center
