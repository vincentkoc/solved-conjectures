import Green33CoverCountingMixing
import Green33Multiplicity

/-! A near-cover has a nearly uniform two-step distribution, including diagonal sums. -/
open Finset Green33Multiplicity
open scoped Pointwise
namespace Green33CoverCounting
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def doubleCount (A : Finset G) (x : G) := (A.filter fun a => a+a=x).card

omit [Fintype G] in
private theorem lower_two (A : Finset G) (x : G) (hx : x ∈ A+A) :
    2 ≤ reps A x + doubleCount A x := by
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hx
  have mem₁ : (a,b) ∈ (A×ˢA).filter (fun p => p.1+p.2=x) := by simp [ha,hb,eq]
  by_cases ab : a=b
  · subst b
    have d : 0<doubleCount A x := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩
    have r : 0<reps A x := card_pos.mpr ⟨_,mem₁⟩
    omega
  · have mem₂ : (b,a) ∈ (A×ˢA).filter (fun p => p.1+p.2=x) := by simp [ha,hb,add_comm b a,eq]
    have r : 1<reps A x := one_lt_card.mpr ⟨_,mem₁,_,mem₂,fun e => ab (congrArg Prod.fst e)⟩
    omega

/-- Total variation from the constant ordered multiplicity two, with a correction
for holes and diagonals. This holds for every finite abelian group. -/
theorem sum_deviation (A : Finset G) :
    ∑ x, |(reps A x : ℝ) - 2| ≤
      (A.card : ℝ)^2 + 2*A.card - 2*Fintype.card G + 4*(A+A)ᶜ.card := by
  classical
  have point (x : G) : |(reps A x : ℝ)-2| ≤
      reps A x - (2:ℝ) + 2*doubleCount A x + (if x∈(A+A)ᶜ then 4 else 0) := by
    apply abs_le.mpr
    by_cases hx : x ∈ A+A
    · have low : (2:ℝ) ≤ (reps A x : ℝ) + doubleCount A x := by exact_mod_cast lower_two A x hx
      simp only [mem_compl,hx,not_true_eq_false,if_false,add_zero,neg_le_sub_iff_le_add]
      constructor <;> linarith [Nat.cast_nonneg (doubleCount A x) (α:=ℝ)]
    · simp only [mem_compl,hx,not_false_eq_true,if_true]
      constructor <;> linarith [Nat.cast_nonneg (reps A x) (α:=ℝ),Nat.cast_nonneg (doubleCount A x) (α:=ℝ)]
  have sr : ∑ x, reps A x = A.card^2 := by
    simpa [reps,sq] using sum_card_fiberwise_eq_card_filter (A×ˢA) univ (fun p : G×G => p.1+p.2)
  have sd : ∑ x, doubleCount A x = A.card := by
    simpa [doubleCount] using sum_card_fiberwise_eq_card_filter A univ (fun a : G => a+a)
  have bd := sum_le_sum (s:=univ) (fun x _ => point x)
  have holes : (∑ x : G, if x∈(A+A)ᶜ then (4:ℝ) else 0) = 4*(A+A)ᶜ.card := by
    have setEq : univ.filter (fun x => x∈(A+A)ᶜ) = (A+A)ᶜ := by ext; simp
    rw [←sum_filter,setEq]
    simp [mul_comm]
  simp only [sum_add_distrib,sum_sub_distrib,holes] at bd
  simpa [←mul_sum,←Nat.cast_sum,sr,sd,mul_comm,
    sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using bd

private theorem pair_weight (A : Finset G) (w : G → ℝ) :
    ∑ r, (reps A r : ℝ)*w r = ∑ a ∈ A, ∑ b ∈ A, w (a+b) := by
  classical
  simp only [reps,card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]
  simp [sum_product]

/-- For every bounded centered test, the one-step mean is nearly constant
in quadratic mean, uniformly in the test. -/
theorem near_cover_mixing (A : Finset G) (f : G → ℝ) (unit : ∀ x, |f x|≤1)
    (centered : ∑ x, f x=0) :
    ∑ x, (∑ a ∈ A, f (x+a))^2 ≤ (Fintype.card G : ℝ)*
      ((A.card : ℝ)^2+2*A.card-2*Fintype.card G+4*(A+A)ᶜ.card) := by
  classical
  let L := ∑ z, |(reps A z : ℝ)-2|
  have max₂ (x : G) : |∑ a ∈ A, ∑ b ∈ A, f (x+a+b)| ≤ L := by
    have zero : ∑ z, f (x+z)=0 := (Fintype.sum_equiv (Equiv.addLeft x) (fun z => f (x+z)) f (fun _ => rfl)).trans centered
    have eq : (∑ z, ((reps A z : ℝ)-2)*f (x+z)) = ∑ a ∈ A, ∑ b ∈ A, f (x+a+b) := by
      simp_rw [sub_mul]
      rw [sum_sub_distrib,←mul_sum,zero,mul_zero,sub_zero,pair_weight]
      simp only [add_assoc]
    rw [←eq]
    apply (abs_sum_le_sum_abs ..).trans
    exact sum_le_sum fun z _ => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (unit _)
  exact (sum_translate_sq_le A f L (sum_nonneg fun _ _ => abs_nonneg _) unit max₂).trans
    (mul_le_mul_of_nonneg_left (sum_deviation A) (by positivity))

#print axioms sum_deviation
#print axioms near_cover_mixing
end Green33CoverCounting
