import Green51RepeatedAbscissaBounds

/-! # Exponential bound for dependence of all surviving first coordinates -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51BalancedOmissions Green51PowerOrbitOptima Green51RandomCubicWindow
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

theorem event_split {X : Type*} [Fintype X] (P A B : X → Prop) (cover : ∀ x,P x → A x ∨ B x) :
    event_mean P ≤ event_mean A+event_mean B := by
  classical
  let a := fun x => if A x then (1:ℝ) else 0
  let b := fun x => if B x then (1:ℝ) else 0
  have eq : finite_mean (fun x => a x+b x)=event_mean A+event_mean B := by
    simp only [finite_mean,event_mean,a,b,sum_add_distrib,add_div]
  rw [←eq]
  apply finite_mean_mono
  intro x
  dsimp only [a,b]
  by_cases h : P x
  · rcases cover x h with ha|hb
    · simp [h,ha]; split <;> norm_num
    · simp [h,hb]; split <;> norm_num
  · simp only [if_neg h];split_ifs <;> norm_num

theorem shifted_exp_sum (N : ℕ) {x : ℝ} (pos : 0≤x) :
    (∑ k∈range N,x^(k+2)/(k+3).factorial)≤Real.exp x := by
  let f := fun i : ℕ => x^i/(i.factorial:ℝ)
  calc
    _ ≤ ∑ k∈range N,f (2+k) := by
      apply sum_le_sum
      intro k _
      dsimp only [f]
      rw [Nat.add_comm 2 k]
      apply div_le_div_of_nonneg_left (pow_nonneg pos _) (by positivity)
      exact_mod_cast Nat.factorial_le (show k+2≤k+3 by omega)
    _ ≤ ∑ k∈range (2+N),f k := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg (fun k _ => div_nonneg (pow_nonneg pos _) (by positivity)))
    _ ≤ _ := Real.sum_le_exp_of_nonneg pos _

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem full_projection_bound {j : ℕ} (pos : 0<j) (w : F) (n : ℕ) :
    let H := orbit K j
    let q := (Fintype.card K:ℝ)
    let μ := (H.card:ℝ)*(q*rate n)
    event_mean (fun u : Fin n → K×K => weakProjection H univ (omitted (cells K j) w u)) ≤
      q*rate n+orbitError K j*Real.exp μ := by
  let H := orbit K j
  let D := cells K j
  let μ := (H.card:ℝ)*((Fintype.card K:ℝ)*rate n)
  have nz : (0:K)∉H := by
    intro hit
    obtain ⟨a,_,ha⟩ := mem_image.mp hit
    exact pow_ne_zero j a.ne_zero ha
  have bd := event_split (fun u : Fin n → K×K => weakProjection H univ (omitted D w u))
    (fun u => verticalCollision (omitted D w u)) (fun u => ∃ k∈range H.card,circuitAt H (k+3) (omitted D w u))
    (fun u => weak_witness H nz (omitted D w u))
  apply bd.trans
  apply add_le_add (vertical_probability D w n)
  refine (marked_union (range H.card) (fun k (u : Fin n → K×K) => circuitAt H (k+3) (omitted D w u))).trans ?_
  calc
    _ ≤ ∑ k∈range H.card,orbitError K j*(μ^(k+2)/(k+3).factorial) := by
      apply sum_le_sum
      intro k _
      rw [←mul_div_assoc]
      exact circuit_at_bound pos w n k
    _ ≤ _ := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left (shifted_exp_sum _ (by unfold μ rate;positivity))
      unfold orbitError
      positivity

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.event_split
#print axioms Green51AdaptiveShearRepair.shifted_exp_sum
#print axioms Green51AdaptiveShearRepair.full_projection_bound
