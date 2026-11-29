import Erdos478ForecastListStep
import Erdos478ForecastAtomSplits

/-! # One-step comparison with the optimal list under independent binary answers -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

private theorem value_loss (a b : ℝ) (answer : Bool) :
    (if answer then a else b) = max a b -
      (if answer=decide (a≤b) then |a-b| else 0) := by
  by_cases h : a≤b
  · cases answer <;> simp [h,abs_of_nonpos (sub_nonpos.mpr h)]
  · have h' := le_of_not_ge h
    cases answer <;> simp [h,max_eq_left h',abs_of_nonneg (sub_nonneg.mpr h')]

/-- The continuation value can depend on the entire split of surviving indices. -/
theorem optimal_step (P : ι → Forecast) (s t : Finset ℕ) {l : ℕ} (hl : l.Prime)
    (hb : broad l) (h₃ : 3<l) (fresh : l∉t) (small : ∀ k∈s, 2≤k ∧ k<l)
    (split : ∀ i : ℕ, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits) :
    uniform (Aut K) (fun g => ForecastAtoms.best t (population K P (insert l s) g)) ≤
      uniform (Aut K) (fun g => ForecastAtoms.best (insert l t) (population K P s g)) := by
  let a (g : Aut K) := votes P s (counts K g) l true
  let b (g : Aut K) := votes P s (counts K g) l false
  let u (g : Aut K) := ForecastAtoms.best t (a g)
  let v (g : Aut K) := ForecastAtoms.best t (b g)
  let top (g : Aut K) := max (u g) (v g)
  let w (g : Aut K) := |u g-v g|
  let pick (g : Aut K) := decide (u g≤v g)
  let ans (g : Aut K) := decide (0<fixedGap K l g)
  let loss (g : Aut K) := if ans g=pick g then w g else 0
  have total (g) : population K P s g=a g+b g := (votes_partition P s (counts K g) l).symm
  have next (g) : population K P (insert l s) g=if ans g then a g else b g := by
    rw [population,surviving_step P s _ (fun h => (small l h).2.false)]
    change votes P s (counts K g) l (ans g)=_
    cases ans g <;> rfl
  have lb := weighted_choice K (Icc 2 (l-1)) hl hb h₃
    (fun k hk => by obtain ⟨i,j⟩ := mem_Icc.mp hk; omega)
    (fun k hk => by
      rcases mem_insert.mp hk with rfl|h
      · exact split _ hl.two_le le_rfl
      · obtain ⟨i,j⟩ := mem_Icc.mp h
        exact split _ i (by omega))
    w (fun g => abs_nonneg _)
    (fun n g => by simp only [w,u,v,a,b,votes_stable K P s small n g])
    pick (fun n g => by simp only [pick,u,v,a,b,votes_stable K P s small n g])
  change uniform (Aut K) w≤(l:ℝ)*uniform (Aut K) loss at lb
  have gain : ForecastAtoms.rate l*uniform (Aut K) w≤uniform (Aut K) loss := by
    rw [ForecastAtoms.rate,← div_eq_inv_mul]
    exact (div_le_iff₀ (by exact_mod_cast hl.pos : (0:ℝ)<l)).mpr (by simpa only [mul_comm] using lb)
  have eq : (fun g => ForecastAtoms.best t (population K P (insert l s) g))=top-loss := by
    funext g
    rw [next,apply_ite (ForecastAtoms.best t)]
    exact value_loss (u g) (v g) (ans g)
  have cap (g) : (top-ForecastAtoms.rate l • w) g ≤ ForecastAtoms.best (insert l t) (population K P s g) := by
    rw [total]
    change max (u g) (v g) - ForecastAtoms.rate l * |u g-v g| ≤ _
    by_cases h : u g≤v g
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),Nat.add_comm]
      have step := ForecastAtoms.split_bound fresh (b g) (a g)
      change (1-ForecastAtoms.rate l)*v g+ForecastAtoms.rate l*u g≤_ at step
      linarith only [step]
    · have h' := le_of_not_ge h
      rw [max_eq_left h',abs_of_nonneg (sub_nonneg.mpr h')]
      have step := ForecastAtoms.split_bound fresh (a g) (b g)
      change (1-ForecastAtoms.rate l)*u g+ForecastAtoms.rate l*v g≤_ at step
      linarith only [step]
  have bd := uniform_mono cap
  rw [eq,map_sub]
  rw [map_sub,map_smul,smul_eq_mul] at bd
  linarith only [bd,gain]

#print axioms optimal_step
end
end Erdos478.CollisionPatterns
