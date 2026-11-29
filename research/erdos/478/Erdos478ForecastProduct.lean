import Erdos478ForecastHistory

/-! # A uniform product bound on the generating function of forecast errors -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

/-- Cost of exposing one new eligible length. The forecast may inspect every
earlier exact count, even at lengths omitted from the error statistic. -/
theorem tilt_step (s : Finset ℕ) (P : Forecast) {l : ℕ} (hl : l.Prime) (hb : broad l) (h₃ : 3<l)
    (small : ∀ k∈s, 2≤k ∧ k<l)
    (split : ∀ i, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits)
    {z : ℝ} (hz : 0≤z) (hz' : z≤1) :
    uniform (Aut K) (fun g => z^errors (insert l s) P (counts K g)) ≤
      (1-(1-z)/(l:ℝ))*uniform (Aut K) (fun g => z^errors s P (counts K g)) := by
  let w (g : Aut K) := z^errors s P (counts K g)
  let bad (g : Aut K) := if mistake P (counts K g) l then w g else 0
  have bound := weighted_choice K (Icc 2 (l-1)) hl hb h₃
    (fun k hk => by obtain ⟨a,b⟩ := mem_Icc.mp hk; omega)
    (fun k hk => by
      rcases mem_insert.mp hk with rfl|h
      · exact split _ hl.two_le le_rfl
      · obtain ⟨a,b⟩ := mem_Icc.mp h
        exact split _ a (by omega))
    w (fun g => pow_nonneg hz _) (fun n g => congrArg (z^·) (errors_stable K s P small n g))
    (fun g => !(P l (history (counts K g) l))) (fun n g => congrArg Bool.not (forecast_stable K P l n g))
  have B : uniform (Aut K) w≤(l:ℝ)*uniform (Aut K) bad := by
    apply bound.trans_eq
    congr 1
    apply congrArg (uniform (Aut K))
    funext g
    by_cases h : mistake P (counts K g) l
    · exact (if_pos (show decide (0<fixedGap K l g)= !(P l (history (counts K g) l)) from h)).trans (if_pos h).symm
    · exact (if_neg (show ¬decide (0<fixedGap K l g)= !(P l (history (counts K g) l)) from h)).trans (if_neg h).symm
  have divided : uniform (Aut K) w/(l:ℝ)≤uniform (Aut K) bad := by
    apply (div_le_iff₀ (by exact_mod_cast hl.pos : (0:ℝ)<l)).mpr
    simpa only [mul_comm] using B
  have hl' : l∉s := fun h => (small l h).2.false
  have eq : (fun g => z^errors (insert l s) P (counts K g))=w-(1-z) • bad := by
    funext g
    simp only [errors_insert s l hl',Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bad,w]
    by_cases m : mistake P (counts K g) l <;> simp [m,pow_succ]
    ring
  rw [eq,map_sub,map_smul,smul_eq_mul]
  calc
    _ ≤ uniform (Aut K) w-(1-z)*(uniform (Aut K) w/l) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left divided (sub_nonneg.mpr hz')) _
    _ = _ := by ring

/-- Exponential moment bound uniform over all deterministic online forecasts. -/
theorem forecast_product (s : Finset ℕ) (P : Forecast) (good : ∀ l∈s, l.Prime ∧ broad l ∧ 3<l)
    (split : ∀ l∈s, ∀ i, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits)
    {z : ℝ} (hz : 0≤z) (hz' : z≤1) :
    uniform (Aut K) (fun g => z^errors s P (counts K g))≤∏ l∈s, (1-(1-z)/(l:ℝ)) := by
  induction s using Finset.induction_on_max_value (fun k : ℕ => k) with
  | empty => simp [errors,uniform_one]
  | insert l s hl top ih =>
    have small (k) (hk : k∈s) : 2≤k ∧ k<l := by
      exact ⟨(good k (mem_insert_of_mem hk)).1.two_le,(top k hk).lt_of_ne (fun h => hl (h ▸ hk))⟩
    obtain ⟨prime,broad',size⟩ := good l (mem_insert_self ..)
    have nonneg : 0≤1-(1-z)/(l:ℝ) := by
      apply sub_nonneg.mpr
      apply (div_le_one (by exact_mod_cast prime.pos : (0:ℝ)<l)).mpr
      have h : (2:ℝ)≤l := by exact_mod_cast prime.two_le
      linarith
    rw [Finset.prod_insert hl]
    exact (tilt_step K s P prime broad' size small (split l (mem_insert_self ..)) hz hz').trans
      (mul_le_mul_of_nonneg_left
        (ih (fun i hi => good i (mem_insert_of_mem hi)) (fun i hi => split i (mem_insert_of_mem hi))) nonneg)

#print axioms tilt_step
#print axioms forecast_product
end
end Erdos478.CollisionPatterns
