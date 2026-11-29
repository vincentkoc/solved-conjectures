import Erdos478ForecastListStep

/-! # A product bound for a list of fully adaptive forecasts -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

theorem uniform_constant (G : Type*) [Fintype G] [Nonempty G] (c : ℝ) :
    uniform G (fun _ => c)=c := by
  have eq : (fun _ : G => c)=c • (fun _ => (1:ℝ)) := by ext; simp
  rw [eq,map_smul,uniform_one,smul_eq_mul,mul_one]

theorem excess_eq (n : ℕ) : excess n=((n-1:ℕ):ℝ) := by cases n <;> simp [excess,live]

theorem excess_mono : Monotone excess := fun _ _ h => by
  rw [excess_eq,excess_eq]
  exact_mod_cast Nat.sub_le_sub_right h 1

omit [Normal ℚ K] [FiniteDimensional ℚ K] in
theorem population_anti (P : ι → Forecast) {s t : Finset ℕ} (h : s⊆t) (g : Aut K) :
    population K P t g≤population K P s g := by
  apply card_le_card
  intro i hi
  simp only [surviving,mem_filter,mem_univ,true_and] at hi ⊢
  exact Nat.eq_zero_of_le_zero ((card_le_card (filter_subset_filter _ h)).trans hi.le)

theorem list_product (P : ι → Forecast) (s : Finset ℕ) {H : ℕ} (hH : 0<H)
    (good : ∀ l∈s, l.Prime ∧ broad l ∧ 3<l ∧ H≤l)
    (split : ∀ l∈s, ∀ i, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits) :
    successMass K P s ≤ (∏ l∈s, (1-(l:ℝ)⁻¹))+
      (H:ℝ)⁻¹*(excess (Fintype.card ι)-excessMass K P s) := by
  have budget (t : Finset ℕ) : excessMass K P t≤excess (Fintype.card ι) := by
    rw [← uniform_constant (Aut K) (excess (Fintype.card ι))]
    exact uniform_mono (fun _ => excess_mono (card_le_univ _))
  induction s using Finset.induction_on_max_value (fun k : ℕ => k) with
  | empty =>
    have pop (g) : population K P ∅ g=Fintype.card ι := by simp [population,surviving,errors]
    simp only [successMass,excessMass,pop,uniform_constant,prod_empty,sub_self,mul_zero,add_zero]
    unfold live
    split_ifs <;> norm_num
  | insert l s hl top ih =>
    have incl : s⊆insert l s := subset_insert ..
    have small (k) (hk : k∈s) : 2≤k ∧ k<l :=
      ⟨(good k (incl hk)).1.two_le,(top k hk).lt_of_ne (fun e => hl (e ▸ hk))⟩
    obtain ⟨p,b,h,hHl⟩ := good l (mem_insert_self ..)
    have rate : (l:ℝ)⁻¹≤(H:ℝ)⁻¹ := inv_anti₀ (by exact_mod_cast hH) (by exact_mod_cast hHl)
    have lp : 0≤1-(l:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast p.one_le))
    have up : 1-(l:ℝ)⁻¹≤1 := sub_le_self _ (by positivity)
    have loss : excessMass K P (insert l s)≤excessMass K P s :=
      uniform_mono (fun g => excess_mono (population_anti K P incl g))
    have bank : 0≤(H:ℝ)⁻¹*(excess (Fintype.card ι)-excessMass K P s) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (budget s))
    have B := ih (fun k hk => good k (incl hk)) (fun k hk => split k (incl hk))
    have S := list_step K P s p b h small (split l (mem_insert_self ..))
    rw [prod_insert hl]
    calc
      _ ≤ _ := S
      _ ≤ (1-(l:ℝ)⁻¹)*((∏ k∈s, (1-(k:ℝ)⁻¹))+
           (H:ℝ)⁻¹*(excess (Fintype.card ι)-excessMass K P s))+
           (H:ℝ)⁻¹*(excessMass K P s-excessMass K P (insert l s)) :=
        add_le_add (mul_le_mul_of_nonneg_left B lp)
          (mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr loss))
      _ ≤ _ := by
        rw [mul_add]
        linarith only [mul_le_mul_of_nonneg_right up bank]

#print axioms excess_eq
#print axioms population_anti
#print axioms list_product
end
end Erdos478.CollisionPatterns
