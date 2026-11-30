import Green53IndependentArrayTests

/-! # Finite conditional probabilities and independent coordinate tests -/

open scoped Pointwise

open Finset Green53MedianQuotientThreshold
namespace Green53SyndromeRelationSampling
open scoped Classical
variable {I Ω Λ : Type*} [Fintype I] [Fintype Ω] [Fintype Λ]

theorem conditional_mass (P : Ω→Λ→Prop) :
    mass (fun x : Ω×Λ => P x.1 x.2)=(∑ x,mass (P x))/Fintype.card Ω := by
  classical
  have cnt : (univ.filter (fun x : Ω×Λ => P x.1 x.2)).card=∑ x,(univ.filter (P x)).card := by
    simp only [card_filter,Fintype.sum_prod_type]
  simp only [mass,cnt,Fintype.card_prod,Nat.cast_mul,Nat.cast_sum,←sum_div]
  rw [div_div,mul_comm]

theorem conditional_bound [Nonempty Ω] (P : Ω→Λ→Prop) {u : ℝ} (h : ∀ x,mass (P x)≤u) :
    mass (fun x : Ω×Λ => P x.1 x.2)≤u := by
  rw [conditional_mass,div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  simpa [mul_comm] using sum_le_sum (s:=univ) (fun x _ => h x)

theorem coordinate_trials [DecidableEq I] (P : I→Ω→Prop) :
    mass (fun x : I→Ω => ∀ i,P i (x i))=∏ i,mass (P i) := by
  classical
  let S (i : I) := univ.filter (P i)
  rw [mass_finset _ (Fintype.piFinset S) (by intro x; simp [S,Fintype.mem_piFinset])]
  simp [mass,S,Fintype.card_piFinset,Fintype.card_pi,prod_div_distrib]

theorem unrestricted_mass [Nonempty Ω] : mass (fun _ : Ω => True)=1 := by
  simp [mass, Fintype.card_ne_zero]

theorem restricted_trials [DecidableEq I] [Nonempty Ω] (J : Finset I) (P : Ω→Prop) :
    mass (fun X : I→Ω => ∀ j,j∉J → P (X j))=(mass P)^(Fintype.card I-J.card) := by
  classical
  rw [coordinate_trials (fun j x => j∉J → P x)]
  have one (j : I) : mass (fun x => j∉J → P x)=if j∈J then 1 else mass P := by
    by_cases h : j∈J
    · simpa [h] using (unrestricted_mass (Ω:=Ω))
    · simp [h]
  simp only [one,prod_ite,prod_const_one,one_mul,prod_const]
  congr 1
  have eqn : (univ.filter fun i => i∉J)=Jᶜ := by ext i; simp
  rw [eqn,card_compl]

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.conditional_mass
#print axioms Green53SyndromeRelationSampling.conditional_bound
#print axioms Green53SyndromeRelationSampling.coordinate_trials
#print axioms Green53SyndromeRelationSampling.unrestricted_mass
#print axioms Green53SyndromeRelationSampling.restricted_trials
