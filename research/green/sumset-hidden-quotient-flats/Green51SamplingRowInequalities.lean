import Green51HiddenFlatDensities

/-! # Counting positive rows and summing conditional quadratic errors -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Green51HiddenFlatSampling
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem integer_density_support (c : X → ℕ) {m : ℝ} (mp : 0< m)
    (sumc : (∑ x : X,(c x:ℝ))=(Fintype.card X:ℝ)*m) :
    1-m≤ variation (fun x => (c x:ℝ)/m) := by
  have mean : (∑ x : X,(c x:ℝ)/m)=Fintype.card X := by rw [←sum_div,sumc];field_simp
  apply le_trans _ (support_lower _ mean)
  have each : (∑ x : X,(1-(c x:ℝ)))≤∑ x : X,if c x=0 then (1:ℝ) else 0 := by
    apply sum_le_sum
    intro x _
    by_cases he : c x=0
    · simp [he]
    · rw [if_neg he]
      have one : (1:ℝ)≤(c x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero he
      linarith
  rw [sum_sub_distrib,sumc,←sum_filter] at each
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at each
  have ne : (Fintype.card X:ℝ)>0 := by exact_mod_cast Fintype.card_pos (α:=X)
  unfold unsupported
  simp only [div_eq_zero_iff,mp.ne',or_false,Nat.cast_eq_zero]
  apply (le_div_iff₀ ne).mpr
  linarith only [each]

theorem event_cost (P : X → Prop) [DecidablePred P] (g : X → ℝ) (gp : ∀ x,0≤ g x)
    (s : ℝ) (on : ∀ x,P x → s≤ g x) :
    ((univ.filter P).card:ℝ)*s≤∑ x : X,g x := by
  calc
    _ = ∑ _x∈univ.filter P,s := by simp [nsmul_eq_mul]
    _ ≤ ∑ x∈univ.filter P,g x := sum_le_sum (fun x hx => on x (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_univ_sum_of_nonneg gp

theorem section_energy (g : X → Y → ℝ) :
    (∑ x : X,squareError (g x))=
      (∑ a : X × Y,(g a.1 a.2-1)^2)/(Fintype.card Y:ℝ) := by
  unfold squareError
  rw [←sum_div,Fintype.sum_prod_type]

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.integer_density_support
#print axioms Green51HiddenQuotientExperiments.event_cost
#print axioms Green51HiddenQuotientExperiments.section_energy
