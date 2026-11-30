import Green51HiddenPlaneSeparation

/-! # The two finite tuple laws for an unobserved hyperplane -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles Green51FlatMultiplicityLaw
open scoped Classical
variable {I V : Type*} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V] [DecidableEq V]

noncomputable def mixture (s : I → Finset V) {h : ℕ} (a : Fin h → V) :=
  (∑ i : I,if ∀ j,a j∈s i then (1:ℝ)/(s i).card^h else 0)/(Fintype.card I:ℝ)

theorem hidden_mass (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=m) (size : Fintype.card V=2*m)
    (a : Fin h → V) : mixture s a=likelihood s a/(Fintype.card (Fin h → V):ℝ) := by
  have mp : 0< m := by have := Fintype.card_pos (α:=V);omega
  have mp' : (0:ℝ)< m := by exact_mod_cast mp
  have ip : (0:ℝ)< Fintype.card I := by exact_mod_cast Fintype.card_pos (α:=I)
  have sum : (∑ i : I,if ∀ j,a j∈s i then (1:ℝ)/(s i).card^h else 0)=
      ((votes s a).card:ℝ)/(m:ℝ)^h := by
    simp_rw [half,←votes_iff]
    rw [←sum_filter]
    simp [nsmul_eq_mul,div_eq_mul_inv]
  unfold mixture likelihood
  rw [sum,Fintype.card_fun,Fintype.card_fin,size]
  push_cast
  rw [mul_pow]
  field_simp [ip.ne',mp'.ne'] <;> ring

theorem normalized_mass (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=m) (size : Fintype.card V=2*m) :
    ∑ a : Fin h → V,mixture s a=1 := by
  simp_rw [hidden_mass h m s half size]
  rw [←sum_div,unit_mean h m s half size,div_self]
  exact_mod_cast Fintype.card_ne_zero

theorem variation_formula (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=m) (size : Fintype.card V=2*m) :
    variation (fun a : Fin h → V => likelihood s a)=
      (∑ a : Fin h → V,|mixture s a-1/(Fintype.card (Fin h → V):ℝ)|)/2 := by
  have pop : (0:ℝ)< Fintype.card (Fin h → V) := by exact_mod_cast Fintype.card_pos (α:=Fin h → V)
  simp_rw [hidden_mass h m s half size,←sub_div,abs_div,abs_of_pos pop]
  rw [←sum_div,variation]
  ring

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.hidden_mass
#print axioms Green51HiddenFlatSampling.normalized_mass
#print axioms Green51HiddenFlatSampling.variation_formula
