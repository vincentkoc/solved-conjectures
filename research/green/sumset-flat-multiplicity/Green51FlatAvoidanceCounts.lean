import Green51DistinctQuotientFlats
import Green51IidFlatWindow

/-! # The exact first moment of the number of distinct missed flats -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Finset Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

noncomputable def survivors {d : ℕ} (r : ℕ) (D : Finset (Cube d)) :=
  (flatFamily d r).filter (fun s => Disjoint D s)

noncomputable def tally {d : ℕ} (r : ℕ) (D : Finset (Cube d)) := (survivors r D).card

theorem clean_support {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}
    (a : Fin k → X) (s : Finset X) : a∈clean k s ↔ Disjoint (univ.image a) s := by
  simp only [clean,Fintype.mem_piFinset,mem_compl,Finset.disjoint_left,mem_image,mem_univ,true_and]
  constructor
  · rintro h _ ⟨i,rfl⟩
    exact h i
  · intro h i
    exact h ⟨i,rfl⟩

theorem first_distinct (d r k : ℕ) :
    ∑ a : Fin k → Cube d,tally r (univ.image a)=∑ S∈flatFamily d r,Sᶜ.card^k := by
  classical
  unfold tally survivors
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [←tuple_count,←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply congrArg Finset.card
  ext a
  simp only [mem_filter,mem_univ,true_and,clean_support]

theorem first_upper (n r k : ℕ) :
    ∑ a : Fin k → Cube (n+r),(tally r (univ.image a):ℝ) ≤
      pop n r k*((2:ℝ)^(r*(r+1))*graphMean n r k) := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (first_distinct (n+r) r k)
  push_cast at eq
  rw [eq]
  have same (S : Finset (Cube (n+r))) (h : S∈flatFamily (n+r) r) :
      (Sᶜ.card:ℝ)^k=(((2:ℝ)^(n+r))*(clear r))^k := by
    obtain ⟨f,onto,v,rfl⟩ := mem_family.mp h
    rw [fibre_trial_clear f onto]
    rfl
  calc
    _ = ∑ _S∈flatFamily (n+r) r,((2:ℝ)^(n+r)*clear r)^k := sum_congr rfl same
    _ = ((flatFamily (n+r) r).card:ℝ)*((2:ℝ)^(n+r)*clear r)^k := by simp
    _ ≤ ((2:ℝ)^(r*(n+r))*2^r)*((2:ℝ)^(n+r)*clear r)^k := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg (by positivity) (by
        unfold clear
        exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))))) _)
      exact_mod_cast family_size (n+r) r
    _ = _ := by
      unfold pop graphMean
      rw [mul_pow,show r*(n+r)=r*n+r*r by ring,show r*(r+1)=r*r+r by ring,pow_add,pow_add]
      ring

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.clean_support
#print axioms Green51FlatMultiplicityLaw.first_distinct
#print axioms Green51FlatMultiplicityLaw.first_upper
