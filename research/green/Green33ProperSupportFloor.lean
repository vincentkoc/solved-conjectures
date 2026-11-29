import Green33WeightedConvolutionSpectrum

/-! The minimum sum row controls total weight on distinct labels.
Cauchy--Schwarz gives a bound depending only on support size. -/
namespace Green33SupportProfile
open Finset Green33SlideConcentration
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem nontrivial_energy (w : G→ℝ) :
    (∑ χ∈(univ:Finset (AddChar G ℂ)).erase 0,‖transform (fun x=>(w x:ℂ)) χ‖^2) +
      (∑ x,w x)^2 = (Fintype.card G:ℝ)*∑ x,w x^2 := by
  have h:=parseval (fun x=>(w x:ℂ))
  rw [←sum_erase_add _ _ (mem_univ (0:AddChar G ℂ))] at h
  simpa only [transform,AddChar.zero_apply,mul_one,←Complex.ofReal_sum,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] using h

omit [DecidableEq G] in
theorem nontrivial_count :
    (((univ:Finset (AddChar G ℂ)).erase 0).card:ℝ)=(Fintype.card G:ℝ)-1 := by
  rw [card_erase_of_mem (mem_univ _),card_univ,AddChar.card_eq,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨(0:G)⟩)]
  norm_num

theorem distinct_mass (w : G→ℝ) (t : ℝ) (floor : ∀ z,t≤row w z) :
    ((Fintype.card G:ℝ)-1)*t + (∑ x,w x^2) ≤ (∑ x,w x)^2 := by
  let E := (∑ x,w x)^2-(Fintype.card G:ℝ)*t
  have each (χ : AddChar G ℂ) (h : χ∈(univ:Finset (AddChar G ℂ)).erase 0) :
      ‖transform (fun x=>(w x:ℂ)) χ‖^2 ≤ E := row_spectral_bound w t floor χ (mem_erase.mp h).1
  have all := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul,nontrivial_count] at all
  have energy := nontrivial_energy w
  have mp : (0:ℝ)<Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! bad
  have := mul_lt_mul_of_pos_left bad mp
  dsimp [E] at all
  nlinarith only [this,all,energy]

omit [AddCommGroup G] [DecidableEq G] in
theorem supported_square (S : Finset G) (w : G→ℝ) (onS : ∀ x∉S,w x=0) :
    (∑ x,w x)^2≤(S.card:ℝ)*∑ x,w x^2 := by
  have tot : ∑ x∈S,w x=∑ x,w x := sum_subset (subset_univ _) (fun x _ no => onS x no)
  have sqtot : ∑ x∈S,w x^2=∑ x,w x^2 := sum_subset (subset_univ _) (fun x _ no => by simp [onS x no])
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,tot,sqtot] using
    sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) w

theorem support_floor (S : Finset G) (w : G→ℝ) (t : ℝ) (onS : ∀ x∉S,w x=0)
    (floor : ∀ z,t≤row w z) :
    (S.card:ℝ)*((Fintype.card G:ℝ)-1)*t ≤ ((S.card:ℝ)-1)*(∑ x,w x)^2 := by
  have a:=supported_square S w onS
  have b:=mul_le_mul_of_nonneg_left (distinct_mass w t floor) (Nat.cast_nonneg (α:=ℝ) S.card)
  linarith only [a,b]

#print axioms nontrivial_energy
#print axioms nontrivial_count
#print axioms distinct_mass
#print axioms supported_square
#print axioms support_floor
end Green33SupportProfile
