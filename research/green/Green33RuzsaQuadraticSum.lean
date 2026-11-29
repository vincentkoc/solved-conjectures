import Mathlib

/-! The complete quadratic sum used for a row of mixed Ruzsa sums. -/
namespace Green33RuzsaRows
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The affine conic z²=y²−D is parametrized by its nonzero slope y−z. -/
theorem quadratic_sum (odd : ringChar F ≠ 2) {D : F} (nz : D≠0) :
    (∑ y : F, quadraticChar F (y^2-D))= -1 := by
  classical
  have two : (2:F)≠0 := Ring.two_ne_zero odd
  let R (y : F) := {z : F | z^2=y^2-D}.toFinset
  let C := univ.sigma R
  have mem (y z : F) : (⟨y,z⟩ : Σ _ : F,F)∈C ↔ z^2=y^2-D := by simp [C,R]
  have relation {y z : F} (h : z^2=y^2-D) : (y-z)*(y+z)=D := by linear_combination -h
  have count : C.card=(univ.erase (0:F)).card := by
    apply card_nbij' (fun yz => yz.1-yz.2) (fun t => ⟨(t+D/t)/2,(D/t-t)/2⟩)
    · rintro ⟨y,z⟩ h
      have e := relation ((mem y z).mp h)
      exact mem_erase.mpr ⟨left_ne_zero_of_mul (e ▸ nz),mem_univ _⟩
    · intro t ht
      have ht' : t≠0 := (mem_erase.mp ht).1
      apply (mem _ _).mpr
      field_simp [ht',two]
      ring
    · rintro ⟨y,z⟩ h
      have e := relation ((mem y z).mp h)
      have ne : y-z≠0 := left_ne_zero_of_mul (e ▸ nz)
      have dv : D/(y-z)=y+z := (div_eq_iff ne).mpr (by rw [←e];ring)
      simp only [dv]
      congr 1 <;> field_simp [two] <;> ring
    · intro t ht
      have ht' : t≠0 := (mem_erase.mp ht).1
      change (t+D/t)/2-(D/t-t)/2=t
      field_simp [two,ht']
      ring
  have total : (C.card:ℤ)=(∑ y : F,quadraticChar F (y^2-D))+Fintype.card F := by
    simp only [C,card_sigma,Nat.cast_sum,R,quadraticChar_card_sqrts odd,sum_add_distrib,
      sum_const,card_univ,nsmul_eq_mul,mul_one]
  have card := card_erase_add_one (mem_univ (0:F))
  rw [card_univ,←count] at card
  have e : (C.card:ℤ)+1=Fintype.card F := by exact_mod_cast card
  linarith

#print axioms quadratic_sum
end Green33RuzsaRows
