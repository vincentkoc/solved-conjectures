import Green51SingleInfluenceTail
import Green51AverageInfluence

/-! # One probability bound for all label edits with the observed missing density -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

noncomputable def nonuniform (n s D : ℕ) (τ : ℝ) :=
  (univ : Finset (Cube n)).biUnion (unusual n s D τ)

noncomputable def sample_outliers (n s : ℕ) (α : ℝ) :=
  (slice n s).filter fun A => ∃ x : Cube n,
    α < |(influence A x:ℝ)-(s:ℝ)*((A+A)ᶜ.card:ℝ)/(2:ℝ)^n|

theorem local_concentration {n s r K : ℕ} (room : s≤2^n) (small : 2*r≤ s)
    (mass : s^2≤2*K*2^n) {t τ : ℝ} (tp : 0≤t) (sm : t*(2*r+1)≤1) :
    ((nonuniform n s (2*r) τ).card:ℝ)/((2^n).choose s:ℝ) ≤
      (2:ℝ)^n*((2:ℝ)^n*((2*K:ℝ)^(2*K)/(2:ℝ)^r)+2*exp (s*(t*(2*r+1))^2-t*τ)) := by
  let D := 2*r
  let b := (unusual n s D τ 0).card
  have c : (nonuniform n s D τ).card≤2^n*b := calc
    _ ≤ ∑ x : Cube n,(unusual n s D τ x).card := card_biUnion_le ..
    _ = _ := by simp only [unusual_card n s D τ,sum_const,card_univ,nsmul_eq_mul];simp [b,Cube,Fintype.card_pi]
  have di : (D:ℝ)=2*(r:ℝ) := by simp [D]
  have one := single_zero_tail (D:=D) room tp (by rwa [di]) (τ:=τ)
  have bad := cap_probability room small mass
  change ((irregular_slice n s D).card:ℝ)/_ ≤ _ at bad
  rw [di] at one
  have bound := one.trans (add_le_add bad (le_refl _))
  calc _ ≤ ((2:ℝ)^n*b)/((2^n).choose s:ℝ) := by
             apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast c
       _ = (2:ℝ)^n*((b:ℝ)/((2^n).choose s:ℝ)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)

theorem observed_concentration {n s r K : ℕ} (room : s≤2^n) (small : 2*r≤ s)
    (mass : s^2≤2*K*2^n) {t τ : ℝ} (tp : 0≤t) (sm : t*(2*r+1)≤1) :
    ((sample_outliers n s (2*τ+(s:ℝ)^2/(2:ℝ)^n)).card:ℝ)/((2^n).choose s:ℝ) ≤
      (2:ℝ)^n*((2:ℝ)^n*((2*K:ℝ)^(2*K)/(2:ℝ)^r)+2*exp (s*(t*(2*r+1))^2-t*τ)) := by
  have inc : sample_outliers n s (2*τ+(s:ℝ)^2/(2:ℝ)^n) ⊆ nonuniform n s (2*r) τ := by
    intro A hA
    obtain ⟨mem,x,bad⟩ := mem_filter.mp hA
    have size := (mem_powersetCard.mp mem).2
    by_contra good
    have allc (y : Cube n) : |(influence A y:ℝ)-root_center n s (2*r)|≤τ := by
      apply le_of_lt
      by_contra! outside
      exact good (mem_biUnion.mpr ⟨y,mem_univ _,mem_filter.mpr ⟨mem,outside⟩⟩)
    exact bad.not_ge (by simpa only [size] using common_center A allc x)
  exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inc) (by positivity)).trans
    (local_concentration room small mass tp sm)

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.nonuniform
#print axioms Green51RootedSumsetInfluence.sample_outliers
#print axioms Green51RootedSumsetInfluence.local_concentration
#print axioms Green51RootedSumsetInfluence.observed_concentration
