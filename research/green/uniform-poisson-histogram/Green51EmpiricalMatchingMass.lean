import Green51PoissonSliceMarginals
import Green51UniformSliceConcentration

/-! # The empirical distribution of unordered representation counts -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51UniformSliceSpectrum Green51UniformSliceConcentration
namespace Green51SlicePoissonHistogram
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def atom_count {n : ℕ} (A : Finset (Cube n)) (j : ℕ) : ℕ :=
  (univ.filter (fun a : Cube n => (representatives A a).card/2=j)).card

noncomputable def empirical_mass {n : ℕ} (A : Finset (Cube n)) (j : ℕ) : ℝ :=
  (atom_count A j:ℝ)/(2:ℝ)^n

theorem atom_score {n : ℕ} (A : Finset (Cube n)) (j : ℕ) :
    (atom_count A j:ℝ)=weighted_spectrum (fun r => if r/2=j then 1 else 0) A+
      if A.card/2=j then 1 else 0 := by
  classical
  let w (a : Cube n) : ℝ := if (representatives A a).card/2=j then 1 else 0
  have score : (atom_count A j:ℝ)=∑ a : Cube n,w a := by simp [atom_count,w,←sum_filter]
  rw [score,←sum_erase_add _ _ (mem_univ (0:Cube n))]
  simp [w,representatives,weighted_spectrum]

theorem atom_layers {n : ℕ} (A : Finset (Cube n)) (j : ℕ) :
    (atom_count A j:ℝ)=((Green51PopularGraphDimensions.popular A (2*j)).card:ℝ)-
      ((Green51PopularGraphDimensions.popular A (2*j+2)).card:ℝ) := by
  classical
  let lo := Green51PopularGraphDimensions.popular A (2*j)
  let hi := Green51PopularGraphDimensions.popular A (2*j+2)
  have sub : hi⊆lo := fun a ha => mem_filter.mpr ⟨mem_univ _,(by
    have e := (mem_filter.mp ha).2
    change 2*j+2≤(representatives A a).card at e
    change 2*j≤(representatives A a).card
    omega)⟩
  have sets : univ.filter (fun a : Cube n => (representatives A a).card/2=j)=lo\hi := by
    ext a
    simp only [lo,hi,Green51PopularGraphDimensions.popular,mem_filter,mem_univ,true_and,mem_sdiff]
    omega
  rw [atom_count,sets,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]

noncomputable def empirical_mean (n s j : ℕ) : ℝ :=
  (∑ A∈Ω n s, empirical_mass A j)/((Ω n s).card:ℝ)

theorem mean_comparison {n s : ℕ} (large : 3≤Fintype.card (Cube n)) (possible : s≤2^n)
    {a : Cube n} (nz : a≠0) (j : ℕ) :
    empirical_mean n s j=((2^n-1:ℕ):ℝ)/(2:ℝ)^n*point_probability n s a j+
      (if s/2=j then 1 else 0)/(2:ℝ)^n := by
  classical
  let w (r : ℕ) : ℝ := if r/2=j then 1 else 0
  let B := Ω n s
  obtain ⟨b,hb,ne⟩ := other_direction large nz
  have one := test_sum nz hb ne s (fun r _ => w r)
  have first := first_moment large s w
  rw [←one] at first
  have card : (B.card:ℝ)≠0 := by
    dsimp [B];rw [slice_card];exact_mod_cast Nat.choose_ne_zero (by simpa [Cube] using possible)
  have N : (2:ℝ)^n≠0 := by positivity
  have count (A : Finset (Cube n)) (mem : A∈B) :
      (atom_count A j:ℝ)=weighted_spectrum w A+(if s/2=j then 1 else 0) := by
    rw [atom_score,(mem_powersetCard.mp mem).2]
  change (∑ A∈B,(atom_count A j:ℝ)/(2:ℝ)^n)/B.card=_
  rw [←sum_div,sum_congr rfl count,sum_add_distrib,sum_const,nsmul_eq_mul]
  dsimp only [B] at *
  have nb : (Ω n s).card=Nat.choose ((2:ℕ)^n) s := by simp [slice_card,Cube]
  rw [first,point_probability,←nb]
  have c : (∑ A∈Ω n s,w (representatives A a).card)=
      (((Ω n s).filter (fun A => (representatives A a).card/2=j)).card:ℝ) := by simp [w,←sum_filter]
  rw [c]
  simp only [show Fintype.card (Cube n)=2^n by simp [Cube]]
  field_simp [card,N]
  <;> ring

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.atom_count
#print axioms Green51SlicePoissonHistogram.empirical_mass
#print axioms Green51SlicePoissonHistogram.atom_score
#print axioms Green51SlicePoissonHistogram.atom_layers
#print axioms Green51SlicePoissonHistogram.empirical_mean
#print axioms Green51SlicePoissonHistogram.mean_comparison
