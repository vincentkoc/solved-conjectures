import Green53HeavyColumnImages
import Green53FrameSampleDensity

/-! # Counting invertible frames whose quotient columns occupy at most half the labels -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

noncomputable def mask_sites {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (A : Finset (Cube d)) :=
  univ.filter fun x => Q x∈A

theorem mask_size {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (onto : Function.Surjective Q)
    (A : Finset (Cube d)) : (mask_sites Q A).card≤A.card*2^(n-d) := by
  classical
  have sub : mask_sites Q A ⊆ A.biUnion (quotient_fibre Q) := by
    intro x hx
    exact mem_biUnion.mpr ⟨Q x,(mem_filter.mp hx).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ = _ := by simp [fibre_count Q onto]

noncomputable def thin_frames {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) :=
  univ.filter fun g : Frame n => 2*(column_labels Q g).card≤2^d

theorem thin_frequency {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (onto : Function.Surjective Q) :
    ((thin_frames Q).card:ℝ) ≤ 4*2^(2^d)*((1:ℝ)/2)^n*Fintype.card (Frame n) := by
  classical
  let U := univ.filter fun A : Finset (Cube d) => 2*A.card≤2^d
  let S (A : Finset (Cube d)) := univ.filter fun g : Frame n => ∀ j,Q (column g j)∈A
  have sub : thin_frames Q ⊆ U.biUnion S := by
    intro g hg
    refine mem_biUnion.mpr ⟨column_labels Q g,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,fun j => mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  have dim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at dim
  have len : d≤n := by simpa using (Nat.le.intro dim)
  have trial (A) (hA : A∈U) : (S A).card*2^n≤(2^n)^n := by
    have fold : (S A).card≤(Fintype.piFinset fun _ : Fin n => mask_sites Q A).card := by
      apply card_le_card_of_injOn (fun g : Frame n => column g)
      · intro g hg
        exact Fintype.mem_piFinset.mpr fun j => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2 j⟩
      · exact (sample_injective n).injOn
    have mx : (S A).card≤(mask_sites Q A).card^n := by simpa [Fintype.card_piFinset] using fold
    have small := Nat.mul_le_mul_right (2^(n-d)) (mem_filter.mp hA).2
    rw [←pow_add,Nat.add_sub_of_le len] at small
    have scale := Nat.mul_le_mul_left 2 (mask_size Q onto A)
    rw [Nat.mul_assoc] at small
    exact (Nat.mul_le_mul_right (2^n) mx).trans
      (show (mask_sites Q A).card^n*2^n≤(2^n)^n by
        rw [←mul_pow]; apply Nat.pow_le_pow_left; omega)
  have sum := Nat.mul_le_mul_right (2^n) ((card_le_card sub).trans card_biUnion_le)
  rw [Finset.sum_mul] at sum
  have total := sum.trans (sum_le_sum trial)
  have num : U.card≤2^(2^d) := by
    simpa [Fintype.card_finset,Fintype.card_pi,ZMod.card] using U.card_le_univ
  have count : (thin_frames Q).card*2^n≤2^(2^d)*(2^n)^n := by
    exact total.trans (by simpa using Nat.mul_le_mul_right ((2^n)^n) num)
  have cast : ((thin_frames Q).card:ℝ)*2^n≤(2:ℝ)^(2^d)*((2:ℝ)^n)^n := by exact_mod_cast count
  have final := cast.trans (mul_le_mul_of_nonneg_left (frame_sample_floor n) (by positivity))
  rw [div_pow,one_pow]
  field_simp
  nlinarith

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.mask_sites
#print axioms Green53ThreeZeroHammingWindow.mask_size
#print axioms Green53ThreeZeroHammingWindow.thin_frames
#print axioms Green53ThreeZeroHammingWindow.thin_frequency
