import Green53IteratedColumnCovers
import Green53FrameTrialTransfer
import Green53CriticalOverlapMass

/-! # Finite occupancy estimates for arbitrary quotient alphabets -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
  Green53ThreeZeroHammingWindow Green53CriticalPairCodimension
namespace Green53GrowingRadiusCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem mass_cover {I Ω : Type*} [Fintype Ω] [Nonempty Ω] (U : Finset I)
    (P : Ω→Prop) (Q : I→Ω→Prop) (sub : ∀ x,P x → ∃ i∈U,Q i x) :
    mass P ≤ ∑ i∈U,mass (Q i) := by
  classical
  let S (i : I) := univ.filter (Q i)
  have rel : univ.filter P ⊆ U.biUnion S := by
    intro x hx
    obtain ⟨i,hi,yes⟩ := sub x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,yes⟩⟩
  have many := (card_le_card rel).trans card_biUnion_le
  unfold mass
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast many

theorem frame_occupancy {n d : ℕ} (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q)
    (A : Finset (Cube d)) :
    mass (fun g : Frame n => ∀ j,Q (column g j)∈A)≤4*((A.card:ℝ)/2^d)^n := by
  let P (x : Cube n) := Q x∈A
  have size : (Fintype.card (Fin n→Cube n):ℝ)≤4*Fintype.card (Frame n) := by
    simpa [Fintype.card_pi,ZMod.card] using frame_sample_floor n
  have incl := sample_restriction (fun g : Frame n => column g) (sample_injective n)
    (fun g => ∀ j,Q (column g j)∈A) (fun x => ∀ j,P (x j)) (fun _ h => h) 4 size
  have single : mass P=(A.card:ℝ)/2^d := by
    rw [show mass P=mass (fun w : Cube d => w∈A) from linear_pull Q onto _,
      mass_finset _ A (fun _ => Iff.rfl)]
    simp [Fintype.card_pi,ZMod.card]
  rw [mass_trials,single,Fintype.card_fin] at incl
  exact incl

theorem alphabet_rare {n d s : ℕ} (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q) :
    mass (fun g : Frame n => 2^s*(column_alphabet Q g).card≤(s+1)*2^d) ≤
      (4*2^(2^d))*(((s:ℝ)+1)/2^s)^n := by
  classical
  let U := univ.filter fun A : Finset (Cube d) => 2^s*A.card≤(s+1)*2^d
  let P (A : Finset (Cube d)) (g : Frame n) := ∀ j,Q (column g j)∈A
  have sub := mass_cover U (fun g : Frame n => 2^s*(column_alphabet Q g).card≤(s+1)*2^d) P (by
    intro g hg
    exact ⟨column_alphabet Q g,mem_filter.mpr ⟨mem_univ _,hg⟩,
      fun j => mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩)
  have one (A) (hA : A∈U) : mass (P A)≤4*(((s:ℝ)+1)/2^s)^n := by
    have frac : (A.card:ℝ)/2^d ≤ ((s:ℝ)+1)/2^s := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have h := (mem_filter.mp hA).2
      exact_mod_cast (by simpa only [Nat.mul_comm (2^s)] using h : A.card*2^s≤(s+1)*2^d)
    exact (frame_occupancy Q onto A).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) frac n) (by positivity))
  have count : (U.card:ℝ)≤(2:ℝ)^(2^d) := by
    exact_mod_cast (by simpa [Fintype.card_finset,Fintype.card_pi,ZMod.card] using U.card_le_univ : U.card≤2^(2^d))
  apply (sub.trans (sum_le_sum one)).trans
  simp only [sum_const,nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right count (show 0≤4*(((s:ℝ)+1)/2^s)^n by positivity)]

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.mass_cover
#print axioms Green53GrowingRadiusCodimension.frame_occupancy
#print axioms Green53GrowingRadiusCodimension.alphabet_rare
