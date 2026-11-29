import Green53FrameSampleDensity
import Green53AffineSetLabels

/-! # Counting bases that omit a quotient value among their columns -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

noncomputable def unseen {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (a : Cube d) :=
  univ.filter fun g : Frame n => ∀ j,Q (column g j)≠a

noncomputable def bad_frames {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) := univ.biUnion (unseen Q)

theorem value_trial {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (surj : Function.Surjective Q) (a : Cube d) :
    (unseen Q a).card ≤ ((2^d-1)*2^(n-d))^n := by
  classical
  let U := (quotient_fibre Q a)ᶜ
  have bound : (unseen Q a).card ≤ (Fintype.piFinset fun _ : Fin n => U).card := by
    apply card_le_card_of_injOn (fun g : Frame n => column g)
    · intro g hg
      apply Fintype.mem_piFinset.mpr
      intro j
      exact mem_compl.mpr fun h => (mem_filter.mp hg).2 j (mem_filter.mp h).2
    · exact (sample_injective n).injOn
  simpa [Fintype.card_piFinset,U,allowed_count Q surj] using bound

theorem frame_trial {n d : ℕ} (Q : Cube n →ₗ[F] Cube d) (surj : Function.Surjective Q) :
    (bad_frames Q).card*(2^d)^n ≤ 4*2^d*(2^d-1)^n*Fintype.card (Frame n) := by
  classical
  have dim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at dim
  have len : d≤n := by simpa using (Nat.le.intro dim)
  have comp := (card_biUnion_le).trans (sum_le_sum (s:=(univ:Finset (Cube d))) (fun a _ => value_trial Q surj a))
  have count : (bad_frames Q).card≤2^d*((2^d-1)*2^(n-d))^n := by
    simpa [bad_frames,Fintype.card_pi,ZMod.card] using comp
  have floor : ((2:ℕ)^n)^n ≤ 4*Fintype.card (Frame n) := by exact_mod_cast frame_sample_floor n
  have base : (2:ℕ)^(n-d)*2^d=2^n := by rw [←pow_add,Nat.sub_add_cancel len]
  calc
    _ ≤ 2^d*((2^d-1)*2^(n-d))^n*(2^d)^n := Nat.mul_le_mul_right _ count
    _ = 2^d*(2^d-1)^n*((2^n)^n) := by rw [mul_pow,←base,mul_pow]; ring
    _ ≤ _ := by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using
      Nat.mul_le_mul_left (2^d*(2^d-1)^n) floor

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.unseen
#print axioms Green53MedianAffineBlocking.bad_frames
#print axioms Green53MedianAffineBlocking.value_trial
#print axioms Green53MedianAffineBlocking.frame_trial
