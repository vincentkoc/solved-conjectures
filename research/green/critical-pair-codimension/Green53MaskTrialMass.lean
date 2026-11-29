import Green53FullRankMaskWords
import Green53UniformQuotientWords
import Green53CriticalOverlapMass
import Green53FrameTrialTransfer

/-! # First and second probabilities of closed quotient masks on genuine frames -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

def frame_test {n d K l : ℕ} (S : Fin K→Finset (Cube d)) (e : Cube n≃ₗ[F] Cube d×Cube l)
    (f : Fin l→Cube d) (b : Fin K→Frame n) : Prop :=
  ∀ i,closed_mask (S i) (read_quotient ((channel f).comp e.toLinearMap) (b i))

theorem frame_test_lower {n d K l : ℕ} (S : Fin K→Finset (Cube d)) (e : Cube n≃ₗ[F] Cube d×Cube l)
    (f : Fin l→Cube d) : (∏ i,mass (closed_mask (n:=n) (S i)))≤ mass (frame_test S e f) := by
  let Q := (channel f).comp e.toLinearMap
  let P (i : Fin K) (g : Frame n) := closed_mask (S i) (read_quotient Q g)
  have eqn : mass (frame_test S e f)=∏ i,mass (P i) := (mass_instances _ _ (fun _ => Iff.rfl)).trans (variable_trials P)
  rw [eqn]
  exact prod_le_prod (fun i _ => mass_nonneg _) (fun i _ =>
    full_rank_lower Q ((channel_onto f).comp e.surjective) (closed_mask (S i)) (fun _ h => h.2.2))

theorem frame_test_joint {n d K l : ℕ} (S : Fin K→Finset (Cube d)) (e : Cube n≃ₗ[F] Cube d×Cube l)
    (f g : Fin l→Cube d) :
    mass (fun b => frame_test S e f b ∧ frame_test S e g b) ≤
      4^K*(∏ i,overlap_energy (S i) (offset f g).range)^n := by
  let A (i : Fin K) (z : Cube d×Cube l) := channel f z∈S i ∧ channel g z∈S i
  let P (i : Fin K) (X : Fin n→Cube d×Cube l) := ∀ j,A i (X j)
  have vol : Fintype.card (Cube d×Cube l)=2^n := by
    simpa [Fintype.card_pi,ZMod.card] using Fintype.card_congr e.symm.toEquiv
  have count : (Fintype.card (Fin K→Fin n→Cube d×Cube l):ℝ)≤4^K*Fintype.card (Fin K→Frame n) := by
    simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,vol,Nat.cast_pow,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (frame_sample_floor n) K
  have inc (b : Fin K→Frame n) (ok : frame_test S e f b ∧ frame_test S e g b) :
      ∀ i,P i (read_frame e b i) := fun i j => ⟨(ok.1 i).1 j,(ok.2 i).1 j⟩
  have r := sample_restriction (read_frame e) (read_injective e) (fun b => frame_test S e f b ∧ frame_test S e g b) (fun X => ∀ i,P i (X i)) inc (4^K) count
  have each (i : Fin K) : mass (P i)=overlap_energy (S i) (offset f g).range^n := by
    calc
      _ = mass (A i)^n := by simpa only [Fintype.card_fin] using mass_trials (J:=Fin n) (A i)
      _ = _ := congrArg (fun x : ℝ => x^n) (mask_column f g (S i))
  have all : mass (fun X : Fin K→Fin n→Cube d×Cube l => ∀ i,P i (X i))=(∏ i,overlap_energy (S i) (offset f g).range)^n := by
    rw [variable_trials,←prod_pow]
    exact prod_congr rfl fun i _ => each i
  exact r.trans_eq (congrArg (fun a : ℝ => 4^K*a) all)

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.frame_test
#print axioms Green53CriticalPairCodimension.frame_test_lower
#print axioms Green53CriticalPairCodimension.frame_test_joint
