import Green53ConditionalBallBalance
import Green53HeavyBasisScale

/-! # Positive translate density from row width alone -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise

/-- For any fixed row width and any fixed positive multiple of square-root slack,
a fixed positive fraction of all translations works in every dimension where
the finite radius condition holds, uniformly over all column incidences. -/
theorem row_root_windows (K s B U : ℕ) (up : 0<U) :
    ∃ C F₀ : ℕ, 0<F₀ ∧ ∀ (n : ℕ) (b : Fin K → (Fin n → F) ≃ₗ[F] (Fin n → F)),
      (∀ e, (frameSupport b e).card≤B) →
      ∀ (c : Fin K → Fin n → F) (p : Fin s → Fin n → F) (Z : Finset (Fin n → F)) (R : ℕ),
      2*R+C+2*((n.sqrt+1)/U)<n →
      2^n ≤ F₀*((univ.filter (fun x : Fin n → F => ∀ u,x+p u∈outside b c R \ Z)).card+s*Z.card) := by
  let m := K*s
  let W := B*K
  let D := 2*m*W*U^2
  let M := D*B+2
  let A := M*D*U+1
  let q := m*(2*D)
  refine ⟨M*D*q+1,2*scaled_cost m D A^(D*B+1),?_,?_⟩
  · dsimp [scaled_cost]; positivity
  intro n b width c p Z R room
  let S := frameSupport b
  let h := (heavy S D).card
  have mass : (D+1)*h ≤ W*n := by
    simpa only [Fintype.card_prod,Fintype.card_fin,W,Nat.mul_assoc] using heavy_mass S B D width
  let T := (n.sqrt+1)/U+1
  have en : 2*Fintype.card (Fin K×Fin s)*(heavy S D).card ≤ T^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using heavy_cutoff m W n h U up mass
  have small := light_cutoff M D q (n.sqrt+1) U up
  have free : 2*R+T+(D*B+2)*scaled_bound (Fintype.card (Fin K×Fin s)) D (Fintype.card (Fin n)) A < Fintype.card (Fin n) := by
    simp only [Fintype.card_fin,Fintype.card_prod,scaled_bound]
    change 2*R+T+M*(D*(q+(n.sqrt+1)/A))<n
    change T+M*(D*(q+(n.sqrt+1)/A)) ≤ (M*D*q+1)+2*((n.sqrt+1)/U) at small
    omega
  have result := conditional_patterns b B D A T (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) width en c p Z R free
  have same : @Pi.instFintype (Fin n) (fun _ => F) (fun a b => Classical.propDecidable (a=b)) (Fin.fintype n) (fun _ => ZMod.fintype 2) = @Pi.instFintype (Fin n) (fun _ => F) (instDecidableEqFin n) (Fin.fintype n) (fun _ => ZMod.fintype 2) := Subsingleton.elim _ _
  rw [same] at result
  simp only [Fintype.card_prod,Fintype.card_fin] at result
  apply result.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply le_of_eq
  congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.row_root_windows
