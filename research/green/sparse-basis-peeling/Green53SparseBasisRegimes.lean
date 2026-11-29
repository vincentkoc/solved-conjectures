import Green53FixedSparseWindows
import Green53HeavyBasisWindows

/-! # Counting translates at constant and square-root radius losses -/

open scoped Pointwise

namespace Green53FiniteSigningTypes
open Finset Green53SparseFrameReadings Green53ThinBasisPeeling
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise

theorem state_cost (B K m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ,
      (((2*signDen m (2*(B*K)) n)^depth B K n : ℕ):ℝ) ≤ Real.exp (C*(1+Real.log (n+1))^2) := by
  obtain ⟨C,cp,prev⟩ := log_cost B K m
  refine ⟨2*C,by positivity,?_⟩
  intro n
  let F₀ := signDen m (2*(B*K)) n
  let L := depth B K n
  have fp : 2≤F₀ := by
    dsimp [F₀,signDen]
    simp only [Nat.mul_assoc]
    exact (show 2≤4 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have count : (2*F₀)^L ≤ (F₀^L)^2 := by
    rw [mul_pow,pow_two]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left fp L)
  have major : ((F₀^L:ℕ):ℝ) ≤ Real.exp (C*(1+Real.log (n+1))^2) := (prev n).2
  calc
    _ ≤ (((F₀^L:ℕ):ℝ))^2 := by exact_mod_cast count
    _ ≤ (Real.exp (C*(1+Real.log (n+1))^2))^2 := by gcongr
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Fixed coefficients work uniformly over all bases, patterns, erasures and
ambient dimensions. The row width bounds the number of input bits in one output. -/
theorem constant_window (K s B : ℕ) :
    ∃ A : ℕ, ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) (b : Fin K → (Fin n → F) ≃ₗ[F] (Fin n → F)),
      (∀ e, (frameSupport b e).card≤B) →
      ∀ (c : Fin K → Fin n → F) (p : Fin s → Fin n → F) (T : Finset (Fin n → F)) (R : ℕ),
      2*R+A<n → (2:ℝ)^n ≤ Real.exp (C*(1+Real.log (n+1))^2)*
        (((univ.filter (fun x : Fin n → F => ∀ u,x+p u∈outside b c R \ T)).card:ℝ)+s*T.card) := by
  obtain ⟨C,cp,cost⟩ := state_cost B K (K*s)
  refine ⟨stateRadius (K*s) (2*(B*K)),C,cp,?_⟩
  intro n b width c p T R room
  have h := fixed_patterns b B width c p T R (by simpa using room)
  have same : @Pi.instFintype (Fin n) (fun _ => F) (fun a b => Classical.propDecidable (a=b)) (Fin.fintype n) (fun _ => ZMod.fintype 2) = @Pi.instFintype (Fin n) (fun _ => F) (instDecidableEqFin n) (Fin.fintype n) (fun _ => ZMod.fintype 2) := Subsingleton.elim _ _
  rw [same] at h
  simp only [Fintype.card_prod,Fintype.card_fin] at h
  let good := univ.filter (fun x : Fin n → F => ∀ u,x+p u∈outside b c R \ T)
  have counts : 2^n ≤ (2*signDen (K*s) (2*(B*K)) n)^depth B K n*(good.card+s*T.card) := by
    apply h.trans
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    apply le_of_eq
    congr! 12 <;> first | rfl | exact Subsingleton.elim _ _
  have realCounts : (2:ℝ)^n ≤ (((2*signDen (K*s) (2*(B*K)) n)^depth B K n:ℕ):ℝ)*
      ((good.card:ℝ)+s*T.card) := by exact_mod_cast counts
  exact realCounts.trans (mul_le_mul_of_nonneg_right (cost n) (by positivity))

theorem square_root_window (K s B U : ℕ) (up : 0<U) :
    ∃ C F₀ : ℕ, 0<F₀ ∧ ∀ (n : ℕ) (b : Fin K → (Fin n → F) ≃ₗ[F] (Fin n → F)),
      (∀ e, (frameSupport b e).card≤B) →
      ∀ (c : Fin K → Fin n → F) (p : Fin s → Fin n → F) (T : Finset (Fin n → F)) (R : ℕ),
      2*R+C+2*((n.sqrt+1)/U)<n →
      2^n ≤ F₀*((univ.filter (fun x : Fin n → F => ∀ u,x+p u∈outside b c R \ T)).card+s*T.card) :=
  Green53HeavyBasisWindows.row_root_windows K s B U up
end Green53FiniteSigningTypes

#print axioms Green53FiniteSigningTypes.state_cost
#print axioms Green53FiniteSigningTypes.constant_window
#print axioms Green53FiniteSigningTypes.square_root_window
