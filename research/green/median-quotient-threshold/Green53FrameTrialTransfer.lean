import Green53QuotientRarePairs
import Green53QuotientStarAvoidance
import Green53MedianBlockingRate

/-! # Restriction from independent columns to independent ordered bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2

theorem sample_restriction {Ω Λ : Type*} [Fintype Ω] [Fintype Λ] [Nonempty Ω] [Nonempty Λ]
    (f : Ω→Λ) (inj : Function.Injective f) (P : Ω→Prop) (Q : Λ→Prop) (incl : ∀ x,P x → Q (f x))
    (c : ℝ) (size : (Fintype.card Λ:ℝ)≤c*Fintype.card Ω) : mass P≤c*mass Q := by
  classical
  let A := univ.filter P
  let B := univ.filter Q
  have card : A.card≤B.card := card_le_card_of_injOn f
    (fun x hx => mem_filter.mpr ⟨mem_univ _,incl x (mem_filter.mp hx).2⟩) inj.injOn
  have pos : (0:ℝ)<Fintype.card Ω := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Ω)
  have other : (0:ℝ)<Fintype.card Λ := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Λ)
  rw [mass_finset P A (by simp [A]),mass_finset Q B (by simp [B]),div_le_iff₀ pos]
  calc
    (A.card:ℝ) ≤ B.card := by exact_mod_cast card
    _ = ((B.card:ℝ)/Fintype.card Λ)*Fintype.card Λ := (div_mul_cancel₀ _ other.ne').symm
    _ ≤ ((B.card:ℝ)/Fintype.card Λ)*(c*Fintype.card Ω) := mul_le_mul_of_nonneg_left size (by positivity)
    _ = _ := by ring

def admits {K n d : ℕ} (a : Cube d) (b : Fin K→Frame n) : Prop :=
  ∃ Q : Cube n→ₗ[F] Cube d,Function.Surjective Q ∧ ∀ i,word_ok a (fun j => Q (column (b i) j))

def read_frame {K n l d : ℕ} (e : Cube n≃ₗ[F] Cube d×Cube l) (b : Fin K→Frame n) :
    Fin K→Fin n→Cube d×Cube l := fun i j => e (column (b i) j)

theorem read_injective {K n l d : ℕ} (e : Cube n≃ₗ[F] Cube d×Cube l) :
    Function.Injective (read_frame (K:=K) e) := by
  intro b v same
  funext i
  apply sample_injective
  exact funext fun j => e.injective (congrFun (congrFun same i) j)

theorem failure_mass {K n : ℕ} (A : (Fin K→Frame n)→Prop) :
    fail_share K n A=mass (fun x => ¬A x) := by
  unfold fail_share
  symm
  apply mass_finset
  simp

theorem frame_failure {K n l d : ℕ} (e : Cube n≃ₗ[F] Cube d×Cube l) (a : Cube d) :
    fail_share K n (admits a)≤4^K*no_trial K n l a := by
  have vol : Fintype.card (Cube d×Cube l)=2^n := by
    simpa [Fintype.card_pi,ZMod.card] using Fintype.card_congr e.symm.toEquiv
  have size : (Fintype.card (Fin K→Fin n→Cube d×Cube l):ℝ)≤4^K*Fintype.card (Fin K→Frame n) := by
    simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,vol,Nat.cast_pow,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) (frame_sample_floor n) K
  have inc (b : Fin K→Frame n) (bad : ¬admits a b) : ∀ f,¬bundle a f (read_frame e b) := by
    intro f ok
    exact bad ⟨(channel f).comp e.toLinearMap,(channel_onto f).comp e.surjective,ok⟩
  rw [failure_mass]
  exact sample_restriction (read_frame e) (read_injective e) (fun b => ¬admits a b)
    (fun X => ∀ f,¬bundle a f X) inc (4^K) size

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.sample_restriction
#print axioms Green53MedianQuotientThreshold.admits
#print axioms Green53MedianQuotientThreshold.read_frame
#print axioms Green53MedianQuotientThreshold.read_injective
#print axioms Green53MedianQuotientThreshold.frame_failure
#print axioms Green53MedianQuotientThreshold.failure_mass
