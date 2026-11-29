import Green53AdmissibleSyndromeWords
import Green53IndependentArrayTests
import Green53UniformLinearTests

/-! # Uniform lower mass and independent projected trial words -/

open scoped Pointwise

open Finset
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {V W : Type*} [Fintype V] [Fintype W] [AddCommGroup V] [AddCommGroup W]
  [Module F V] [Module F W]

noncomputable def baseline (N : ℕ) : ℝ := (N-1)/N

theorem word_mass_lower (n : ℕ) (len : 2≤n) (a : W) (size : 3≤Fintype.card W) :
    (((Fintype.card W:ℝ)-2)/((Fintype.card W:ℝ)-1)^2)*baseline (Fintype.card W)^n
    ≤ mass (word_ok (n:=n) a) := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  let N := Fintype.card W
  have big : (3:ℝ)≤N := by exact_mod_cast size
  have one : (N:ℝ)-1≠0 := by linarith
  have pos : 0<(N:ℝ) := by linarith
  have bound := (Nat.cast_le (α:=ℝ)).mpr (closed_word_lower m a)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at bound
  rw [mass_finset _ (univ.filter (word_ok (n:=m+2) a)) (by simp)]
  simp only [Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
  apply (le_div_iff₀ (pow_pos pos _)).mpr
  calc
    _ = ((N:ℝ)-1)^m*((N:ℝ)-2) := by
      change ((N:ℝ)-2)/((N:ℝ)-1)^2*(((N:ℝ)-1)/N)^(m+2)*(N:ℝ)^(m+2)=_
      rw [div_pow]
      field_simp [one,pos.ne']
      ring
    _ ≤ _ := by simpa only [N,Nat.cast_one,Nat.cast_ofNat] using bound

def trial {n : ℕ} (Q : V→ₗ[F] W) (a : W) (X : Fin n→V) : Prop :=
  word_ok a (fun j => Q (X j))

theorem independent_words {n : ℕ} (Q L : V→ₗ[F] W) (joint : Function.Surjective (Q.prod L)) (a : W) :
    mass (fun X : Fin n→V => trial Q a X ∧ trial L a X)=mass (word_ok (n:=n) a)^2 := by
  let P (w : Fin n→W×W) := word_ok a (fun j => (w j).1) ∧ word_ok a (fun j => (w j).2)
  have pull := word_pull (Q.prod L) joint (Fin n) P
  have pair := word_pair (J:=Fin n) (word_ok (n:=n) a) (word_ok (n:=n) a)
  change mass (fun X : Fin n→V => P (fun j => (Q.prod L) (X j)))=_
  rw [sq]
  refine (Eq.trans ?_ pull).trans ?_
  · apply mass_instances
    intro x; rfl
  · convert pair using 1 <;> first | apply mass_instances; intro x; rfl | (congr 1 <;> apply mass_instances <;> intro x <;> rfl)

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.baseline
#print axioms Green53MedianQuotientThreshold.word_mass_lower
#print axioms Green53MedianQuotientThreshold.trial
#print axioms Green53MedianQuotientThreshold.independent_words
