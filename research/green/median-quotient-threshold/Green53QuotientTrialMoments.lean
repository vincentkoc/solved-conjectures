import Green53ZeroSumTrialWords
import Green53QuotientPairOverlap

/-! # Independent charts and the overlap of two candidate quotients -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]
variable {K n l : ℕ}

def bundle (a : W) (f : Fin l→W) (X : Fin K→Fin n→W×Cube l) : Prop :=
  ∀ i,trial (channel f) a (X i)

theorem single_bundle (a : W) (f : Fin l→W) :
    mass (bundle (K:=K) (n:=n) a f)=mass (word_ok (n:=n) a)^K := by
  have full := mass_trials (J:=Fin K) (trial (n:=n) (channel f) a)
  have one := word_pull (channel f) (channel_onto f) (Fin n) (word_ok (n:=n) a)
  calc
    _ = mass (trial (n:=n) (channel f) a)^K := by
      rw [Fintype.card_fin] at full
      exact (mass_instances _ _ (fun _ => Iff.rfl)).trans full
    _ = _ := congrArg (fun x : ℝ => x^K) one

theorem paired_bundle (a : W) (f g : Fin l→W) :
    mass (fun X : Fin K→Fin n→W×Cube l => bundle a f X ∧ bundle a g X)=
      mass (fun x : Fin n→W×Cube l => trial (channel f) a x ∧ trial (channel g) a x)^K := by
  have full := mass_trials (J:=Fin K) (fun x : Fin n→W×Cube l => trial (channel f) a x ∧ trial (channel g) a x)
  rw [Fintype.card_fin] at full
  refine (mass_ext ?_).trans full
  intro X
  exact forall_and.symm

theorem independent_bundle (a : W) (f g : Fin l→W) (full : (offset f g).range=⊤) :
    mass (fun X : Fin K→Fin n→W×Cube l => bundle a f X ∧ bundle a g X)=(mass (word_ok (n:=n) a)^K)^2 := by
  rw [paired_bundle]
  have one := independent_words (n:=n) (channel f) (channel g) (pair_onto f g full) a
  exact (congrArg (fun x : ℝ => x^K) one).trans (by rw [←pow_mul,←pow_mul,Nat.mul_comm])

noncomputable def overlap_probability (M h : ℕ) : ℝ := 1-1/M-1/M+1/((M:ℝ)*h)

theorem dependent_bundle (a : W) (f g : Fin l→W) :
    mass (fun X : Fin K→Fin n→W×Cube l => bundle a f X ∧ bundle a g X)≤
      (overlap_probability (Fintype.card W) (Fintype.card (offset f g).range)^n)^K := by
  rw [paired_bundle]
  apply pow_le_pow_left₀ (mass_nonneg _) _
  calc
    _ ≤ mass (fun X : Fin n→W×Cube l => ∀ j,channel f (X j)≠a ∧ channel g (X j)≠a) :=
      mass_mono (fun _ hx j => ⟨hx.1.2 j,hx.2.2 j⟩)
    _ = mass (fun z => channel f z≠a ∧ channel g z≠a)^n := by
      simpa only [Fintype.card_fin] using mass_trials (J:=Fin n) (fun z => channel f z≠a ∧ channel g z≠a)
    _ = _ := congrArg (fun x : ℝ => x^n) (column_avoidance f g a)

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.bundle
#print axioms Green53MedianQuotientThreshold.single_bundle
#print axioms Green53MedianQuotientThreshold.paired_bundle
#print axioms Green53MedianQuotientThreshold.independent_bundle
#print axioms Green53MedianQuotientThreshold.overlap_probability
#print axioms Green53MedianQuotientThreshold.dependent_bundle
