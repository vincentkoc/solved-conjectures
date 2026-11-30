import Green51UniqueRecoveryProbability
import Mathlib.Data.Nat.Log

/-! # An observable sampling budget from the number of surviving hyperplanes -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Filter Finset Real Green53BasisHoles Green51HiddenFlatSampling Green51ConditionalPlaneRanks Green51FlatMultiplicityLaw Module
open scoped Classical Topology Pointwise

noncomputable def bits {n : ℕ} (A : Finset (Cube (n+2))) := Nat.log 2 (contained 1 A+1)
noncomputable def readout {n : ℕ} (c : ℕ) (A : Finset (Cube (n+2))) := physicalUnique (bits A+c) A

theorem normal_population {n : ℕ} (A : Finset (Cube (n+2))) {w : Cube (n+2)} (hw : w∉A+A) :
    contained 1 A+1=2^finrank (ZMod 2) (normalSpace (A+A)ᶜ w) := by
  have h := admissible_count (A+A)ᶜ (mem_compl.mpr hw)
  rw [avoiding_complement,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card] at h
  exact h

theorem observable_dimension {n : ℕ} (A : Finset (Cube (n+2))) {w : Cube (n+2)} (hw : w∉A+A) :
    bits A=finrank (ZMod 2) (normalSpace (A+A)ᶜ w) := by
  rw [bits,normal_population A hw,Nat.log_pow (by decide)]

theorem adaptive_score {n : ℕ} (c : ℕ) (A : Finset (Cube (n+2))) (live : 0< contained 1 A) {w : Cube (n+2)} (hw : w∉A+A) :
    readout c A=finiteProduct c (bits A-1) := by
  have pop := normal_population A hw
  have id := observable_dimension A hw
  have bp : 0< bits A := by
    by_contra! e
    rw [←id,show bits A=0 by omega,pow_zero] at pop
    omega
  let j := bits A-1
  have bj : bits A=j+1 := by dsimp [j];omega
  have pos : 0<(avoiding (A+A)ᶜ).card := by rw [avoiding_complement];exact live
  have ans := identification_product c (A+A)ᶜ (mem_compl.mpr hw) (id.symm.trans bj) pos
  unfold readout
  rw [physical_unique,bj]
  simpa only [Nat.add_sub_cancel] using ans

theorem adaptive_sequence (c : ℕ) (A : (n : ℕ) → Finset (Cube (n+2))) (grows : Tendsto (fun n => bits (A n)) atTop atTop)
    (live : ∀ᶠ n : ℕ in atTop,0< contained 1 (A n) ∧ A n+A n≠univ) :
    Tendsto (fun n => readout c (A n)) atTop (𝓝 (rankLimit c)) := by
  have tail : Tendsto (fun n => bits (A n)-1) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    exact (grows.eventually_ge_atTop (k+1)).mono (fun n h => by omega)
  apply ((product_limit c).comp tail).congr'
  filter_upwards [live] with n p
  obtain ⟨w,hw⟩ : ∃ w,w∉A n+A n := by
    by_contra! all
    exact p.2 (Finset.eq_univ_of_forall all)
  exact (adaptive_score c _ p.1 hw).symm

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.normal_population
#print axioms Green51AdaptiveFlatIdentification.observable_dimension
#print axioms Green51AdaptiveFlatIdentification.adaptive_score
#print axioms Green51AdaptiveFlatIdentification.adaptive_sequence
