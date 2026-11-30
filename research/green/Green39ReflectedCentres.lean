import Green39CyclicAffineCatalogue
import Green39AveragedShifts

/-! # Reflected samples realize translates of the cyclic difference set -/

open Finset Green39AveragedShifts Green39CyclicAffineCatalogue Green39SampledCentreMaps
open Green39CatalogueTails
open scoped Classical Pointwise

namespace Green39ReflectedCentres

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

def shapes {p c : ℕ} (v : Fin c → ZMod p) : Shape p c := fun i => (-1,v i)

theorem cover_iff {p c : ℕ} (A : Finset (ZMod p)) (v : Fin c → ZMod p) (x : ZMod p) :
    x ∈ A+images (transforms (shapes v)) A ↔ ∃ i, x-v i∈A-A := by
  constructor
  · intro h
    obtain ⟨a,ha,u,hu,rfl⟩ := mem_add.mp h
    obtain ⟨i,_,hu⟩ := mem_biUnion.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hu
    refine ⟨i,mem_sub.mpr ⟨a,ha,b,hb,?_⟩⟩
    simp [shapes,sub_eq_add_neg,add_assoc]
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha,b,hb,eq⟩ := mem_sub.mp hi
    refine mem_add.mpr ⟨a,ha,transforms (shapes v) i b,
      mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩
    simp [shapes] at *
    linear_combination eq

theorem difference_only {p : ℕ} (A : Finset (ZMod p)) :
    A+images (transforms (shapes (fun _ : Fin 1 => (0 : ZMod p)))) A = A-A := by
  ext x
  simp [cover_iff]

theorem centred_power {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (c : ℕ) :
    ∃ v : Fin c → ZMod p, holes (transforms (shapes v)) A ≤
      p*((((A-A)ᶜ.card:ℕ):ℝ)/p)^c := by
  obtain ⟨v,hv⟩ := shifted_power (G:=ZMod p) (A-A)ᶜ c
  refine ⟨v,?_⟩
  unfold holes
  have eq : (A+images (transforms (shapes v)) A)ᶜ = Green39AveragedShifts.residual (A-A)ᶜ v := by
    ext x
    simp [Green39AveragedShifts.residual,cover_iff]
  rw [eq]
  simpa only [ZMod.card] using hv

#print axioms cover_iff
#print axioms difference_only
#print axioms centred_power

end Green39ReflectedCentres
