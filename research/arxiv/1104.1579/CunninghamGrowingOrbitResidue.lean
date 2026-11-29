import CunninghamGrowingOrbitForms

/-! A linear fraction of the available prime factors pays for both forward
orbits at every selected seed in a fixed interval. -/
namespace CunninghamChain.GrowingDepth
open Finset SeedClusters

def depth (k z : ℕ) := z/(2*(3*k+1))

theorem orbit_residue (W : ℕ) (wp : 0<W) (A : Finset ℕ) (D : ℕ)
    (bounds : ∀ u∈A, 0<u ∧ u≤D)
    (adm : ∀ p : ℕ, p.Prime → ∃ x, ∀ u∈A, ¬p∣x+u)
    (room : 2*(D+1+(A.card+1)*(D+2)) ≤ W.primeFactors.card) :
    ∃ v : ℕ, (∀ u∈A, (v+u).Coprime W) ∧ ∀ x : ℕ, W<x → x ≡ v [MOD W] →
      (∀ i≤D, i∉A → ¬(x+i).Prime) ∧ ∀ u∈A, ∀ b : Bool, ∀ j<depth A.card W.primeFactors.card,
        ¬(seedTerm b (x+u) (j+1)).Prime := by
  let k := A.card
  let z := W.primeFactors.card
  let H := depth k z
  have cost : (2*(3*k+1))*H≤z := Nat.mul_div_le z _
  have space : (orbitForms A D H).card+(A.card+1)*(H+D+2) ≤ z := by
    apply (Nat.add_le_add_right (forms_card A D H) _).trans
    change D+1+k*(H*2)+(k+1)*(H+D+2)≤z
    change 2*(D+1+(k+1)*(D+2))≤z at room
    nlinarith only [cost,room]
  obtain ⟨v,ok,avoid⟩ := supported_mask W wp A (orbitForms A D H) Prod.fst Prod.snd
    (H+D+2) space adm (fun _ h => forms_valid bounds h)
  refine ⟨v,ok,?_⟩
  intro x high same
  constructor
  · intro i lim miss
    have mem : (1,i)∈orbitForms A D H := mem_union_left _ (mem_image.mpr
      ⟨i,mem_sdiff.mpr ⟨mem_range.mpr (by omega),miss⟩,rfl⟩)
    simpa using avoid x high same _ mem
  · intro u hu b j hj
    have mem : (2^(j+1),seedTerm b u (j+1))∈orbitForms A D H := by
      apply mem_union_right
      refine mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨j,mem_range.mpr hj,?_⟩⟩
      cases b <;> simp
    rw [term_translate b (bounds u hu).1]
    exact avoid x high same _ mem

#print axioms orbit_residue
end CunninghamChain.GrowingDepth
