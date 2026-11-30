import Green53FiniteConditionalCounts
import Green53SyndromeWeightContraction

/-! # Conditioning the head labels on a sparse set of tail relations -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53SyndromeRelationSampling
open scoped Classical

def translated_heads {n s : ℕ} (J : Finset (Fin n)) (U : Fin n→Finset (Fin n))
    (X : Fin n→Cube s) (j : Fin n) := if j∈J then X j else X j+∑ i∈U j,X i

def shear_equiv {n s : ℕ} (J : Finset (Fin n)) (U : Fin n→Finset (Fin n))
    (within : ∀ j,U j⊆J) : Equiv.Perm (Fin n→Cube s) := by
  let g := translated_heads (s:=s) J U
  have inv : Function.Involutive g := by
    intro X
    funext j
    by_cases hj : j∈J
    · simp [g,translated_heads,hj]
    · have fixed : ∑ i∈U j,g X i=∑ i∈U j,X i := by
        apply sum_congr rfl
        intro i hi
        simp [g,translated_heads,within j hi]
      change translated_heads J U (g X) j=X j
      rw [translated_heads,if_neg hj,fixed]
      change translated_heads J U X j+_=X j
      rw [translated_heads,if_neg hj,add_assoc]
      have cancel (a : Cube s) : a+a=0 := by
        funext i; exact (show ∀ b : ZMod 2,b+b=0 from by decide) _
      rw [cancel,add_zero]
  exact ⟨g,g,inv,inv⟩

theorem constrained_heads {n s : ℕ} (J : Finset (Fin n)) (U : Fin n→Finset (Fin n))
    (within : ∀ j,U j⊆J) (m : ℕ) :
    mass (fun X : Fin n→Cube s => ∀ j,j∉J → hammingNorm (X j+∑ i∈U j,X i)≤ m)=
      (mass (fun x : Cube s => hammingNorm x≤ m))^(n-J.card) := by
  let P (X : Fin n→Cube s) := ∀ j,j∉J → hammingNorm (X j)≤ m
  let e := shear_equiv (s:=s) J U within
  have same (X : Fin n→Cube s) :
      (∀ j,j∉J → hammingNorm (X j+∑ i∈U j,X i)≤ m) ↔ P (e X) := by
    dsimp only [P]
    constructor <;> intro h j hj <;> simpa only [e,shear_equiv,Equiv.coe_fn_mk,translated_heads,if_neg hj] using h j hj
  rw [mass_ext same,mass_equiv e P]
  simpa only [Fintype.card_fin,P] using restricted_trials J (fun x : Cube s => hammingNorm x≤ m)

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.translated_heads
#print axioms Green53SyndromeRelationSampling.shear_equiv
#print axioms Green53SyndromeRelationSampling.constrained_heads
