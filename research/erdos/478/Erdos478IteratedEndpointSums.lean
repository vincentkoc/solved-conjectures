import Erdos478MultipleRootLabels

/-! An integral polynomial whose modular roots include each weighted sum of
selected roots. Its degree is the product of the input degrees, even for zero
or repeated weights. -/
namespace Erdos478.AffineEndpointSets
open Polynomial EffectiveResolvent
noncomputable section
variable {I R : Type*} [CommRing R]

def wordDegree (d : I → ℕ) (L : List I) : ℕ := (L.map d).prod

def wordPoly (P : I → R[X]) (d : I → ℕ) (w : I → R) : List I → R[X]
  | [] => X
  | i::L => weightedSum (wordPoly P d w L) (P i) (w i) (wordDegree d L) (d i)

theorem map_word {S : Type*} [CommRing S] (φ : R →+* S) (P : I → R[X]) (d : I → ℕ)
    (w : I → R) (L : List I) :
    (wordPoly P d w L).map φ=wordPoly (fun i => (P i).map φ) d (fun i => φ (w i)) L := by
  induction L with
  | nil => simp [wordPoly]
  | cons i L ih => rw [wordPoly,wordPoly,map_weightedSum,ih]

theorem word_degree {K : Type*} [Field K] (P : I → K[X]) (d : I → ℕ)
    (w : I → K) (L : List I) (mon : ∀ i∈L,(P i).IsMonicOfDegree (d i)) :
    (wordPoly P d w L).IsMonicOfDegree (wordDegree d L) := by
  induction L with
  | nil => exact ⟨natDegree_X,monic_X⟩
  | cons i L ih =>
    exact sum_degree _ _ (ih fun j hj => mon j (List.mem_cons_of_mem _ hj))
      (mon i List.mem_cons_self) _

theorem word_root {K : Type*} [Field K] (P : I → K[X]) (d : I → ℕ)
    (w x : I → K) (L : List I) (mon : ∀ i∈L,(P i).IsMonicOfDegree (d i))
    (positive : ∀ i∈L,0<d i) (roots : ∀ i∈L,(P i).IsRoot (x i)) :
    (wordPoly P d w L).IsRoot (L.map (fun i => w i*x i)).sum := by
  induction L with
  | nil => simp [wordPoly]
  | cons i L ih =>
    have tail := fun j hj => mon j (List.mem_cons_of_mem i hj)
    have root := ih tail (fun j hj => positive j (List.mem_cons_of_mem i hj))
      (fun j hj => roots j (List.mem_cons_of_mem i hj))
    simpa only [wordPoly,List.map_cons,List.sum_cons,add_comm (w i*x i)] using
      sum_root _ _ (word_degree P d w L tail) (mon i List.mem_cons_self)
        (positive i List.mem_cons_self) (w i) root (roots i List.mem_cons_self)

#print axioms map_word
#print axioms word_degree
#print axioms word_root
end
end Erdos478.AffineEndpointSets
