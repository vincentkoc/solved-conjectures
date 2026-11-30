import Erdos722OverlapHistogramTransport
import Erdos722SparsePoissonBound

/-! The finite Poisson estimate is independent of the representation of the point set. -/
namespace Erdos722.SparseTarget
open Finset Equiv GlobalOverlap PoissonOverlap
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def blockAtom (D T : Finset (Finset X)) (j : ℕ) : ℝ :=
  histogram (common D T) j / (Fintype.card X).factorial

def blockMean (k : ℕ) (D T : Finset (Finset X)) : ℝ :=
  (D.card:ℝ)*T.card/(Fintype.card X).choose k

theorem sparse_label_comparison {r k C : ℕ} {D T : Finset (Finset X)}
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (target : ∀ B∈T,B.card=k) (rank : 1≤r) (rk : r<k) (large : 4*k≤Fintype.card X)
    (size : T.card≤C*(Fintype.card X)^(k-r)) (degrees : ∀ x,pointLoad T x≤C*(Fintype.card X)^(k-r-1))
    (small : blockMean k D T≤1) {rate q : ℝ} (nn : 0≤rate) (le : rate≤q) (limit : q<1) :
    (∑' j, |blockAtom D T j-poissonAtom rate j|) ≤
      2*((2*((sparseConstant r k C:ℝ)/Fintype.card X)+|blockMean k D T-rate|)/(1-q)) := by
  let e := Fintype.equivFin X
  let D' := D.map e.finsetCongr.toEmbedding
  let T' := T.map e.finsetCongr.toEmbedding
  have sizes (F : Finset (Finset X)) (u : ∀ B∈F,B.card=k) :
      ∀ B∈F.map e.finsetCongr.toEmbedding,B.card=k := by
    intro B hB
    obtain ⟨A,a,rfl⟩ := mem_map.mp hB
    exact (card_map _).trans (u A a)
  have thin' : ∀ A∈D',∀ B∈D',A≠B → (A∩B).card<r := by
    intro A ha B hb ne
    obtain ⟨P,p,rfl⟩ := mem_map.mp ha
    obtain ⟨S,s,rfl⟩ := mem_map.mp hb
    change (P.map e.toEmbedding ∩ S.map e.toEmbedding).card<r
    rw [←map_inter,card_map]
    exact thin P p S s fun eq => ne (eq ▸ rfl)
  have degrees' (x) : pointLoad T' x ≤ C*(Fintype.card X)^(k-r-1) := by
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [show pointLoad T' (e y)=pointLoad T y from point_load_transport e T y]
    exact degrees y
  have mus : overlapMean k D' T'=blockMean k D T := by simp [overlapMean,blockMean,D',T']
  have atoms (j) : relabellingAtom D' T' j=blockAtom D T j := by
    simp only [relabellingAtom,blockAtom,D',T',histogram_transport,Fintype.card_perm,Fintype.card_fin]
  have h := sparse_poisson_comparison (sizes D uniform) thin' (sizes T target) rank rk large
    (by simpa [T'] using size : T'.card≤C*(Fintype.card X)^(k-r)) degrees' (mus.trans_le small) nn le limit
  change (∑' j, |relabellingAtom D' T' j-poissonAtom rate j|) ≤
    2*((2*((sparseConstant r k C:ℝ)/Fintype.card X)+|overlapMean k D' T'-rate|)/(1-q)) at h
  simpa only [atoms,mus] using h

#print axioms sparse_label_comparison
end
end Erdos722.SparseTarget
