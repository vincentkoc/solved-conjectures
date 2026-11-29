import Erdos478UniformEndpointPatterns
import Erdos478PrefixDegreeProduct
import Erdos478LastAffineCoefficient

/-! Truncate a bounded dependence among modular roots precisely where its
last nonzero coefficient occurs, retaining the degree gap at that endpoint. -/
namespace Erdos478.AffineEndpointSets
open Finset Polynomial ProgressionErasures
noncomputable section

private def preceding {s : ℕ} (m : Fin (s+1)) (T : Fin (s+1) → EndpointType) : List (Entries s) :=
  ((List.finRange s).filter (fun i => i.castSucc < m)).map (fun i => (i,T i.castSucc))

private theorem preceding_product {s : ℕ} (m : Fin (s+1)) (T : Fin (s+1) → EndpointType) :
    patternDegree (preceding m T)=∏ i : Fin s,if i.castSucc < m then (T i.castSucc).length else 1 := by
  rw [Fin.prod_univ_def,List.prod_map_ite]
  simp [patternDegree,wordDegree,preceding,Function.comp_def]

private theorem preceding_sum {s p : ℕ} (m : Fin (s+1)) (T : Fin (s+1) → EndpointType)
    (b : Fin s → ℤ) (y : Fin (s+1) → ZMod p) (zero : ∀ i,¬i.castSucc < m → b i=0) :
    ((preceding m T).map (fun q => (b q.1:ZMod p)*y q.1.castSucc)).sum=
      ∑ i : Fin s,(b i:ZMod p)*y i.castSucc := by
  have form (i : Fin s) : (b i:ZMod p)*y i.castSucc=
      (if i.castSucc < m then (b i:ZMod p)*y i.castSucc else 0) := by
    by_cases h : i.castSucc < m <;> simp [h,zero]
  rw [sum_congr rfl (fun i _ => form i),Fin.sum_univ_def,List.sum_map_ite]
  simp [preceding,Function.comp_def]

theorem exceptional_of_roots {s p K B : ℕ} [Fact p.Prime]
    (T : Fin (s+1) → EndpointType) (y : Fin (s+1) → ZMod p) (eligible : ∀ i,T i∈endpointTypes K)
    (roots : ∀ i,((T i).poly (ZMod p)).IsRoot (y i)) (large : ∀ i,1<(T i).length)
    (square : ∀ i j,i<j → (T i).length^2<(T j).length)
    (a : Fin s → ℤ) (nz : a≠0) (short : ∀ i,(a i).natAbs≤B)
    (eq : ∑ i,(a i:ZMod p)*y i.castSucc=(∑ i,(a i:ZMod p))*y (Fin.last s)) :
    Exceptional (obstruction s K) p B := by
  obtain ⟨m,b,small,nonzero,zero,lin⟩ := last_relation y a nz short eq
  let L := preceding m T
  have members (q : Entries s) (hq : q∈L) : q.2=T q.1.castSucc := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    rfl
  apply obstruction_witness (L:=L) (z:=T m)
  · simpa [L,preceding] using List.length_filter_le (fun i : Fin s => decide (i.castSucc < m)) (List.finRange s)
  · intro q hq
    rw [members q hq];exact eligible _
  · exact eligible _
  · rw [show L=preceding m T from rfl,preceding_product]
    exact degree_prefix (fun i => (T i).length) large square m
  · refine ⟨b,small,nonzero,pattern_divides L (T m) b (fun q => y q.1.castSucc) (y m) ?_ (roots m) ?_⟩
    · intro q hq
      rw [members q hq];exact roots _
    · exact (preceding_sum m T b y zero).trans lin

#print axioms exceptional_of_roots
end
end Erdos478.AffineEndpointSets
