import Green51PackedCircuitBasis

/-! # Separating the extra basis directions from an odd circuit -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold Green51GirthFrame Green51RowPacking
open scoped BigOperators Classical
namespace Green51CircuitTrades

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

theorem external_readout {D C H : Finset G} (short : ShortestOddCircuit D C) {p : G} (hp : p∈C)
    (basis : C.erase p⊆H) (ind : LinearIndepOn F id (H : Set G)) {a : G} (ha : a∈H\C.erase p) :
    ∃ f : G →ₗ[F] F,(∀ c∈C,f c=0) ∧ ∀ c∈H,f c=if c=a then 1 else 0 := by
  classical
  obtain ⟨f,values⟩ := extend_values ind (fun c => if c=a then (1:F) else 0)
  have outside := (mem_sdiff.mp ha).2
  have zero (x : G) (hx : x∈C.erase p) : f x=0 := by
    have ne : x≠a := fun h => outside (h ▸ hx)
    simpa [ne] using values x (basis hx)
  have total : (∑ x∈C.erase p,x)=p := by
    simpa [sdiff_singleton_eq_erase] using circuit_complement_sum (singleton_subset_iff.mpr hp) short.2.2.1
  have fp : f p=0 := by rw [←total,map_sum,sum_eq_zero zero]
  refine ⟨f,?_,values⟩
  intro c hc
  by_cases h : c=p
  · simpa [h] using fp
  · exact zero c (mem_erase.mpr ⟨h,hc⟩)

theorem external_disjoint {D C H : Finset G} (short : ShortestOddCircuit D C) {p : G} (hp : p∈C)
    (basis : C.erase p⊆H) (ind : LinearIndepOn F id (H : Set G)) : Disjoint C (H\C.erase p) := by
  apply disjoint_left.mpr
  intro x xc xz
  obtain ⟨f,zero,one⟩ := external_readout short hp basis ind xz
  have e := one x (mem_sdiff.mp xz).1
  simp [zero x xc] at e

theorem row_marker {D C H : Finset G} (short : ShortestOddCircuit D C) {p : G} (hp : p∈C)
    (basis : C.erase p⊆H) (ind : LinearIndepOn F id (H : Set G)) (S A : Finset G)
    (sc : S⊆C) (az : A⊆H\C.erase p) (two : 2≤A.card) :
    (∑ v∈S,v)+(∑ a∈A,a)∉C∪(H\C.erase p) := by
  classical
  let u := (∑ v∈S,v)+(∑ a∈A,a)
  obtain ⟨a,b,aa,ba,ne⟩ := one_lt_card_iff.mp (show 1<A.card by omega)
  have some_a : ∃ x∈A,x≠u := by
    by_cases h : a=u
    · exact ⟨b,ba,h ▸ ne.symm⟩
    · exact ⟨a,aa,h⟩
  obtain ⟨x,xa,xu⟩ := some_a
  obtain ⟨f,zero,read⟩ := external_readout short hp basis ind (az xa)
  have obs : f u=1 := by
    dsimp [u]
    rw [map_add,map_sum,map_sum,sum_eq_zero (fun v h => zero v (sc h)),zero_add,
      sum_congr rfl (fun a ha => read a (mem_sdiff.mp (az ha)).1)]
    simp [xa]
  intro hit
  rcases mem_union.mp hit with hc|hz
  · exact one_ne_zero (obs.symm.trans (zero u hc))
  · have e := read u (mem_sdiff.mp hz).1
    simp [xu.symm,obs] at e

end Green51CircuitTrades

#print axioms Green51CircuitTrades.external_readout
#print axioms Green51CircuitTrades.external_disjoint
#print axioms Green51CircuitTrades.row_marker
