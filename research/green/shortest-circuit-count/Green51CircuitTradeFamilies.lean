import Green51CancelledTradeSums
import Green51TradedCircuitCoordinates
import Green51OddCircuitBasis

/-! # Distinct equal-length circuit trades indexed by cancelled masks -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51CircuitMatching Green51GirthFrame
open scoped BigOperators Classical
namespace Green51CircuitTrades

variable {I G : Type*} [AddCommGroup G] [Module F G] [DecidableEq I] [DecidableEq G]

noncomputable def shortestFamily (D : Finset G) := D.powerset.filter (fun C => ShortestOddCircuit D C)

theorem trade_count (D C Z K : Finset G) (v : I ↪ G) (S A L : I → Finset G) (Y : Finset I)
    (short : ShortestOddCircuit D C) (zd : Z⊆D) (cz : Disjoint C Z)
    (sc : ∀ i∈Y,S i⊆C) (az : ∀ i∈Y,A i⊆Z) (vd : ∀ i∈Y,v i∈D)
    (out : ∀ i∈Y,v i∉C∪Z) (rep : ∀ i∈Y,(∑ x∈S i,x)+(∑ a∈A i,a)=v i)
    (tri : (Y : Set I).PairwiseDisjoint (fun i => S i\K)) (three : ∀ i∈Y,(S i\K).card=3)
    (labs : (Y : Set I).PairwiseDisjoint L) (two : ∀ i∈Y,(L i).card=2)
    (coord : ∀ i∈Y,A i∩Y.biUnion L=L i) :
    2^(Y.card-(K.card+(Z\Y.biUnion L).card))≤(shortestFamily D).card := by
  classical
  let T (i : I) := S i\K
  let H := Y.biUnion L
  let V := cancelled Y (fun i => S i∩K) (fun i => A i\H)
  have cap := zero_masks Y K (Z\H) (fun i => S i∩K) (fun i => A i\H)
    (fun _ _ => inter_subset_right) (fun i hi x hx => mem_sdiff.mpr ⟨az i hi (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩)
  have lz (i : I) (hi : i∈Y) : L i⊆Z := (coord i hi ▸ inter_subset_left).trans (az i hi)
  have maps (P : Finset I) (hp : P∈V) : swapped C v T L P∈shortestFamily D := by
    have data := mem_filter.mp hp
    have py := mem_powerset.mp data.1
    have tc (i : I) (ip : i∈P) : T i⊆C := sdiff_subset.trans (sc i (py ip))
    have zz (i : I) (ip : i∈P) : L i⊆Z := lz i (py ip)
    have oo (i : I) (ip : i∈P) : v i∉C∪Z := out i (py ip)
    have ts : (P : Set I).PairwiseDisjoint T := fun _ h _ k ne => tri (py h) (py k) ne
    have ls : (P : Set I).PairwiseDisjoint L := fun _ h _ k ne => labs (py h) (py k) ne
    have size := swap_size C Z v T L P cz tc zz oo ts ls (fun i ip => three i (py ip)) (fun i ip => two i (py ip))
    have eq := cancelled_sum v S A L K H P (fun i h => coord i (py h)) (fun i h => rep i (py h)) data.2.1 data.2.2
    have zero := swap_sum C Z v T L P cz tc zz oo ts ls short.2.2.1 eq
    have sub : swapped C v T L P⊆D := by
      apply union_subset (union_subset (sdiff_subset.trans short.1) ((biUnion_subset.mpr zz).trans zd))
      intro x hx
      obtain ⟨i,ip,rfl⟩ := mem_map.mp hx
      exact vd i (py ip)
    exact mem_filter.mpr ⟨mem_powerset.mpr sub,sub,size ▸ short.2.1,zero,fun R rd odd rel =>
      size ▸ short.2.2.2 R rd odd rel⟩
  have inj : Set.InjOn (swapped C v T L) (V : Set (Finset I)) := by
    intro P ph Q qh eq
    have py : P⊆Y := mem_powerset.mp (mem_filter.mp ph).1
    have qy : Q⊆Y := mem_powerset.mp (mem_filter.mp qh).1
    ext i
    by_cases iy : i∈Y
    · have a := swap_marker C Z v T L P i (out i iy) (fun j h => lz j (py h))
      have b := swap_marker C Z v T L Q i (out i iy) (fun j h => lz j (qy h))
      rw [eq] at a
      exact a.symm.trans b
    · exact iff_of_false (fun h => iy (py h)) (fun h => iy (qy h))
  have sub : V.image (swapped C v T L)⊆shortestFamily D := by
    rintro _ h
    obtain ⟨P,hp,rfl⟩ := mem_image.mp h
    exact maps P hp
  have count := card_le_card sub
  rw [card_image_of_injOn inj] at count
  exact cap.trans count

end Green51CircuitTrades

#print axioms Green51CircuitTrades.trade_count
