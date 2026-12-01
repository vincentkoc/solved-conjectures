import Green51TripleCubicRankArithmetic
import Green51BinaryRankTripleBlocks

/-! # realization of rank triangles in every sufficiently large binary space -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51TripleCubicSpectra

theorem combine_spaces {d e a b c x y z : ℕ} (h : Fits (Space d) a b c)
    (v : Fits (Space e) x y z) : Fits (Space (d+e)) (a+x) (b+y) (c+z) := by
  apply transfer (LinearEquiv.ofFinrankEq (Space d × Space e) (Space (d+e)) (by simp [Space,Module.finrank_prod]))
  exact combine h v

theorem optional_block {t : ℕ} (ht : t ≤ 1) : Fits (Space (2*t)) t t t := by
  interval_cases t
  · exact flat 0
  · apply transfer (LinearEquiv.ofFinrankEq (F×F) (Space (2*1)) (by simp [Space,Module.finrank_prod]))
    exact odd_block

theorem realize_ranks (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {a b c : ℕ} (h : Triangle a b c) (large : (a+b+c+1)/2 ≤ Module.finrank F V) :
    Fits V a b c := by
  obtain ⟨x,y,z,t,ht,ha,hb,hc⟩ := block_counts h
  let n := Module.finrank F V
  have hn : x+y+z+2*t ≤ n := by dsimp [n]; omega
  let u := n-(x+y+z+2*t)
  have total : x+y+z+2*t+u=n := by dsimp [u]; omega
  have raw := combine_spaces (combine_spaces (combine_spaces (combine_spaces (identical x) (left_only y))
    (right_only z)) (optional_block ht)) (flat u)
  change Fits (Space (x+y+z+2*t+u)) _ _ _ at raw
  rw [total] at raw
  have result : Fits (Space n) a b c := by
    simpa only [add_zero,zero_add,←ha,←hb,←hc] using raw
  apply transfer (LinearEquiv.ofFinrankEq (Space n) V (by simp [Space,n]))
  exact result

theorem finite_spectrum (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {a b c : ℕ} (large : (a+b+c+1)/2 ≤ Module.finrank F V) : Fits V a b c ↔ Triangle a b c := by
  constructor
  · rintro ⟨f,g,rfl,rfl,rfl⟩
    exact rank_triangle f g
  · exact fun h => realize_ranks V h large

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.combine_spaces
#print axioms Green51TripleCubicSpectra.optional_block
#print axioms Green51TripleCubicSpectra.realize_ranks
#print axioms Green51TripleCubicSpectra.finite_spectrum
