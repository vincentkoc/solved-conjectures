import Green53HeavyCoordinateMass
import Green53AnchoredSigningCounts

/-! # Placing the heavy inputs below all active characters -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open scoped Classical
variable {E J : Type*} [Fintype E] [Fintype J] {m : ℕ}

theorem separate_orientation (S : E → Finset J) (B D : ℕ) (width : ∀ e,(S e).card≤B) :
    let H := heavy S D
    ∃ (col : J → ℕ) (v : residualRows S H → J),
      (∀ j, col j < D*B+2) ∧ (∀ j∈H,col j=0) ∧
      (∀ e,0<col (v e)) ∧ oriented (fun e : residualRows S H => S e.val) v col ∧
      ∀ j,(fiber v j).card≤D := by
  classical
  let H := heavy S D
  let V := residualRows S H
  let S' := residualSupport S H
  have w (e:V) : (S' e).card≤B := (card_le_card sdiff_subset).trans (width e.val)
  obtain ⟨d,v,bound,ord,load⟩ := orient_supports S' (residual_nonempty S H) B D w (residual_degree S D)
  let col (j:J) := if j∈H then 0 else d j+1
  have away (e:V) : v e∉H := (mem_sdiff.mp (ord e).1).2
  refine ⟨col,v,?_,fun j hj => if_pos hj,?_,?_,load⟩
  · intro j
    by_cases hj:j∈H
    · simp [col,hj]
    · simpa [col,hj] using Nat.succ_lt_succ (bound j)
  · intro e
    simp [col,away e]
  · intro e
    refine ⟨(mem_sdiff.mp (ord e).1).1,?_⟩
    intro h hs ne
    by_cases hh : h∈H
    · simp [col,hh,away e]
    · simpa [col,hh,away e] using Nat.succ_lt_succ ((ord e).2 h (mem_sdiff.mpr ⟨hs,hh⟩) ne)

theorem zero_prefix (S : E → Finset J) (v : E → J) (col : J → ℕ) (w : Fin m → E → ℤ)
    (pos : ∀ e, 0<col (v e)) (B : ℕ) (x : J → F) :
    x∈prefixWords col (coeff S v w) B 1 := by
  classical
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro l hl i
  obtain rfl : l=0 := by omega
  have empty (j : layer col 0) : fiber v j.val=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have eq := (mem_filter.mp he).2
    have zero : col j.val=0 := (mem_filter.mp j.property).2
    have p := pos e
    rw [eq,zero] at p
    omega
  simp [stageScore,weightedScore,coeff,empty]

theorem initial_stable (col : J → ℕ) (H : Finset J) (base : ∀ j∈H,col j=0) (k : ℕ) (kp : 0<k)
    (x : J → F) (u : layer col k → F) : ∀ j∈H,patch (layer col k) x u j=x j := by
  intro j hj
  have notin : j∉layer col k := fun h => kp.ne' ((base j hj).symm.trans (mem_filter.mp h).2).symm
  simp [patch,notin]
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.separate_orientation
#print axioms Green53HeavyBasisWindows.zero_prefix
#print axioms Green53HeavyBasisWindows.initial_stable
