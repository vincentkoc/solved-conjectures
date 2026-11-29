import Green51CompleteAxisSeeds
import Green51FibreSizeIntervals

/-! # An axis seed can be extended to every sufficiently large partner size -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green50Downsets Green51FibreGraphs Green51SparseRootExamples
open scoped Classical Pointwise

theorem axis_range {z d : ℕ} (zp : 0<z) (start : 10*z≤d) :
    ∃ (m : ℕ), 0 < m ∧ z*(6+2^m)≤d ∧ d≤z*(4*2^m) := by
  by_cases small : d≤16*z
  · exact ⟨2,by decide,by omega,by omega⟩
  let x := d/z
  have big : 16≤x := (Nat.le_div_iff_mul_le zp).mpr (by omega)
  let m := x.log2-1
  have degree : 4≤x.log2 := (Nat.le_log2 (by omega)).mpr big
  have eq : m+1=x.log2 := by dsimp [m]; omega
  have lo := Nat.log2_self_le (show x≠0 by omega)
  have hi := Nat.lt_log2_self (n:=x)
  rw [←eq,pow_succ] at lo
  rw [←eq,pow_succ,pow_succ] at hi
  have left : 6+2^m≤x := by omega
  have right : d<4*2^m*z := by
    exact (Nat.div_lt_iff_lt_mul zp).mp (show d/z<4*2^m by omega)
  exact ⟨m,by omega,(Nat.mul_comm ..).trans_le ((Nat.le_div_iff_mul_le zp).mp left),
    (Nat.mul_comm ..) ▸ right.le⟩

theorem axis_support {Z V : Type*} [AddCommGroup Z] [Module (ZMod 2) Z] [Fintype Z] [DecidableEq Z]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (f : Z → V) (good : Complete f) {d : ℕ} (start : 10*Fintype.card Z≤d) :
    ∃ (m : ℕ) (S : Finset (Z × (Cube 2 × Cube m))) (g : Z × (Cube 2 × Cube m) → V),
      S.card=d ∧ S.Nonempty ∧ CompleteOn S g := by
  obtain ⟨m,hm,lo,hi⟩ := axis_range Fintype.card_pos start
  let e : Cube m := fun _ => 1
  have ne : e≠0 := fun bad => one_ne_zero (congrFun bad ⟨0,hm⟩)
  let seed := axisSeed Z (Cube 2) e
  have cc : seed.card=Fintype.card Z*(6+2^m) := by
    rw [axis_seed_card e ne]
    simp only [Cube,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    rw [show 2*2^2+2^m = (6+2^m)+2 by ring,Nat.add_sub_cancel]
  have cap : Fintype.card (Z×(Cube 2×Cube m))=Fintype.card Z*(4*2^m) := by simp [Cube,Fintype.card_prod]
  obtain ⟨S,inc,_,sz⟩ := exists_subsuperset_card_eq (subset_univ seed) (cc ▸ lo) (by rwa [card_univ,cap])
  exact ⟨m,S,axisLabel f,sz,(axis_seed_nonempty e ne).mono inc,complete_mono inc (axis_seed_complete f good e ne)⟩

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.axis_range
#print axioms Green51PossibleRootFibres.axis_support
