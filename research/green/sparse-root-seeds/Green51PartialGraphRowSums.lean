import Green51PartialGraphSquares

/-! # Sums of an origin row and a partially defined graph with complete derivatives -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51OneHoleRoots
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem mixed_square_union (S : Finset W) (f : W→V) (ne : S.Nonempty) (good : CompleteOn S f)
    (C : Finset V) (zc : (0:V)∈C) :
    let P := originRow W C
    let D := partialGraph S f
    (P+P)∪(D+D)=(P+D)+(P+D) := by
  dsimp only
  rw [add_add_add_comm]
  have zc2 : (0:V)∈C+C := by simpa only [zero_add] using add_mem_add zc zc
  have zp := (origin_square (W:=W) C 0 0).mpr ⟨rfl,zc2⟩
  have zd := (partial_square S f ne good 0 0).mpr (Or.inr rfl)
  ext ⟨w,a⟩
  constructor
  · intro h
    rcases mem_union.mp h with l|r
    · simpa using add_mem_add l zd
    · simpa using add_mem_add zp r
  · intro h
    obtain ⟨⟨i,b⟩,hi,⟨j,c⟩,hj,eq⟩ := mem_add.mp h
    obtain ⟨rfl,hb⟩ := (origin_square ..).mp hi
    have jw : j=w := by simpa using congrArg Prod.fst eq
    by_cases hw : w=0
    · have hj0 : j=0 := jw.trans hw
      obtain rfl := ((partial_square S f ne good j c).mp hj).resolve_left (not_not.mpr hj0)
      have ba : b=a := by simpa using congrArg Prod.snd eq
      exact mem_union_left _ ((origin_square ..).mpr ⟨hw,ba ▸ hb⟩)
    · exact mem_union_right _ ((partial_square S f ne good w a).mpr (Or.inl hw))

theorem partial_row_hole (S : Finset W) (f : W→V) (ne : S.Nonempty) (good : CompleteOn S f)
    {C : Finset V} (zc : (0:V)∈C) {u : V} (nu : u≠0) (hole : C+C=univ.erase u) :
    let B := originRow W C+partialGraph S f
    B+B=univ.erase (0,u) := by
  dsimp only
  rw [←mixed_square_union S f ne good C zc]
  ext ⟨w,a⟩
  rw [mem_union,origin_square,partial_square S f ne good,hole]
  simp only [mem_erase,mem_univ,and_true,Prod.mk.injEq]
  by_cases hw : w=0 <;> by_cases ha : a=0 <;> simp [hw,ha,Ne.symm nu]

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.mixed_square_union
#print axioms Green51SparseRootExamples.partial_row_hole
