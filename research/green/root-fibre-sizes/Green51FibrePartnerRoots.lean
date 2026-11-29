import Green51FibrePartnerIntervals
import Green51CompleteFibreExamples
import Green51PartialGraphRootWitness
import Green51FibreWitnessTransport
import Green51FibreDivisorBounds

/-! # Realizing both prescribed fibre sizes in an ordinary root -/

open scoped Pointwise

namespace Green51PossibleRootFibres

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs Green51HyperplaneRoots
open Green51SparseRootExamples
open scoped Classical Pointwise

theorem partial_occurs {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W] [Fintype W]
    (S : Finset W) (f : W→V) (good : CompleteOn S f) {C : Finset V} {u : V}
    (z : (0:V)∈C) (nz : u≠0) (hole : C+C=univ.erase u) (two : 1<C.card) (many : 1<S.card) :
    Occurs (W×V) C.card S.card := by
  obtain ⟨miss,root,size,card⟩ := partial_root S f (card_pos.mp (by omega)) good z nz hole
  refine ⟨_,(0,u),_,fun h => nz (congrArg Prod.snd h),miss,root,?_,?_,?_⟩
  · simp [slab_rows,origin_card]
  · simp [slab_rows,partial_card]
  · rw [card,size]
    have bound := factors_maximum (show 0<C.card*S.card by positivity)
    exact lt_of_le_of_ne bound.1 (fun eq => by rcases bound.2.mp eq with h|h <;> omega)

theorem far_partners {c d : ℕ} (poss : Allowed c) (far : 160*c^2≤d) :
    ∃ n, Occurs (Cube n) c d := by
  obtain ⟨r,hr,cap,C,u,cc,z,nz,hole⟩ := cube_examples poss
  let E := GaloisField 2 r
  let Z := E×E
  letI : NeZero r := ⟨hr.ne'⟩
  letI : Fintype E := Fintype.ofFinite _
  have ce : Fintype.card E=2^r := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),GaloisField.finrank 2 hr.ne',ZMod.card]
  have cz : Fintype.card Z=(2^r)^2 := by simp [Z,ce,pow_two]
  have start : 10*Fintype.card Z≤d := by
    rw [cz]
    have sq := Nat.mul_self_le_mul_self cap
    nlinarith
  obtain ⟨f,good⟩ := complete_cube hr
  obtain ⟨m,S,g,sz,_,all⟩ := axis_support (Z:=Z) f good start
  let W := Z×(Cube 2×Cube m)
  have twoc : 1<c := by rcases poss with rfl|rfl|h <;> omega
  have twod : 1<d := by nlinarith
  have occ := partial_occurs S g all z nz hole (cc ▸ twoc) (sz ▸ twod)
  let N := Module.finrank (ZMod 2) (W×Cube r)
  let e := (LinearEquiv.ofFinrankEq (R:=ZMod 2) (W×Cube r) (Cube N) (by simp [Cube,N])).toAddEquiv
  exact ⟨N,cc ▸ sz ▸ occurs_transport e occ⟩

end Green51PossibleRootFibres

#print axioms Green51PossibleRootFibres.partial_occurs
#print axioms Green51PossibleRootFibres.far_partners
