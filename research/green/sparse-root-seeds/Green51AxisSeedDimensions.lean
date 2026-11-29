import Green51CompleteAxisSeeds
import Green51SeedSupportCounts
import Green51RootCardTransport

/-! # A seed of square-root size in all sufficiently large binary dimensions -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Finset Green51OneHoleRoots Green51ExceptionalRoots Green51FibreGraphs Module
open scoped Classical Pointwise
noncomputable local instance : Fintype (GaloisField 2 3) := Fintype.ofFinite _

noncomputable local instance : DecidableEq (GaloisField 2 3) := Classical.decEq _

def seedSize (i j : ℕ) := 64*(2*2^i+2^j-2)

theorem seed_size_bound {i j : ℕ} (low : i≤ j) (high : j≤ i+1) :
    (seedSize i j)^2 ≤ 576*2^(6+i+j) := by
  let x := 2^i
  let y := 2^j
  have l : x≤ y := Nat.pow_le_pow_right (by decide) low
  have h : y≤2*x := by
    simpa [x,y,pow_succ,Nat.mul_comm] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) high
  have h' : (2*x+y)^2≤9*x*y := by
    zify at l h ⊢
    nlinarith [mul_nonneg (show (0:ℤ) ≤ y-x by omega) (show (0:ℤ) ≤ 4*x-y by omega)]
  have raw : seedSize i j≤64*(2*x+y) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have big := Nat.pow_le_pow_left raw 2
  have target : 2^(6+i+j)=64*x*y := by simp [x,y,pow_add]
  rw [target]
  calc (seedSize i j)^2 ≤ (64*(2*x+y))^2 := big
       _ ≤ 576*(64*x*y) := by nlinarith [Nat.mul_le_mul_left 4096 h']

set_option maxHeartbeats 800000 in
theorem axes_dimension_count {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {i j d : ℕ} (dj : 0< j) (dim : finrank (ZMod 2) V=(6+i+j)+3)
    (hd : seedSize i j≤ d) (big : 1< d) :
    (2^(6+i+j)-seedSize i j).choose (d-seedSize i j) ≤ (attainingRows V d).card := by
  let Z := ExampleDomain 0
  let X := Fin i → ZMod 2
  let Y := Fin j → ZMod 2
  let W := Z×(X×Y)
  let e : Y := fun _ => 1
  have he : e≠0 := fun h => one_ne_zero (congrFun h ⟨0,dj⟩)
  have zdim : finrank (ZMod 2) Z=6 := by simp [Z,ExampleDomain,Module.finrank_prod,GaloisField.finrank 2 (by decide : 3≠0)]
  have wdim : finrank (ZMod 2) W=6+i+j := by simp [W,X,Y,Module.finrank_prod,zdim,Nat.add_assoc]
  have wd : Fintype.card W=2^(6+i+j) := by rw [Module.card_eq_pow_finrank (K:=ZMod 2),wdim,ZMod.card]
  have zc : Fintype.card Z=64 := by rw [Module.card_eq_pow_finrank (K:=ZMod 2),zdim,ZMod.card]; decide
  have sc : (axisSeed Z X e).card=seedSize i j := by rw [axis_seed_card e he,zc]; simp [X,Y,seedSize]
  obtain ⟨f,good⟩ := complete_three 0
  have count := support_count_at (axisSeed Z X e) (axisLabel f) (axis_seed_complete f good e he) (show (axisSeed Z X e).card ≤ d by rwa [sc]) big
  have tr : finrank (ZMod 2) (W×Tri)=finrank (ZMod 2) V := by simp [Module.finrank_prod,Tri,wdim,dim]
  let equiv := (LinearEquiv.ofFinrankEq (W×Tri) V tr).toAddEquiv
  have enough : 1< Fintype.card (W×Tri) := by
    have p := Fintype.card_pos (α:=W)
    simp [Tri,Fintype.card_prod]
    omega
  apply le_trans _ (attaining_transport_le equiv (by omega : 0 < d) enough)
  rw [←sc,←wd]
  convert! count using 3 <;> first | rfl | apply Subsingleton.elim

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.seedSize
#print axioms Green51SparseRootExamples.seed_size_bound
#print axioms Green51SparseRootExamples.axes_dimension_count
