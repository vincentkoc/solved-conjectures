import Erdos722CommonCoreCoordinates

/-! # Dimension and relation invariants of the three quotient directions -/
namespace Erdos722.SlopeCensus
open Module ThreeColourRows
noncomputable section

abbrev AxisKey := ℕ × ℕ × ℕ × ℕ
abbrev Key := ℕ × AxisKey

variable {X : Type*} [AddCommGroup X] [Module F X]

def axisKey (t : DisjointTriples X) : AxisKey :=
  let a := finrank F t.1.1
  let b := finrank F t.1.2.1
  let c := finrank F t.1.2.2
  (a,b,c,a+b+c-finrank F ↥(t.1.1⊔(t.1.2.1⊔t.1.2.2)))

theorem axisKey_eq (t : DisjointTriples X) (a b c h : ℕ) : axisKey t=(a,b,c,h) ↔
    finrank F t.1.1=a ∧ finrank F t.1.2.1=b ∧ finrank F t.1.2.2=c ∧
      a+b+c-finrank F ↥(t.1.1⊔(t.1.2.1⊔t.1.2.2))=h := by
  simp only [axisKey,Prod.mk.injEq]
  constructor <;> rintro ⟨rfl,rfl,rfl,w⟩ <;> exact ⟨rfl,rfl,rfl,w⟩

def axisStratumEquiv (a b c h : ℕ) : {z : DisjointTriples X // axisKey z=(a,b,c,h)} ≃ TripleStratum X a b c h where
  toFun z := by
    have e := (axisKey_eq ..).mp z.2
    exact ⟨(⟨_,e.1⟩,⟨_,e.2.1⟩,⟨_,e.2.2.1⟩),z.1.2.1,z.1.2.2.1,z.1.2.2.2,e.2.2.2⟩
  invFun z := by
    let t : DisjointTriples X := ⟨(z.1.1.1,z.1.2.1.1,z.1.2.2.1),z.2.1,z.2.2.1,z.2.2.2.1⟩
    exact ⟨t,(axisKey_eq ..).mpr ⟨z.1.1.2,z.1.2.1.2,z.1.2.2.2,z.2.2.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem axisKey_bounds [Finite X] (t : DisjointTriples X) {a b c h : ℕ} (key : axisKey t=(a,b,c,h)) :
    a≤finrank F X ∧ b≤finrank F X ∧ c≤finrank F X ∧ h≤c := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (axisKey_eq ..).mp key
  refine ⟨t.1.1.finrank_le,t.1.2.1.finrank_le,t.1.2.2.finrank_le,?_⟩
  have rank := Submodule.finrank_sup_add_finrank_inf_eq t.1.1 t.1.2.1
  rw [t.2.1.eq_bot,finrank_bot,add_zero] at rank
  have incl : t.1.1⊔t.1.2.1≤t.1.1⊔(t.1.2.1⊔t.1.2.2) := sup_le_sup_left le_sup_left _
  have le := Submodule.finrank_mono incl
  omega

abbrev Coordinates (d : ℕ) := (K : AxisSpace d) × DisjointTriples (Plane d ⧸ K)
abbrev PureRows (d : ℕ) := {W : RowSpace d // purePart W=W}

def allRows (d : ℕ) : Coordinates d ≃ PureRows d := by
  let pack (K : AxisSpace d) : FixedCore K ≃ {W : PureRows d // common W.1=K} := {
    toFun := fun W => ⟨⟨W.1,W.2.1⟩,W.2.2⟩
    invFun := fun W => ⟨W.1.1,W.1.2,W.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Equiv.sigmaCongrRight (fun K => (coreCoordinates K).symm.trans (pack K))).trans
    (Equiv.sigmaFiberEquiv (fun W : PureRows d => common W.1))

theorem allRows_apply {d : ℕ} (z : Coordinates d) : ((allRows d) z).1=(liftedRows z.1 z.2).1 := rfl

def key {d : ℕ} (z : Coordinates d) : Key := (dim z.1,axisKey z.2)

#print axioms axisKey_bounds
#print axioms axisStratumEquiv
#print axioms allRows
end
end Erdos722.SlopeCensus
