import Erdos722DisjointTripleCensus
import Erdos722CanonicalSlopeAxes

/-! # Canonical pure row spaces above a fixed common direction space -/
namespace Erdos722.SlopeCensus
open ThreeColourRows Module
noncomputable section

abbrev DisjointTriples (X : Type*) [AddCommGroup X] [Module F X] :=
  {t : Submodule F X × Submodule F X × Submodule F X //
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2}

variable {X : Type*} [AddCommGroup X] [Module F X]

theorem comap_pair (K : Submodule F X) {U V : Submodule F (X ⧸ K)} (ds : Disjoint U V) :
    U.comap K.mkQ⊓V.comap K.mkQ=K := by
  rw [←Submodule.comap_inf,ds.eq_bot,Submodule.comap_bot,Submodule.ker_mkQ]

theorem map_pair {K U V : Submodule F X} (hu : K≤U) (hv : K≤V) (meet : U⊓V=K) :
    Disjoint (U.map K.mkQ) (V.map K.mkQ) := by
  apply disjoint_iff.mpr
  apply Submodule.comap_injective_of_surjective K.mkQ_surjective
  rw [Submodule.comap_inf,Submodule.comap_map_mkQ,Submodule.comap_map_mkQ,
    sup_eq_right.mpr hu,sup_eq_right.mpr hv,meet,Submodule.comap_bot,Submodule.ker_mkQ]

theorem axes_of_lifts (K : Submodule F X) (t : DisjointTriples (X ⧸ K)) :
    let U := t.1.1.comap K.mkQ
    let V := t.1.2.1.comap K.mkQ
    let T := t.1.2.2.comap K.mkQ
    firstSpace (rows U V T)=U ∧ secondSpace (rows U V T)=V ∧ diagonalSpace (rows U V T)=T := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · ext x
    change (x,0)∈rows _ _ _ ↔ _
    rw [first_directions,comap_pair K t.2.2.2,sup_eq_left.mpr (K.le_comap_mkQ _)]
  · ext x
    change (0,x)∈rows _ _ _ ↔ _
    rw [second_directions,comap_pair K t.2.2.1,sup_eq_left.mpr (K.le_comap_mkQ _)]
  · ext x
    change (x,x)∈rows _ _ _ ↔ _
    rw [diagonal_directions,comap_pair K t.2.1,sup_eq_left.mpr (K.le_comap_mkQ _)]

variable {d : ℕ}
abbrev FixedCore (K : AxisSpace d) := {W : RowSpace d // purePart W=W ∧ common W=K}

def reduceAxes (K : AxisSpace d) (z : FixedCore K) : DisjointTriples (Plane d ⧸ K) := by
  let W := z.1
  have inc (i : Fin 3) : K≤axes W i := z.2.2 ▸ common_le W i
  have ds (i j : Fin 3) (ne : i≠j) : Disjoint ((axes W i).map K.mkQ) ((axes W j).map K.mkQ) :=
    map_pair (inc i) (inc j) ((axes_pair W i j ne).trans z.2.2)
  exact ⟨((firstSpace W).map K.mkQ,(secondSpace W).map K.mkQ,(diagonalSpace W).map K.mkQ),
    ds 0 1 (by decide),ds 0 2 (by decide),ds 1 2 (by decide)⟩

def liftedRows (K : AxisSpace d) (t : DisjointTriples (Plane d ⧸ K)) : FixedCore K := by
  let W := rows (t.1.1.comap K.mkQ) (t.1.2.1.comap K.mkQ) (t.1.2.2.comap K.mkQ)
  have ax := axes_of_lifts K t
  exact ⟨W,purePart_rows ..,by change firstSpace W⊓secondSpace W=K;rw [show firstSpace W=_ from ax.1,
    show secondSpace W=_ from ax.2.1,comap_pair K t.2.1]⟩

def coreCoordinates (K : AxisSpace d) : FixedCore K ≃ DisjointTriples (Plane d ⧸ K) where
  toFun := reduceAxes K
  invFun := liftedRows K
  left_inv z := by
    apply Subtype.ext
    have inc (i : Fin 3) : K≤axes z.1 i := z.2.2.ge.trans (common_le z.1 i)
    change rows (((firstSpace z.1).map K.mkQ).comap K.mkQ) (((secondSpace z.1).map K.mkQ).comap K.mkQ)
      (((diagonalSpace z.1).map K.mkQ).comap K.mkQ)=z.1
    simp only [Submodule.comap_map_mkQ]
    rw [sup_eq_right.mpr (show K≤firstSpace z.1 from inc 0),sup_eq_right.mpr (show K≤secondSpace z.1 from inc 1),
      sup_eq_right.mpr (show K≤diagonalSpace z.1 from inc 2)]
    exact z.2.1
  right_inv t := by
    apply Subtype.ext
    let W := (liftedRows K t).1
    change ((firstSpace W).map K.mkQ,(secondSpace W).map K.mkQ,(diagonalSpace W).map K.mkQ)=t.1
    have ax := axes_of_lifts K t
    rw [show firstSpace W=_ from ax.1,show secondSpace W=_ from ax.2.1,show diagonalSpace W=_ from ax.2.2]
    have back (S : Submodule F (Plane d ⧸ K)) : (S.comap K.mkQ).map K.mkQ=S :=
      Submodule.map_comap_eq_self (by rw [K.range_mkQ];exact le_top)
    rw [back,back,back]

#print axioms reduceAxes
#print axioms coreCoordinates
end
end Erdos722.SlopeCensus
