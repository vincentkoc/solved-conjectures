import Green53ConeVerticalDirections

/-! # Affine flats in the column cone have bounded base rank or bounded fibre rank -/

open scoped Pointwise

open AffineSubspace
open scoped Classical
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V : Type*} [Fintype I] [Fintype V] [AddCommGroup V] [Module F V]

theorem affine_cone_bound (S : AffineSubspace F (V × (I → V))) (nonempty : (S : Set (V × (I → V))).Nonempty)
    (inside : (S : Set _) ⊆ column_cone I V) :
    Module.finrank F S.direction ≤ max (Module.finrank F V) (Fintype.card I) := by
  classical
  obtain ⟨p,hp⟩ := nonempty
  by_cases varies : ∃ q∈S,p.1≠q.1
  · obtain ⟨q,hq,ne⟩ := varies
    apply le_trans _ (le_max_left ..)
    let L := (LinearMap.fst F V (I → V)).comp S.direction.subtype
    apply LinearMap.finrank_le_finrank_of_injective (f:=L)
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro z hz
    exact Subtype.ext (vertical_vanish S inside p q hp hq ne z.val z.property hz)
  · push_neg at varies
    have vert (z : S.direction) : z.val.1=0 := by
      have eq' : p.1=z.val.1+p.1 := varies (z.val+ᵥp) (vadd_mem_of_mem_direction z.property hp)
      exact add_right_cancel (eq'.symm.trans (zero_add p.1).symm)
    let code (z : S.direction) (i : I) := decide (z.val.2 i=0)
    have inj : Function.Injective code := by
      intro z w eq'
      apply Subtype.ext
      apply Prod.ext ((vert z).trans (vert w).symm)
      funext i
      have e := congrFun eq' i
      have a := vertical_choices S inside z.val z.property (vert z) p hp i
      have b := vertical_choices S inside w.val w.property (vert w) p hp i
      by_cases hz : z.val.2 i=0 <;> by_cases hw : w.val.2 i=0
      · exact hz.trans hw.symm
      · simp [code,hz,hw] at e
      · simp [code,hz,hw] at e
      · exact (a.resolve_left hz).trans (b.resolve_left hw).symm
    have count := Fintype.card_le_of_injective code inj
    rw [← Nat.card_eq_fintype_card (α:=S.direction),Module.natCard_eq_pow_finrank (K:=F),
      Nat.card_zmod,Fintype.card_fun,Fintype.card_bool] at count
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp count).trans (le_max_right ..)

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.affine_cone_bound
