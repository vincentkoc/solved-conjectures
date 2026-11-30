import Erdos722TwoHoleSublineCriterion

/-! The unique center of every four-set on a recognized subline lies on
that subline, even when the ambient binary field is imperfect. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

theorem subline_center {U B : Finset (OnePoint K)} (line : isSubfieldLine U)
    (inc : B⊆U) (four : B.card=4) : ∃ t∈U,centered t B ∧ ∀ s,centered s B → s=t := by
  obtain ⟨g,a,h0,h1,rfl⟩ := quartet_normal_form four
  let V := move g⁻¹ U
  have inc' (p : OnePoint K) (hp : p∈quartet a) : p∈V :=
    (member_in_chart g U p).mpr (inc ((mem_move g (quartet a) p).mpr hp))
  have hi := inc' ∞ (by simp [quartet])
  have hz := inc' (↑(0:K)) (by simp [quartet])
  have ho := inc' (↑(1:K)) (by simp [quartet])
  have closed (p : OnePoint K) (hp : p∈V) : closedAt p V := by
    apply (closedAt_move g p V).mp
    rw [show move g V=U from move_cancel g U]
    exact subfieldLine_closed line ((member_in_chart g U p).mp hp)
  obtain ⟨S,mem⟩ := normalized_support V hi hz ho (closed _ hi) (closed _ hz)
  let : Finite S := Finite.of_injective
    (fun x : S ↦ (⟨↑(x:K),(mem _).mpr x.property⟩ : V))
    (fun _ _ h ↦ Subtype.ext (coe_eq_coe.mp (congrArg Subtype.val h)))
  have ha : a∈S := (mem _).mp (inc' (↑a) (by simp [quartet]))
  obtain ⟨y,hy⟩ := finite_squares (⟨a,ha⟩ : S)
  have eq : (y:K)^2=a := congrArg Subtype.val hy
  refine ⟨g • (↑(y:K):OnePoint K),(member_in_chart g U _).mp ((mem _).mpr y.property),
    (centered_move _ _ _).mpr ((normalized_center h0 h1 _).mpr eq),?_⟩
  intro s hs
  obtain ⟨z,hz⟩ := (MulAction.toPerm g).surjective s
  change g • z=s at hz
  rw [←hz] at hs ⊢
  have center := (centered_move g _ _).mp hs
  cases z with
  | infty => exact (center_omitted center (by simp [quartet])).elim
  | coe z =>
    have same : z=(y:K) := by
      simpa only [sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] using
        ((normalized_center h0 h1 _).mp center).trans eq.symm
    rw [same]

#print axioms subline_center
end Erdos722.TwoPunctures
