import HosoyaQuinticJointAveraging
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Weights invariant under a fixed power are uniform on coprime-order quotients. -/
namespace Arxiv.«2211.10788».FifthTowerJoint
open Finset QuinticJointLaw
noncomputable section
open scoped Classical

/-- A power-invariant weight factors across any quotient of order coprime to
that power. The source group and quotient may both be nonabelian. -/
theorem weighted_power_quotient {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (sur : Function.Surjective f) (W : G → ℝ) (V : H → ℝ) {d : ℕ}
    (cop : (Nat.card H).Coprime d) (fix : ∀ h g : G, W (h^d*g)=W g) :
    (Fintype.card H:ℝ)*(∑ g,W g*V (f g))=(∑ g,W g)*(∑ q,V q) := by
  apply weighted_quotient
  intro q
  obtain ⟨x,hx⟩ := (cop.pow_left_bijective (G:=H)).surjective q
  obtain ⟨h,rfl⟩ := sur x
  exact ⟨h^d,(map_pow f h d).trans hx,fix h⟩

theorem weighted_subgroup {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [H.Normal]
    (W : G → ℝ) {d : ℕ} (cop : H.index.Coprime d) (fix : ∀ h g : G, W (h^d*g)=W g) :
    (H.index:ℝ)*(∑ h : H,W h)=∑ g,W g := by
  classical
  let f := QuotientGroup.mk' H
  let V := fun q : G ⧸ H => if q=1 then (1:ℝ) else 0
  have L := weighted_power_quotient f (QuotientGroup.mk'_surjective H) W V cop fix
  have tot : (∑ q,V q)=1 := by simp [V]
  have part : (∑ g,W g*V (f g))=∑ h : H,W h := by
    calc
      _ = ∑ g ∈ univ.filter (·∈H),W g := by
        rw [sum_filter]
        apply sum_congr rfl
        intro g _
        simp [V,f,QuotientGroup.eq_one_iff,mul_ite]
      _ = _ := sum_subtype _ (by simp) _
  rw [tot,part,mul_one] at L
  simpa [Subgroup.index,Nat.card_eq_fintype_card] using L

#print axioms weighted_power_quotient
#print axioms weighted_subgroup
end
end Arxiv.«2211.10788».FifthTowerJoint
