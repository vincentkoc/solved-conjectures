import Erdos722GlobalGaugeCosets
import Erdos722MaximalPointGroupGauge
import Erdos722GaugeCosetRecovery

/-! # Classification of maximal point groups by their normalized gauge and offsets -/
namespace Erdos722.MaximalMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev NormalGauge (d : ℕ) := {g : Gauge d // ∀ v, g 0 v=v}
abbrev MaxFilling (d : ℕ) (hd : 3≤d) :=
  {a : AllFillings d // Nat.card (automorphisms (design d hd a))=4^(d+1)}

private def paramMotion (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    shifts (cubeRule d) ≃ motionGroup hd (cosets g u) where
  toFun t := ⟨fun x => g x (t.val x),(mem_motionGroup ..).mpr ((coset_motions ..).mpr ⟨_,t.prop,fun _ => rfl⟩)⟩
  invFun t := ⟨fun x => (g x).symm (t.val x),by
    obtain ⟨l,hl,eq⟩ := (coset_motions ..).mp ((mem_motionGroup ..).mp t.prop)
    exact (show l=(fun x => (g x).symm (t.val x)) from funext fun x => ((g x).symm_apply_eq.mpr (eq x)).symm) ▸ hl⟩
  left_inv t := Subtype.ext (funext fun x => (g x).symm_apply_apply _)
  right_inv t := Subtype.ext (funext fun x => (g x).apply_symm_apply _)

theorem coset_group_order (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) :
    Nat.card (automorphisms (design d hd (cosets g u)))=4^(d+1) := by
  rw [←motion_group_order,←Nat.card_congr (paramMotion hd g u),shifts_card,cube_checks_card]
  rw [←Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]

private theorem params_injective (hd : 3≤d) :
    Function.Injective (fun p : NormalGauge d × BlockOffsets (cubeRule d) => cosets p.1.val p.2) := by
  rintro ⟨⟨g,hg⟩,u⟩ ⟨⟨h,hh⟩,v⟩ eq
  change cosets g u=cosets h v at eq
  have shared := fun t => ((coset_motions g u (pathArray d hd) t).symm.trans
    (eq ▸ coset_motions h v (pathArray d hd) t)).mp
  have gauges := normalized_gauges_unique (by omega : 2≤d) hg hh shared
  subst h
  have offsets : u=v := by
    funext B
    obtain ⟨w,hw⟩ := accepted_exists (cosets g u B)
    exact ((accepts_coset g u B w).mp hw).symm.trans ((accepts_coset g v B w).mp (eq ▸ hw))
  subst v
  rfl

/-- Normalized site gauges and unrestricted offsets parameterize all largest groups exactly once. -/
def maximalParameters (hd : 3≤d) : NormalGauge d × BlockOffsets (cubeRule d) ≃ MaxFilling d hd := by
  let f (p : NormalGauge d × BlockOffsets (cubeRule d)) : MaxFilling d hd :=
    ⟨cosets p.1.val p.2,coset_group_order hd p.1.val p.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q eq
    exact params_injective hd (congrArg Subtype.val eq)
  · rintro ⟨a,ha⟩
    obtain ⟨g,g0,all⟩ := maximal_group_gauge hd a ha
    obtain ⟨u,eq⟩ := filling_from_gauge (pathArray d hd) a g fun t => (all t).mpr
    exact ⟨(⟨g,g0⟩,u),Subtype.ext eq.symm⟩

#print axioms coset_group_order
#print axioms maximalParameters
end
end Erdos722.MaximalMotions
