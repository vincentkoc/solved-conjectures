import Erdos722ConstantSurvivingMotions

/-! # Two independent colours on two arbitrary direction subspaces -/
namespace Erdos722.DiagonalPeriods

open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def pairedSlope (c e : Fibre) (U V : Submodule (ZMod 2) (Cube d)) :=
  (slopeRestriction c U).prod (slopeRestriction e V)

theorem probe_slope (c w : Fibre) (f : Module.Dual (ZMod 2) (Cube d)) (x : Cube d) :
    slope c (probe f w) x = f x * dot c w := by
  change dot c (MaximalMotions.interpolate (probe f w) x)+dot c (MaximalMotions.interpolate (probe f w) 0)=_
  rw [interpolate_probe,interpolate_probe,map_zero,zero_smul]
  rcases (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) (f x) with z|z <;> simp [z,dot]

theorem paired_onto {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e)
    (U V : Submodule (ZMod 2) (Cube d)) : Function.Surjective (pairedSlope c e U V) := by
  obtain ⟨a,b,ca,ea,cb,eb⟩ := (show ∀ i j : Fibre,i≠0 → j≠0 → i≠j →
    ∃ a b : Fibre,dot i a=1 ∧ dot j a=0 ∧ dot i b=0 ∧ dot j b=1 by decide +kernel) c e hc he ne
  rintro ⟨h,k⟩
  obtain ⟨f,extf⟩ := h.exists_extend
  obtain ⟨g,extg⟩ := k.exists_extend
  refine ⟨probe f a+probe g b,Prod.ext ?_ ?_⟩
  · ext x
    change slopeRestriction c U (_+_) x=h x
    rw [map_add]
    change slope c (probe f a) x+slope c (probe g b) x=h x
    simpa [probe_slope,ca,cb] using (show f x=h x from LinearMap.congr_fun extf x)
  · ext x
    change slopeRestriction e V (_+_) x=k x
    rw [map_add]
    change slope e (probe f a) x+slope e (probe g b) x=k x
    simpa [probe_slope,ea,eb] using (show g x=k x from LinearMap.congr_fun extg x)

theorem paired_kernel (g : Gauge d) (c e : Fibre) (U V : Submodule (ZMod 2) (Cube d)) (v : Datum d) :
    v∈(pairedSlope c e U V).ker ↔ pointMap g v∈slopeGroup g c U ⊓ slopeGroup g e V := by
  rw [Subgroup.mem_inf,field_mem_slope,field_mem_slope,←restriction_ker,←restriction_ker]
  exact Prod.ext_iff

theorem paired_index {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e)
    (U V : Submodule (ZMod 2) (Cube d)) :
    (pairedSlope c e U V).toAddMonoidHom.ker.index =
      2^(Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) V) := by
  have dual_card (W : Submodule (ZMod 2) (Cube d)) : Nat.card (Module.Dual (ZMod 2) W)=2^Module.finrank (ZMod 2) W := by
    rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Subspace.dual_finrank_eq]
    simp
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (paired_onto hc he ne U V),
    Nat.card_congr (AddSubgroup.topEquiv (G:=Module.Dual (ZMod 2) U × Module.Dual (ZMod 2) V)).toEquiv,Nat.card_prod,
    dual_card,dual_card,pow_add]

theorem paired_lower (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (b : AllFillings d)
    {c e : Fibre} (hc : c≠0) (he : e≠0) (ne : c≠e) (U V : Submodule (ZMod 2) (Cube d))
    (hit : automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=
      slopeGroup g c U ⊓ slopeGroup g e V) :
    Module.finrank (ZMod 2) U + Module.finrank (ZMod 2) V ≤ 2*(changed (cosets g u) b).card := by
  have eq : survivors hd g b=(pairedSlope c e U V).toAddMonoidHom.ker := by
    ext v
    change pointMap g v∈automorphisms (design d hd b) ↔ v∈(pairedSlope c e U V).ker
    rw [paired_kernel g,←hit,Subgroup.mem_inf,and_iff_right ((centre_points hd g u _).mpr ⟨v,rfl⟩)]
  have index := survivor_index hd g u b (fun w => by
    rw [eq]
    exact (paired_kernel g c e U V _).mpr ⟨(field_mem_slope ..).mpr (flat_const c U w),
      (field_mem_slope ..).mpr (flat_const e V w)⟩)
  rw [eq,paired_index hc he ne,show 4=2^2 by decide,←pow_mul] at index
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp index

#print axioms paired_onto
#print axioms paired_index
#print axioms paired_lower
end
end Erdos722.DiagonalPeriods
