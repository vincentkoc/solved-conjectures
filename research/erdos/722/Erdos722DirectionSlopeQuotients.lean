import Erdos722AffinePlaneColourConditions

/-! # Quotient of the maximal point group by the prescribed slope equations -/
namespace Erdos722.SlopeEdits
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def slopeRestriction (c : Fibre) (U : Submodule (ZMod 2) (Cube d)) :
    Datum d →ₗ[ZMod 2] Module.Dual (ZMod 2) U where
  toFun v := (slope c v).comp U.subtype
  map_add' v w := by
    ext x
    change dotHom c (evalAt x (v+w))+dotHom c (evalAt 0 (v+w))=
      (dotHom c (evalAt x v)+dotHom c (evalAt 0 v))+(dotHom c (evalAt x w)+dotHom c (evalAt 0 w))
    simp only [map_add]
    abel
  map_smul' a v := by
    rcases (show ∀ b : ZMod 2,b=0 ∨ b=1 by decide) a with rfl|rfl
    · ext x
      simp [slope,evalAt,MaximalMotions.interpolate,dot]
    · simp

theorem restriction_onto_dual {c : Fibre} (hc : c≠0) (U : Submodule (ZMod 2) (Cube d)) :
    Function.Surjective (slopeRestriction c U) := by
  intro h
  obtain ⟨f,ext⟩ := h.exists_extend
  obtain ⟨w,hw⟩ := (show ∀ c : Fibre,c≠0 → ∃ w : Fibre,dot c w=1 by decide) c hc
  refine ⟨probe f w,?_⟩
  ext x
  change dot c (MaximalMotions.interpolate (probe f w) x)+dot c (MaximalMotions.interpolate (probe f w) 0)=h x
  rw [interpolate_probe,interpolate_probe,map_zero,zero_smul,show dot c 0=0 by simp [dot],add_zero]
  have eq : f x=h x := LinearMap.congr_fun ext x
  rcases (show ∀ b : ZMod 2,b=0 ∨ b=1 by decide) (f x) with z|z <;> simp [z,←eq,hw,show dot c 0=0 by simp [dot]]

theorem restriction_ker (c : Fibre) (U : Submodule (ZMod 2) (Cube d)) (v : Datum d) :
    v∈(slopeRestriction c U).ker ↔ Flat c U v := by
  rw [flat_iff]
  constructor
  · intro h x hx
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp h) (⟨x,hx⟩ : U)
  · intro h
    apply LinearMap.mem_ker.mpr
    ext x
    exact h x.prop

theorem slope_order {c : Fibre} (hc : c≠0) (g : Gauge d) (U : Submodule (ZMod 2) (Cube d)) :
    Nat.card (slopeGroup g c U)=2^(2*(d+1)-Module.finrank (ZMod 2) U) := by
  let L := slopeRestriction c U
  let F (v : L.ker) : slopeGroup g c U := ⟨pointMap g v.val,(field_mem_slope ..).mpr ((restriction_ker ..).mp v.prop)⟩
  have inj : Function.Injective F := fun _ _ h => Subtype.ext (pointMap_injective g (congrArg Subtype.val h))
  have sur : Function.Surjective F := by
    rintro ⟨p,v,ok,rfl⟩
    exact ⟨⟨v,(restriction_ker ..).mpr ok⟩,rfl⟩
  rw [←Nat.card_congr (Equiv.ofBijective F ⟨inj,sur⟩),Module.natCard_eq_pow_finrank (K:=ZMod 2)]
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (restriction_onto_dual hc U),finrank_top,Subspace.dual_finrank_eq] at dim
  have domain : Module.finrank (ZMod 2) (Datum d)=2*(d+1) := by
    simp [Datum,Fibre,Module.finrank_pi_fintype,Module.finrank_prod,Nat.mul_comm]
  rw [domain] at dim
  rw [show Module.finrank (ZMod 2) L.ker=2*(d+1)-Module.finrank (ZMod 2) U by omega]
  simp

theorem group_inclusion {c : Fibre} (hc : c≠0) (g : Gauge d) (U V : Submodule (ZMod 2) (Cube d)) :
    slopeGroup g c V≤slopeGroup g c U ↔ U≤V := by
  constructor
  · intro sub
    by_contra fail
    obtain ⟨f,w,zero,bad⟩ := separates hc fail
    apply bad
    apply (field_mem_slope ..).mp
    apply sub
    apply (field_mem_slope ..).mpr
    intro x hx
    rw [interpolate_probe,interpolate_probe,zero x hx,map_zero]
  · rintro sub p ⟨v,ok,rfl⟩
    exact ⟨v,fun x hx => ok x (sub hx),rfl⟩

theorem group_index (hd : 3≤d) {c : Fibre} (hc : c≠0) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (U : Submodule (ZMod 2) (Cube d)) :
    (slopeGroup g c U).relIndex (automorphisms (design d hd (cosets g u)))=2^Module.finrank (ZMod 2) U := by
  let G := automorphisms (design d hd (cosets g u))
  let K := slopeGroup g c U
  have sub : K≤G := by rintro p ⟨v,_,rfl⟩; exact (centre_points hd g u _).mpr ⟨v,rfl⟩
  have order := (K.subgroupOf G).index_mul_card
  change K.relIndex G*Nat.card (K.subgroupOf G)=Nat.card G at order
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe sub).toEquiv, slope_order hc g U,coset_group_order hd g u] at order
  have dim : Module.finrank (ZMod 2) U≤d := by simpa [Cube] using U.finrank_le
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0<2^(2*(d+1)-Module.finrank (ZMod 2) U))
  rw [order,←pow_add,show Module.finrank (ZMod 2) U+(2*(d+1)-Module.finrank (ZMod 2) U)=2*(d+1) by omega,pow_mul]
  rfl

theorem different_colours {c e : Fibre} (ne : c≠e) (hc : c≠0) (g : Gauge d)
    {U V : Submodule (ZMod 2) (Cube d)} (nontrivial : U≠⊥) :
    ¬slopeGroup g e V ≤ slopeGroup g c U := by
  have not_le : ¬U ≤ (⊥ : Submodule (ZMod 2) (Cube d)) := fun h => nontrivial (le_antisymm h bot_le)
  obtain ⟨x,hx,nonzero⟩ := Set.not_subset.mp not_le
  obtain ⟨f,nz,_⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nonzero inferInstance
  obtain ⟨w,on,off⟩ := (show ∀ k l : Fibre,k≠l → k≠0 → ∃ w : Fibre,dot k w=1 ∧ dot l w=0 by decide) c e ne hc
  have good : Flat e V (probe f w) := by
    intro y _
    rw [interpolate_probe,interpolate_probe,map_zero,zero_smul]
    have h := (show ∀ k z : Fibre,dot k z=0 → ∀ a : ZMod 2,dot k (a • z)=0 by decide) e w off (f y)
    simpa only [show dot e 0=0 by simp [dot]] using h
  intro inc
  have bad := (field_mem_slope g c U _).mp (inc ((field_mem_slope g e V _).mpr good)) x hx
  have one := (show ∀ b : ZMod 2,b≠0 → b=1 by decide) _ nz
  rw [interpolate_probe,interpolate_probe,one,map_zero,one_smul,zero_smul,on] at bad
  simp [dot] at bad

#print axioms group_index
#print axioms different_colours
#print axioms restriction_onto_dual
#print axioms slope_order
#print axioms group_inclusion
end
end Erdos722.SlopeEdits
