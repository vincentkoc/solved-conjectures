import Erdos722CommonLineRealization

/-! # Binary characters and an exact count of the attainable local hyperplanes -/
namespace Erdos722.IndexTwoMotions
open Finset FourPoint LatinFillings
noncomputable section

def dot (c x : Fibre) : ZMod 2 := c.1*x.1+c.2*x.2

def form {I : Type*} [Fintype I] (m : I → Fibre) : (I → Fibre) →+ ZMod 2 where
  toFun x := ∑ i,dot (m i) (x i)
  map_zero' := by simp [dot]
  map_add' x y := by simp [dot,mul_add,Finset.sum_add_distrib];abel

variable {I : Type*} [Fintype I] [DecidableEq I]

def axisHom (j : I) : Fibre →+ (I → Fibre) where
  toFun := Pi.single (M:=fun _ : I => Fibre) j
  map_zero' := by simp
  map_add' := by intro a b;rw [Pi.single_add]

theorem form_single (m : I → Fibre) (j : I) (x : Fibre) : form m (Pi.single j x)=dot (m j) x := by
  change ∑ i,dot (m i) (Pi.single (M:=fun _ : I => Fibre) j x i)=_
  rw [sum_eq_single j]
  · simp
  · intro k _ ne
    simp [Pi.single,Function.update_of_ne ne,dot]
  · simp

private theorem unary (L : Fibre →+ ZMod 2) (x : Fibre) :
    L x=dot (L (1,0),L (0,1)) x := by
  have cases := (by decide +kernel : ∀ x : Fibre,x=0 ∨ x=(1,0) ∨ x=(0,1) ∨ x=(1,1)) x
  rcases cases with rfl|rfl|rfl|rfl
  · simp [dot]
  · simp [dot]
  · simp [dot]
  · simpa only [show ((1,0):Fibre)+(0,1)=(1,1) by decide,dot,mul_one] using L.map_add (1,0) (0,1)

def mask (χ : (I → Fibre) →+ ZMod 2) (j : I) : Fibre :=
  (χ (Pi.single j (1,0)),χ (Pi.single j (0,1)))

theorem form_mask (χ : (I → Fibre) →+ ZMod 2) : form (mask χ)=χ := by
  apply AddMonoidHom.ext
  intro x
  have decomp : ∑ j,Pi.single (M:=fun _ : I => Fibre) j (x j)=x := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Pi.single,Function.update_of_ne ne.symm]
    · simp
  change (∑ j,dot (mask χ j) (x j))=χ x
  conv_rhs => rw [←decomp,map_sum]
  exact sum_congr rfl (fun j _ => (unary (χ.comp (axisHom j)) (x j)).symm)

theorem mask_form (m : I → Fibre) : mask (form m)=m := by
  funext j
  simp only [mask,form_single,dot,mul_one,mul_zero,add_zero,zero_add,Prod.mk.eta]

def Simple {J : Type*} (m : J → Fibre) := ∃ w : Fibre,w≠0 ∧ ∀ j,dot (m j) w=0

instance {J : Type*} [Fintype J] (m : J → Fibre) : Decidable (Simple m) := by unfold Simple;infer_instance

theorem mask_realizable (m : Word) (active : m≠0) :
    (∃ q : Quasigroup,∀ u,Period q u ↔ form m u=0) ↔ Simple m := by
  constructor
  · rintro ⟨q,cut⟩
    have acts : ∃ u,form m u≠0 := by
      by_contra! zero
      apply active
      rw [←mask_form m]
      funext j
      simp [mask,zero]
    obtain ⟨w,nz,zero⟩ := common_line acts cut
    exact ⟨w,nz,fun j => (form_single m j w).symm.trans (zero j)⟩
  · rintro ⟨w,nz,zeros⟩
    exact realize_character nz _ fun j => (form_single m j w).trans (zeros j)

/-- Of the 63 nonzero binary characters on the three four-valued inputs,
precisely 21 define a Latin cube's common period subgroup. -/
theorem local_mask_count : ((univ : Finset Word).filter (fun m => m≠0 ∧ Simple m)).card=21 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 12000000 in
  decide +kernel

#print axioms form_mask
#print axioms mask_form
#print axioms mask_realizable
#print axioms local_mask_count
end
end Erdos722.IndexTwoMotions
