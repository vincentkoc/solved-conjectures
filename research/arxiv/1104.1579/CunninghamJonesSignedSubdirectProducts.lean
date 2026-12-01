import Mathlib.GroupTheory.Commutator.Finite
import Mathlib.GroupTheory.Abelianization.Defs

/-! A subdirect product is full if its independent sign characters
isolate an odd element in every factor, and the even elements of each
factor are commutators up to products. -/
namespace CunninghamChain.QuinticBanks
open Finset Subgroup
open scoped commutatorElement
variable {ι G : Type*} {H : ι → Type*} [Group G] [∀ i,Group (H i)]

structure SignData (K : Type*) [Group K] (χ : K →* ℤˣ) : Prop where
  even_le : χ.ker≤commutator K
  normal_top : ∀ N : Subgroup K,N.Normal → (∃ x∈N,χ x≠1) → N=⊤

theorem commutator_tuple {κ : Type*} [Finite κ] {K : κ → Type*} [∀ i,Group (K i)] (v : ∀ i,K i)
    (each : ∀ i,v i∈commutator (K i)) : v∈commutator (∀ i,K i) := by
  have eq := Subgroup.commutator_pi_pi_of_finite (fun i => (⊤ : Subgroup (K i))) (fun i => (⊤ : Subgroup (K i)))
  rw [Subgroup.pi_top] at eq
  rw [commutator_def,eq]
  exact fun j _ => each j

theorem lift_even_tuple {K : Type*} [Group K] (p : G →* K) (surj : Function.Surjective p)
    (x : G) (even : p x∈commutator K) : ∃ a∈commutator G,p a=p x := by
  have h := map_commutator_eq G p
  rw [MonoidHom.range_eq_top.mpr surj] at h
  exact (h.symm ▸ even : p x∈(commutator G).map p)

theorem full_sign_bank [DecidableEq ι] (f : ∀ i,G →* H i) (χ : ∀ i,H i →* ℤˣ)
    (data : ∀ i,SignData (H i) (χ i)) (onto : ∀ i,Function.Surjective (f i))
    (witness : ∀ i,∃ w : G,χ i (f i w)≠1 ∧ ∀ j,j≠i → χ j (f j w)=1)
    (S : Finset ι) : Function.Surjective (MonoidHom.pi fun i : S => f i.val) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro y
    exact ⟨1,funext fun j => False.elim (Finset.notMem_empty _ j.property)⟩
  | insert i S out ih =>
    let p := MonoidHom.pi (fun j : S => f j.val)
    obtain ⟨w,odd,others⟩ := witness i
    have ev : p w∈commutator ((j : S) → H j.val) :=
      commutator_tuple _ (fun j => (data j).even_le (others j (fun eq => out (eq ▸ j.property))))
    obtain ⟨a,inside,same⟩ := lift_even_tuple p ih w ev
    let N := p.ker.map (f i)
    have normal : N.Normal := Subgroup.Normal.map inferInstance _ (onto i)
    have old : w*a⁻¹∈p.ker := by simp [MonoidHom.mem_ker,←same]
    have trivial : χ i (f i a)=1 := Abelianization.commutator_subset_ker ((χ i).comp (f i)) inside
    have full : N=⊤ := (data i).normal_top N normal
      ⟨_,⟨_,old,rfl⟩,by simpa only [map_mul,map_inv,trivial,inv_one,mul_one] using odd⟩
    intro v
    let inc (j : S) : ↥(insert i S) := ⟨j.val,mem_insert_of_mem j.property⟩
    obtain ⟨b,hb⟩ := ih (fun j => v (inc j))
    let vi := v ⟨i,mem_insert_self ..⟩
    have m : vi*(f i b)⁻¹∈N := full ▸ Subgroup.mem_top _
    obtain ⟨c,hc,cf⟩ := m
    refine ⟨c*b,funext fun j => ?_⟩
    change f j.val (c*b)=v j
    rw [map_mul]
    rcases mem_insert.mp j.property with eq|inS
    · obtain ⟨j,hj⟩ := j
      dsimp at eq ⊢
      subst j
      rw [cf]
      simp [vi]
    · have fixed := congrFun (show p c=1 from hc) ⟨j.val,inS⟩
      change f j.val c=1 at fixed
      rw [fixed,one_mul]
      exact congrFun hb ⟨j.val,inS⟩

#print axioms full_sign_bank
end CunninghamChain.QuinticBanks
