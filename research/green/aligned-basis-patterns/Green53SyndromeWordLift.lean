import Green53BalancedColumnSlices

/-! # Relative central-slab counts in each parity fibre -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset Green53Threshold
open scoped Classical
variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

noncomputable def fibre (Q : (J → F) →ₗ[F] V) (a : V) : Finset (J → F) :=
  univ.filter fun x => Q x=a

theorem fibre_size (Q : (J → F) →ₗ[F] V) (surj : Function.Surjective Q) (a : V) :
    (fibre Q a).card = 2 ^ (Fintype.card J - Module.finrank F V) := by
  classical
  obtain ⟨z,rfl⟩ := surj a
  let E : Q.ker ≃ fibre Q (Q z) := {
    toFun := fun u => ⟨z+u.val,mem_filter.mpr ⟨mem_univ _,by
      rw [map_add,LinearMap.mem_ker.mp u.property,add_zero]⟩⟩
    invFun := fun x => ⟨x.val-z,by rw [LinearMap.mem_ker,map_sub,(mem_filter.mp x.property).2,sub_self]⟩
    left_inv := fun u => by apply Subtype.ext; change z+u.val-z=u.val; abel
    right_inv := fun x => by apply Subtype.ext; change z+(x.val-z)=x.val; abel }
  have dim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_fintype_fun_eq_card] at dim
  calc
    _ = Fintype.card Q.ker := by rw [Fintype.card_congr E,Fintype.card_coe]
    _ = 2^(Module.finrank F Q.ker) := by
      simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=F) (V:=Q.ker))
    _ = _ := by congr 1; omega

theorem fibre_central {m : ℕ} (Q : (J → F) →ₗ[F] V) (surj : Function.Surjective Q)
    (a : V) (c : Fin m → J → F) :
    (fibre Q a).card ≤ (Fintype.card J+1)^(2^m)*
      ((fibre Q a) ∩ slab c (m+Module.finrank F V)).card := by
  classical
  obtain ⟨z,rfl⟩ := surj a
  obtain ⟨T,piv,sec⟩ := slice_section Q
  let I := {j // j∉T}
  let d : Fin m → I → F := fun i j => c i j.val
  choose lift hit keep using sec z
  have inject : Function.Injective lift := by
    intro u v eq; funext j
    exact (keep u j).symm.trans ((congrFun eq j.val).trans (keep v j))
  have lands : (slab d m : Set (I → F)).MapsTo lift ((fibre Q (Q z) ∩ slab c (m+Module.finrank F V) : Finset (J → F)) : Set (J → F)) := by
    intro u hu
    refine mem_inter.mpr ⟨(show lift u∈fibre Q (Q z) from mem_filter.mpr ⟨mem_univ _,hit u⟩),?_⟩
    have uq : (fun j : I => lift u j.val)=u := funext (keep u)
    have s := fill_slab T c (lift u) (by
      change (fun j : I => lift u j.val) ∈ slab d m
      rw [uq]; exact hu)
    refine mem_filter.mpr ⟨mem_univ _,fun i => ((mem_filter.mp s).2 i).trans ?_⟩
    exact_mod_cast Nat.add_le_add_left piv m
  have low := balanced_words d
  have ci : Fintype.card I = Fintype.card J - T.card := by
    simpa [I] using (Fintype.card_subtype_compl (fun j : J => j∈T))
  have high : Fintype.card I ≤ Fintype.card J := Fintype.card_subtype_le _
  calc
    _ ≤ 2^Fintype.card I := by
      rw [fibre_size Q surj,ci]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left piv _)
    _ ≤ _ := low.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right high 1) _)
      (card_le_card_of_injOn lift lands inject.injOn))
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.fibre
#print axioms Green53AlignedBallPatterns.fibre_size
#print axioms Green53AlignedBallPatterns.fibre_central
