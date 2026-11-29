import Green50Sharp

/-! # A short displacement into any chosen affine coset -/

open scoped Pointwise

open Finset Green50Downsets Green50Sharp Module
open scoped Classical Pointwise
namespace Green51AffinePopularity

theorem shifted_support {n : ℕ} (x : Cube n) :
    supp ((fun _ : Fin n => (1:ZMod 2))+x) = (supp x)ᶜ := by
  ext i
  simp only [supp,mem_compl,mem_filter,mem_univ,true_and,not_not,Pi.add_apply]
  exact (show ∀ u:ZMod 2,1+u≠0 ↔ u=0 by decide) (x i)

theorem affine_close {n : ℕ} (S : AffineSubspace (ZMod 2) (Cube n)) (live : (S:Set (Cube n)).Nonempty)
    (v : Cube n) : ∃ z∈S,(supp (v+z)).card+finrank (ZMod 2) S.direction ≤ n := by
  obtain ⟨y,hy⟩ := live
  let ones : Cube n := fun _ => 1
  obtain ⟨x,hx,dim⟩ := max_weight S.direction (ones+v+y)
  obtain ⟨w,hw,rfl⟩ := hx
  refine ⟨w+y,by simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hw hy,?_⟩
  change _≤(supp (ones+v+y+w)).card at dim
  rw [show ones+v+y+w=ones+(v+(w+y)) from by ac_rfl,shifted_support,card_compl,Fintype.card_fin] at dim
  have small : (supp (v+(w+y))).card ≤ n := by simpa using card_le_univ (supp (v+(w+y)))
  exact (Nat.add_le_add_left dim _).trans (show (supp (v+(w+y))).card+(n-(supp (v+(w+y))).card) ≤ n by omega)

end Green51AffinePopularity

#print axioms Green51AffinePopularity.shifted_support
#print axioms Green51AffinePopularity.affine_close
