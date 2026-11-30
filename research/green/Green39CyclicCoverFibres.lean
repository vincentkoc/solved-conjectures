import Green39TerminalQuotientCost
import Green39QuotientHitLaw

/-! # The unique subgroup of a specified order in a finite cyclic group -/

open Finset Green39QuotientHitLaw
open scoped Classical Pointwise

namespace Green39CyclicCoverFibres

variable {q d : ℕ} [NeZero q] [NeZero (q*d)]

def project : ZMod (q*d) →+ ZMod q :=
  (ZMod.castHom (dvd_mul_right q d) (ZMod q)).toAddMonoidHom

omit [NeZero q] [NeZero (q*d)] in
theorem onto : Function.Surjective (project (q:=q) (d:=d)) :=
  ZMod.castHom_surjective (dvd_mul_right q d)

theorem kernel_size (qp : 0 < q) : Nat.card (project (q:=q) (d:=d)).ker=d := by
  let f := project (q:=q) (d:=d)
  have eq := total f onto
  simp only [ZMod.card] at eq
  have size : (fibre f 0).card=d := Nat.eq_of_mul_eq_mul_left qp eq.symm
  have same : fibre f 0=(f.ker : Set (ZMod (q*d))).toFinset := by
    ext x
    simp [mem_fibre]
  simpa [same,Nat.card_eq_fintype_card] using size

theorem same_kernel (dp : 0 < d) (H : AddSubgroup (ZMod (q*d))) (size : Nat.card H=d) :
    H=(project (q:=q) (d:=d)).ker := by
  let f := project (q:=q) (d:=d)
  have sub : H ≤ f.ker := by
    intro x hx
    have kill : d • x=0 := by
      have z : Nat.card H • (⟨x,hx⟩ : H)=0 := card_nsmul_eq_zero'
      have on := congrArg Subtype.val z
      change Nat.card H • x=0 at on
      rwa [size] at on
    have cast : ((d*x.val:ℕ):ZMod (q*d))=0 := by simpa [nsmul_eq_mul] using kill
    have div : q*d ∣ d*x.val := (ZMod.natCast_eq_zero_iff ..).mp cast
    have div' : d*q ∣ d*x.val := (dvd_of_eq (Nat.mul_comm d q)).trans div
    have qx : q ∣ x.val := Nat.dvd_of_mul_dvd_mul_left dp div'
    change f x=0
    rw [←ZMod.natCast_zmod_val x]
    change ((ZMod.castHom (dvd_mul_right q d) (ZMod q)) ((x.val:ℕ):ZMod (q*d)))=0
    simpa only [map_natCast] using (ZMod.natCast_eq_zero_iff ..).mpr qx
  have eq : Nat.card H=Nat.card f.ker := size.trans (kernel_size (NeZero.pos q)).symm
  have cards : (H : Set (ZMod (q*d))).toFinset.card=(f.ker : Set (ZMod (q*d))).toFinset.card := by
    simpa [Nat.card_eq_fintype_card] using eq
  have fin : (H : Set (ZMod (q*d))).toFinset=(f.ker : Set (ZMod (q*d))).toFinset :=
    eq_of_subset_of_card_le (fun x hx => by simpa using sub (by simpa using hx)) cards.ge
  ext x
  simpa using Finset.ext_iff.mp fin x

#print axioms onto
#print axioms kernel_size
#print axioms same_kernel

end Green39CyclicCoverFibres
