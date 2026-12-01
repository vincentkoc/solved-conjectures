import Mathlib

/-! Isolation of a three-cycle on one coordinate in a normal subgroup of a quartic bank. -/
namespace CunninghamChain.JonesQuarticBanks
open Finset Equiv.Perm
open scoped Classical
noncomputable section

abbrev Four := Equiv.Perm (Fin 4)

theorem card_four_letters : Nat.card Four=24 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin];decide

theorem card_even_letters : Nat.card (alternatingGroup (Fin 4))=12 := by
  have h := two_mul_nat_card_alternatingGroup (α:=Fin 4)
  rw [card_four_letters] at h
  omega

set_option maxRecDepth 50000 in
theorem three_cycle_of_pow : ∀ x : Four, x^3=1 → x≠1 → x.support.card=3 := by decide +kernel

private theorem missing_three (n : ℕ) : ¬3^(n+1)∣24^n := by
  rw [show (24:ℕ)=3*8 by decide,mul_pow,pow_succ]
  intro h
  have dvd := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<3) n) h
  exact (by decide : ¬3∣8) (Nat.prime_three.dvd_of_dvd_pow dvd)

variable {ι G : Type*} [Fintype ι] [Group G] [Finite G]
variable (f : G →* (ι → Four)) (N : Subgroup G)

def otherCoordinates (i : ι) : N →* ({j : ι // j≠i} → Four) :=
  MonoidHom.pi (fun j => ((Pi.evalMonoidHom _ j.val).comp f).comp N.subtype)

theorem isolated_cycle (inj : Function.Injective f) (threes : 3^Fintype.card ι∣Nat.card N) (i : ι) :
    ∃ x : N, (f x.val i).IsThreeCycle ∧ ∀ j, j≠i → f x.val j=1 := by
  classical
  let h := otherCoordinates f N i
  let J := {j : ι // j≠i}
  have sz : Fintype.card J + 1=Fintype.card ι := by
    have c := Fintype.card_subtype_compl (fun j : ι => j=i)
    have n : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    simpa [J] using (show Fintype.card {j : ι // ¬j=i}+1=Fintype.card ι by simp [c];omega)
  have ambient : Nat.card (J → Four)=24^Fintype.card J := by
    simp only [Nat.card_pi,card_four_letters,prod_const,card_univ]
  have room : Nat.card h.range∣24^Fintype.card J := ambient ▸ Subgroup.card_subgroup_dvd_card h.range
  have card := h.ker.card_mul_index
  rw [Subgroup.index_ker] at card
  have div : 3∣Nat.card h.ker := by
    by_contra bad
    have cp := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr bad
    have all := (cp.pow_left (Fintype.card ι)).dvd_of_dvd_mul_left (card ▸ threes)
    exact missing_three _ (sz ▸ all.trans room)
  obtain ⟨v,ord⟩ := exists_prime_orderOf_dvd_card' (G:=h.ker) 3 div
  let x : N := v.val
  have rest (j : ι) (ne : j≠i) : f x.val j=1 := congrFun (MonoidHom.mem_ker.mp v.property) ⟨j,ne⟩
  have p : v^3=1 := ord ▸ pow_orderOf_eq_one v
  have pi : (f x.val i)^3=1 := by
    have eq := congrArg (fun z : h.ker => f z.val.val i) p
    simpa [x] using eq
  have nz : f x.val i≠1 := by
    intro eq
    have one : f x.val=1 := funext (fun j => by by_cases b : j=i;subst j;exact eq;exact rest j b)
    have vx : x.val=1 := inj (one.trans (map_one f).symm)
    have vo : v=1 := Subtype.ext (Subtype.ext vx)
    simp [vo] at ord
  exact ⟨x,card_support_eq_three_iff.mp (three_cycle_of_pow _ pi nz),rest⟩

#print axioms isolated_cycle
end
end CunninghamChain.JonesQuarticBanks
