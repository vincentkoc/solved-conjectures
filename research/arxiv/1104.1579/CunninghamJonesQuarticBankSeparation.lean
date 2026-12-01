import CunninghamJonesQuarticBankAtoms
import CunninghamJonesMixedBankSeparability

/-! The three roots of each scaled cubic stay separate from those at other shifts. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem no_root_mod_eleven : ∀ s x : ZMod 11, s≠0 →
    x^3+3708*s*x^2+5849088*s^2*x+3204448256*s^3≠0 := by decide +kernel

theorem base_irreducible (H k : ℕ) : Irreducible (baseAtom ℚ (shiftScale H k)) := by
  let s := shiftScale H k
  have sh := base_shape ℚ s
  apply (sh.1.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro x root
  have ev := (mem_roots sh.1.ne_zero).mp root
  have alg : aeval x (baseAtom ℤ s)=0 := by
    rw [aeval_def,eval₂_eq_eval_map,base_map]
    exact ev
  obtain ⟨y,hy,_⟩ := exists_integer_of_is_root_of_monic (base_shape ℤ s).1 alg
  rw [hy,aeval_def,eval₂_at_apply] at alg
  change (((baseAtom ℤ s).eval y:ℤ):ℚ)=0 at alg
  have eq : (baseAtom ℤ s).eval y=0 := by exact_mod_cast alg
  have sn : (s:ZMod 11)≠0 := by
    change ((4^(H-k):ℕ):ZMod 11)≠0
    push_cast
    exact pow_ne_zero _ (by decide)
  apply no_root_mod_eleven _ _ sn
  simpa [baseAtom,_root_.map_ofNat] using congrArg (Int.castRingHom (ZMod 11)) eq

theorem base_zero (H k : ℕ) : (baseAtom ℚ (shiftScale H k)).eval 0≠0 := by
  simp [baseAtom,shiftScale]

theorem base_coprime {H i j : ℕ} (hi : i≤H) (hj : j≤H) (ne : i≠j) :
    IsCoprime (baseAtom ℚ (shiftScale H i)) (baseAtom ℚ (shiftScale H j)) := by
  rcases (base_irreducible H i).isCoprime_or_dvd _ with yes|dvd
  · exact yes
  have eq := eq_of_monic_of_associated (base_shape ℚ _).1 (base_shape ℚ _).1
    (associated_of_dvd_dvd dvd ((base_irreducible H i).dvd_symm (base_irreducible H j) dvd))
  have cf := congrArg (fun p : ℚ[X] => p.eval 0) eq
  have power : (shiftScale H i)^3=(shiftScale H j)^3 := by simpa [baseAtom] using cf
  have sc := Nat.pow_left_injective (by decide : 3≠0) power
  have exp : H-i=H-j := Nat.pow_right_injective (by decide : 2≤4) sc
  omega

theorem bank_nonsquare (H : ℕ) {S : Finset ℕ} (ne : S.Nonempty) (inside : ∀ k∈S,k≤H) :
    ¬IsSquare (bank ℤ H S) := by
  let p := ∏ k∈S,baseAtom ℚ (shiftScale H k)
  have sep : p.Separable := separable_prod'
    (fun i hi j hj diff => base_coprime (inside i hi) (inside j hj) diff)
    (fun k _ => (base_irreducible H k).separable)
  have nz : p.eval 0≠0 := by
    dsimp [p];rw [eval_prod];exact prod_ne_zero_iff.mpr (fun k _ => base_zero H k)
  have shape : p.comp (X^2)=bank ℚ H S := by
    change compRingHom (X^2) (∏ k∈S,baseAtom ℚ (shiftScale H k))=_
    rw [map_prod];rfl
  have sp := shape ▸ JonesMixedShiftFields.separable_at_square sep nz
  rintro ⟨q,eq⟩
  let f := Int.castRingHom ℚ
  have h := congrArg (Polynomial.map f) eq
  rw [bank_map,Polynomial.map_mul] at h
  have unit := isUnit_of_self_mul_dvd_separable sp (dvd_of_eq h.symm)
  have small := natDegree_eq_zero_of_isUnit unit
  have deg := (bank_shape ℚ H S).2
  rw [h] at deg
  have upper := natDegree_mul_le (p:=q.map f) (q:=q.map f)
  have pos := card_pos.mpr ne
  omega

#print axioms base_irreducible
#print axioms bank_nonsquare
end
end CunninghamChain.JonesQuarticBanks
