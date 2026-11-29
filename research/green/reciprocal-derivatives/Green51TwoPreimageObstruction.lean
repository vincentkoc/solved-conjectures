import Green51DerivativeCharacterCounts
import Green51WalshMassParity

/-! # The character obstruction at exactly two inputs per derivative value -/

open scoped Pointwise

namespace Green51ReciprocalLabels

open Finset Green50Downsets Green51FibreGraphs
open scoped Classical
local notation "F" => ZMod 2
variable {W V : Type*} [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

theorem twice_impossible {f : W→V} (good : coversDerivatives f) (four : 4∣Fintype.card V) :
    Fintype.card W≠2*Fintype.card V := by
  classical
  intro eq
  letI : Finite (Module.Dual F V) := Finite.of_injective (fun l : Module.Dual F V => (l : V→F)) DFunLike.coe_injective
  letI : Fintype (Module.Dual F V) := Fintype.ofFinite _
  let R := (univ : Finset (Module.Dual F V)).erase 0
  have count := dual_count (V:=V)
  have pos := Fintype.card_pos (α:=V)
  have many : 1<(univ : Finset (Module.Dual F V)).card := by rw [card_univ,count]; omega
  obtain ⟨l,_,nl⟩ := exists_mem_ne many (0 : Module.Dual F V)
  let s := mass f l
  have sq : s^2=(Fintype.card W:ℤ) := mass_square good eq nl
  have signs (x : Module.Dual F V) (hx : x∈R) : mass f x=s ∨ mass f x= -s := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    exact (mass_square good eq (mem_erase.mp hx).1).trans sq.symm
  obtain ⟨t,par,sum⟩ := signed_count R (mass f) s signs
  have howmany : R.card+1=Fintype.card V :=
    (card_erase_add_one (mem_univ (0 : Module.Dual F V))).trans ((card_univ).trans count)
  have odd : Odd t := by rw [Int.odd_iff]; omega
  have all := sum_erase_add (univ : Finset (Module.Dual F V)) (mass f) (mem_univ 0)
  change (∑ l∈R, mass f l)+mass f 0=∑ l : Module.Dual F V, mass f l at all
  rw [sum,mass_zero,total_mass] at all
  have weq : (Fintype.card W:ℤ)=2*(Fintype.card V:ℤ) := by exact_mod_cast eq
  exact no_odd_multiplier (q:=(Fintype.card V:ℤ)) (z:=((univ.filter (fun x : W => f x=0)).card:ℤ)-2)
    (by exact_mod_cast pos) (by exact_mod_cast four) (sq.trans weq) odd (by rw [mul_sub]; omega)

theorem positive_cube_lower {n k : ℕ} (hn : 2≤n) (hk : 0<k) {f : Cube k→Cube n} (good : coversDerivatives f) : n+2≤k := by
  have a : Fintype.card (Cube k)=2^k := by simp [Cube]
  have b : Fintype.card (Cube n)=2^n := by simp [Cube]
  have four : 4∣Fintype.card (Cube n) := by rw [b]; exact pow_dvd_pow 2 hn
  have card := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
  obtain ⟨w,_,nw⟩ := exists_mem_ne (s:=(univ : Finset (Cube k))) (by rw [card_univ]; omega) (0:Cube k)
  have lower := domain_lower good nw
  have ne := twice_impossible good four
  rw [a,b] at lower ne
  by_contra! bad
  have up := Nat.pow_le_pow_right (by decide : 0<2) (show k≤n+1 by omega)
  rw [pow_succ] at up
  omega

theorem cube_lower {n k : ℕ} (hn : 2≤n) {f : Cube k→Cube n} (good : Complete f) : n+2≤k := by
  have card := Fintype.card_le_of_surjective f good.1
  simp only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] at card
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp card
  exact positive_cube_lower hn (by omega) good.2

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.twice_impossible
#print axioms Green51ReciprocalLabels.positive_cube_lower
#print axioms Green51ReciprocalLabels.cube_lower
