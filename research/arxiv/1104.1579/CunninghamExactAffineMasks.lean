import CunninghamAffineParameterMask
import FormalConjectures.Paper.PrimeTuples
import Mathlib.NumberTheory.Primorial

/-! A finite exact prime/composite pattern under the upstream prime-tuples
conjecture, including composite rows of arbitrary positive slope. -/
namespace CunninghamChain.SameSeedPatterns
open Finset

theorem exact_affine_mask (hD : type_of% @PrimeTuplesConjecture.prime_tuples_conjecture)
    {k : ℕ} (hk : 2≤k) {ι : Type*} [DecidableEq ι] (a c : Fin k → ℕ)
    (pos : ∀ j,0<a j) (adm : ∀ q : ℕ,q.Prime → ∃ n,∀ j,¬q∣a j*n+c j)
    (F : Finset ι) (s t : ι→ℕ) (spos : ∀ i∈F,0<s i)
    (apart : ∀ i∈F,∀ j,s i*c j≠a j*t i) :
    {n : ℕ | (∀ j,(a j*n+c j).Prime) ∧ ∀ i∈F,¬(s i*n+t i).Prime}.Infinite := by
  classical
  let L := F.sup s+F.sup s*univ.sup c+univ.sup a*F.sup t
  have pow : L≤2^L := (Nat.lt_two_pow_self (n := L)).le
  have size (i : ι) (hi : i∈F) : 0<s i ∧ s i≤2^L ∧
      ∀ j,s i*c j≤2^L ∧ a j*t i≤2^L ∧ s i*c j≠a j*t i := by
    have ss := le_sup (f:=s) hi
    refine ⟨spos i hi,le_trans (by dsimp [L];omega) pow,?_⟩
    intro j
    have l := Nat.mul_le_mul ss (le_sup (f:=c) (mem_univ j))
    have r := Nat.mul_le_mul (le_sup (f:=a) (mem_univ j)) (le_sup (f:=t) hi)
    exact ⟨(by dsimp [L];omega : s i*c j≤L).trans pow,
      (by dsimp [L];omega : a j*t i≤L).trans pow,apart i hi j⟩
  obtain ⟨Q,room⟩ := (Nat.tendsto_primeCounting.eventually_ge_atTop (F.card+(k+1)*L)).exists
  let W := primorial Q
  have wp : 0<W := primorial_pos Q
  have many : F.card+(k+1)*L≤W.primeFactors.card := by
    simpa only [W,primeFactors_primorial,Nat.primesLE_card_eq_primeCounting] using room
  obtain ⟨v,unit,blocked⟩ := AffineMask.affine_supported_mask W wp a c F s t L many adm size
  let slope (j : Fin k) : ℕ+ := ⟨a j*W,Nat.mul_pos (pos j) wp⟩
  let shift (j : Fin k) := a j*v+c j
  have admissible (q : ℕ) (prime : q.Prime) :
      ∃ n : ℕ,¬q∣∏ j,((slope j:ℕ)*n+shift j) := by
    by_cases bad : q∣W
    · refine ⟨0,prime.prime.not_dvd_finsetProd fun j _ => ?_⟩
      simpa [shift] using prime.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right bad (unit j)).symm
    · obtain ⟨b,ok⟩ := adm q prime
      let : Fact q.Prime := ⟨prime⟩
      have nz : (W:ZMod q)≠0 := (ZMod.natCast_eq_zero_iff ..).not.mpr bad
      obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (((b:ZMod q)-(v:ZMod q))/(W:ZMod q))
      have e : ((W*n+v:ℕ):ZMod q)=b := by push_cast;rw [hn];field_simp;ring
      refine ⟨n,prime.prime.not_dvd_finsetProd fun j _ h => ok j ?_⟩
      have hz := (ZMod.natCast_eq_zero_iff ..).mpr h
      apply (ZMod.natCast_eq_zero_iff ..).mp
      change (((a j*W*n+(a j*v+c j):ℕ)):ZMod q)=0 at hz
      push_cast at hz ⊢
      rw [←e]
      push_cast
      linear_combination hz
  have inf := hD hk slope shift admissible
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨n,pr,large⟩ := inf.exists_gt (max W b)
  have lo := Nat.le_mul_of_pos_left n wp
  refine ⟨W*n+v,⟨?_,blocked _ (by omega) (by simp [Nat.ModEq])⟩,by omega⟩
  intro j
  convert pr j using 1
  dsimp [slope,shift]
  ring

#print axioms exact_affine_mask
end CunninghamChain.SameSeedPatterns
