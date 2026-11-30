import FormalConjectures.Wikipedia.EswarathasanLevineConjecture
import Mathlib.NumberTheory.Harmonic.Int

/-! # The valuation step between a harmonic number and its base-prime prefix -/

namespace EswarathasanLevineConjecture.ValuationLevels

def remainder (p n : ℕ) : ℚ := harmonic n-harmonic (n/p)/p

theorem remainder_integral {p : ℕ} (hp : p.Prime) (n : ℕ) :
    0≤padicValRat p (remainder p n) := by
  let : Fact p.Prime := ⟨hp⟩
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    by_cases dv : p ∣ n+1
    · have mul : (n/p+1)*p=n+1 := by
        rw [←Nat.succ_div_of_dvd dv,Nat.div_mul_cancel dv]
      have rat : ((n+1:ℕ):ℚ)=((n/p+1:ℕ):ℚ)*p := by exact_mod_cast mul.symm
      have eq : remainder p (n+1)=remainder p n := by
        unfold remainder
        rw [Nat.succ_div_of_dvd dv,harmonic_succ,harmonic_succ (n/p),rat]
        ring
      rwa [eq]
    · have eq : remainder p (n+1)=remainder p n+((n+1:ℕ):ℚ)⁻¹ := by
        simp only [remainder,Nat.succ_div_of_not_dvd dv,harmonic_succ]
        ring
      rw [eq]
      by_cases nz : remainder p n+((n+1:ℕ):ℚ)⁻¹=0
      · rw [nz,padicValRat.zero]
      · apply le_trans _ (padicValRat.min_le_padicValRat_add nz)
        apply le_min ih
        rw [padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd dv]
        simp

theorem prefix_drop {p n : ℕ} (hp : p.Prime) (hn : n/p≠0)
    (nonpos : padicValRat p (harmonic (n/p))≤0) :
    padicValRat p (harmonic n)=padicValRat p (harmonic (n/p))-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have H : harmonic (n/p)≠0 := (harmonic_pos hn).ne'
  have P : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have val := padicValRat.div (p:=p) H P
  rw [padicValRat.self hp.one_lt] at val
  have pos := remainder_integral hp n
  have dec : harmonic n=harmonic (n/p)/p+remainder p n := by dsimp [remainder]; ring
  by_cases hz : remainder p n=0
  · rw [dec,hz,add_zero,val]
  · have hn' : n≠0 := by rintro rfl; simp at hn
    have ne := (harmonic_pos hn').ne'
    rw [dec] at ne ⊢
    rw [padicValRat.add_eq_min ne (div_ne_zero H P) hz (by omega),min_eq_left (by omega),val]

theorem integral_child {p n : ℕ} (hp : p.Prime) (hn : n/p≠0)
    (parent : 0<padicValRat p (harmonic (n/p))) : 0≤padicValRat p (harmonic n) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn' : n≠0 := by rintro rfl; simp at hn
  have ne := (harmonic_pos hn').ne'
  have dec : harmonic n=harmonic (n/p)/p+remainder p n := by dsimp [remainder]; ring
  rw [dec] at ne ⊢
  apply le_trans _ (padicValRat.min_le_padicValRat_add ne)
  apply le_min _ (remainder_integral hp n)
  rw [padicValRat.div (harmonic_pos hn).ne' (by exact_mod_cast hp.ne_zero),padicValRat.self hp.one_lt]
  omega

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.remainder_integral
#print axioms EswarathasanLevineConjecture.ValuationLevels.prefix_drop
#print axioms EswarathasanLevineConjecture.ValuationLevels.integral_child
