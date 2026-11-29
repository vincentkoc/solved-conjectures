import CunninghamReturnProgressions

/-! A Selfridge covering class and its reflection. Both leave exactly the
same residues of positive exponents available on the conjugate orbit. -/
namespace CunninghamChain.PrimeReturns.ConjugateCover
open Finset

def modulus : ℕ := 70050435
def representative (first : Bool) : ℕ := if first then 78557 else 140022313
def freeSites : Finset ℕ := {0,2,4,8,10,12,14,16,18,20,22,26,28,30,32,34}

private theorem period (i : ℕ) : 2^i ≡ 2^(i%36) [MOD modulus] := by
  have h : 2^36 ≡ 1 [MOD modulus] := by decide
  calc
    2^i = 2^(i%36)*(2^36)^(i/36) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(i%36)*1^(i/36) [MOD modulus] := (h.pow _).mul_left _
    _ = _ := by simp

theorem orbit_residue (first : Bool) {w x y i j : ℕ} (hx : 0<x) (hy : 0<y)
    (same : 2^i*x ≡ 2^j*y [MOD w]) : orbitValue first x i ≡ orbitValue first y j [MOD w] := by
  have hxi : 1 ≤ 2^i*x := Nat.mul_pos (by positivity) hx
  have hyj : 1 ≤ 2^j*y := Nat.mul_pos (by positivity) hy
  rw [←ZMod.natCast_eq_natCast_iff] at same ⊢
  cases first <;> simpa [orbitValue,Nat.cast_sub hxi,Nat.cast_sub hyj] using same

private theorem table (first : Bool) (i : Fin 36) :
    ¬(orbitValue (!first) (representative first) i).Coprime modulus ∧
    ((orbitValue first (representative first) i).Coprime modulus ↔ i.val∈freeSites) := by
  revert first i
  decide +kernel

/-- One signed orbit always meets the cover, and the other has exactly
sixteen surviving exponent classes modulo 36. -/
theorem cover_classes (first : Bool) {x : ℕ} (hx : 0<x)
    (same : x ≡ representative first [MOD modulus]) (i : ℕ) :
    ¬(orbitValue (!first) x i).Coprime modulus ∧
    ((orbitValue first x i).Coprime modulus ↔ i%36∈freeSites) := by
  let r : Fin 36 := ⟨i%36,Nat.mod_lt _ (by decide)⟩
  have rp : 0<representative first := by cases first <;> decide
  have cong (sign : Bool) := (orbit_residue sign hx rp ((period i).mul same)).gcd_eq
  have localTable := table first r
  simpa only [Nat.Coprime,cong] using localTable

theorem opposite_composite (first : Bool) {x i : ℕ} (large : modulus+1<x)
    (same : x ≡ representative first [MOD modulus]) : ¬(orbitValue (!first) x i).Prime := by
  have bad := (cover_classes first (by omega) same i).1
  obtain ⟨p,pp,pv,pw⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  intro pr
  have e := (Nat.prime_dvd_prime_iff_eq pp pr).mp pv
  have le := Nat.le_of_dvd (by decide : 0 < modulus) pw
  have lo := Nat.le_mul_of_pos_left x (by positivity : 0<2^i)
  cases first <;> simp [orbitValue] at e <;> omega

#print axioms orbit_residue
#print axioms cover_classes
#print axioms opposite_composite
end CunninghamChain.PrimeReturns.ConjugateCover
