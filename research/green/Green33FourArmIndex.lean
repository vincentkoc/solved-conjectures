import Mathlib

/-! Four compatible directions give a progression whose subgroup has
index at most the fourth root of the cyclic order. -/
namespace Green33AllCofactorRepair

theorem gcd_pair {a b n : ℕ} (bez : ∃ t u e:ℤ,1=(a:ℤ)*t+(b:ℤ)*u+(n:ℤ)*e) :
    (Nat.gcd a n).Coprime (Nat.gcd b n) := by
  let d:=Nat.gcd (Nat.gcd a n) (Nat.gcd b n)
  have da : d∣a:=(Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have db : d∣b:=(Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..)
  have dn : d∣n:=(Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  obtain ⟨t,u,e,one⟩:=bez
  have ai : (d:ℤ)∣(a:ℤ):=by exact_mod_cast da
  have bi : (d:ℤ)∣(b:ℤ):=by exact_mod_cast db
  have ni : (d:ℤ)∣(n:ℤ):=by exact_mod_cast dn
  have div : (d:ℤ)∣1:=one ▸ dvd_add (dvd_add (dvd_mul_of_dvd_left ai _) (dvd_mul_of_dvd_left bi _)) (dvd_mul_of_dvd_left ni _)
  have e : d∣1:=by exact_mod_cast div
  exact Nat.dvd_one.mp e

theorem four_indices (n : ℕ) (pos : 0<n) (g : Fin 4→ℕ) (div : ∀ i,g i∣n)
    (cp : ∀ i j,i≠j→(g i).Coprime (g j)) : ∃ i,g i≤n.sqrt.sqrt := by
  have first : g 0*g 1∣n:=(cp 0 1 (by decide)).mul_dvd_of_dvd_of_dvd (div 0) (div 1)
  have last : g 2*g 3∣n:=(cp 2 3 (by decide)).mul_dvd_of_dvd_of_dvd (div 2) (div 3)
  have cross : (g 0*g 1).Coprime (g 2*g 3) := by
    rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨cp 0 2 (by decide),cp 0 3 (by decide)⟩,⟨cp 1 2 (by decide),cp 1 3 (by decide)⟩⟩
  have cap:=Nat.le_of_dvd pos (cross.mul_dvd_of_dvd_of_dvd first last)
  by_contra! miss
  let r:=n.sqrt.sqrt+1
  have large (i:Fin 4) : r≤g i:=miss i
  have above : r^2*r^2≤g 0*g 1*(g 2*g 3) := by
    simpa [pow_two] using Nat.mul_le_mul (Nat.mul_le_mul (large 0) (large 1)) (Nat.mul_le_mul (large 2) (large 3))
  have lower : n.sqrt+1≤r^2:=Nat.lt_succ_sqrt' n.sqrt
  have big:=Nat.pow_le_pow_left lower 2
  have top:=Nat.lt_succ_sqrt' n
  nlinarith only [big,top,above.trans cap]

#print axioms gcd_pair
#print axioms four_indices
end Green33AllCofactorRepair
