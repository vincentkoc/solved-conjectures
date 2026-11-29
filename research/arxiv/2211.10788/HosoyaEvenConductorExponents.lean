import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! Two units of the common cyclotomic modulus, with independent signs at 4 and 11. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees

private theorem coprime_of_residue {a b d : ℕ} (h : a ≡ b [MOD d]) (co : b.Coprime d) :
    a.Coprime d := by
  change Nat.gcd a d=1
  rw [Nat.gcd_comm,Nat.gcd_rec d a,show a%d=b%d from h,←Nat.gcd_rec d b,Nat.gcd_comm]
  exact co

theorem flip_four_exponent {n : ℕ} (ev : Even n) (miss : ¬4∣n) :
    ∃ a : ℕ,a.Coprime (220*n) ∧ a ≡ 1 [MOD 5*n] ∧ a ≡ 1 [MOD 11] ∧ a ≡ 3 [MOD 4] := by
  let a := 1+55*n
  have h : a ≡ 1 [MOD 55*n] := by
    dsimp [a,Nat.ModEq];simp
  have p : a ≡ 3 [MOD 4] := by
    obtain ⟨k,hk⟩ := ev
    dsimp [a,Nat.ModEq];omega
  have cp := coprime_of_residue p (by decide : Nat.Coprime 3 4)
  have cq := coprime_of_residue h (by simp)
  refine ⟨a,?_,h.of_dvd ⟨11,by ring⟩,h.of_dvd ⟨5*n,by ring⟩,p⟩
  simpa only [show 220*n=4*(55*n) by ring] using cp.mul_right cq

theorem flip_eleven_exponent {n : ℕ} (miss : ¬11∣n) :
    ∃ a : ℕ,a.Coprime (220*n) ∧ a ≡ 1 [MOD 5*n] ∧ a ≡ 1 [MOD 4] ∧ a ≡ 10 [MOD 11] := by
  have prime : Nat.Prime 11 := by decide
  have co : (20*n).Coprime 11 := (show Nat.Coprime 20 11 by decide).mul_left
    (prime.coprime_iff_not_dvd.mpr miss).symm
  obtain ⟨a,l,r⟩ := Nat.chineseRemainder co 1 10
  have cp := coprime_of_residue l (by simp)
  have cq := coprime_of_residue r (by decide : Nat.Coprime 10 11)
  refine ⟨a,?_,l.of_dvd ⟨4,by ring⟩,l.of_dvd ⟨5*n,by ring⟩,r⟩
  simpa only [show 220*n=(20*n)*11 by ring] using cp.mul_right cq

#print axioms flip_four_exponent
#print axioms flip_eleven_exponent
end Arxiv.«2211.10788».HosoyaRadicalDegrees
