import HosoyaDetectorResidueCount
import LucasFibonacciPellPrimeMass

/-! The auxiliary primes, candidate residue classes and their exact local means. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Finset PrimeObstruction
open scoped Classical
noncomputable section

def tests (Q : ℕ) := (2*Q).primesLE.filter fun p => Q<p ∧ p%4=3

def hits (Q y : ℕ) := ((tests Q).filter fun p => p∈pellDetectingPrimes y).card

theorem hits_exclude {Q y : ℕ} (h : 0 < hits Q y) :
    ∃ p ∈ tests Q, ∀ n, ¬lucasFibonacciSum n ≡ y [MOD p] := by
  obtain ⟨p,hp⟩ := card_pos.mp h
  exact ⟨p,(mem_filter.mp hp).1,detecting_excludes (mem_filter.mp hp).2⟩

def localSet (p : ℕ) [NeZero p] := univ.filter fun x : ZMod p =>
  ¬IsSquare (5*x^2+44) ∧ ¬IsSquare (5*x^2-44)

def localMean (p : ℕ) [NeZero p] : ℝ := ((localSet p).card:ℝ)/p

theorem mem_localSet {p y : ℕ} [Fact p.Prime] :
    (y:ZMod p) ∈ localSet p ↔ p ∈ pellDetectingPrimes y := by
  simp [localSet,pellDetectingPrimes,Fact.out (p:=p.Prime)]

theorem local_count {p : ℕ} [Fact p.Prime] (big : 44 < p) (res : p%4=3) :
    4*((localSet p).card:ℤ)=p-3+2*quadraticChar (ZMod p) 5+2*quadraticChar (ZMod p) 10 := by
  have odd : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; omega
  have minus : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one odd,ZMod.card,ZMod.χ₄_nat_eq_if_mod_four]
    simp [show p%2≠0 by omega,res]
  have nz (k : ℕ) (lo : 0<k) (hi : k<p) : (k:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun d => (not_le.mpr hi) (Nat.le_of_dvd lo d)
  have eq : localSet p = detectedResidues (5:ZMod p) 44 := by
    ext x; simp only [localSet,detectedResidues,mem_filter_univ,quadraticChar_neg_one_iff_not_isSquare]
  rw [eq]
  simpa only [ZMod.card,show (2:ZMod p)*5=10 by norm_num] using detected_card odd minus (a:=(5:ZMod p)) (b:=44)
    (nz 5 (by decide) (by omega)) (nz 44 (by decide) big)

theorem local_bias {p : ℕ} [Fact p.Prime] (big : 44<p) (res : p%4=3) :
    |localMean p-1/4| ≤ 7/(4*(p:ℝ)) := by
  have nz (k : ℕ) (lo : 0<k) (hi : k<p) : (k:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun d => (not_le.mpr hi) (Nat.le_of_dvd lo d)
  have c := local_count big res
  have pp : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have lo : (p:ℤ)-7 ≤ 4*(localSet p).card ∧ 4*((localSet p).card:ℤ) ≤ p+1 := by
    have h5 : (5:ZMod p) ≠ 0 := nz 5 (by decide) (by omega)
    have h10 : (10:ZMod p) ≠ 0 := nz 10 (by decide) (by omega)
    rcases quadraticChar_dichotomy h5 with h|h <;>
      rcases quadraticChar_dichotomy h10 with k|k <;> rw [h,k] at c <;> omega
  have a : (p:ℝ)-7 ≤ 4*(localSet p).card := by exact_mod_cast lo.1
  have b : 4*((localSet p).card:ℝ) ≤ p+1 := by exact_mod_cast lo.2
  rw [localMean,abs_le]
  constructor <;> field_simp <;> linarith

#print axioms hits_exclude
#print axioms local_count
#print axioms local_bias
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
