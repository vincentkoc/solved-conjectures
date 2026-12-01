import HosoyaOddSupportDimension
import HosoyaMirroredSquareIndependence

/-! Every sufficiently late interval on either diagonal contains many distinct primes
with odd valuation in individual terms. The bound holds after deleting a fixed finite set. -/
namespace Arxiv.«2211.10788».MirroredSquareClasses
open Finset Filter
open scoped Classical
noncomputable section

def windowPrimes (s : HosoyaNeighbor) (H n : ℕ) :=
  (Icc 0 (2*H)).biUnion (fun j => oddFactors (s.value (n+j)))

theorem value_positive (s : HosoyaNeighbor) (n : ℕ) : 0 < s.value n := by
  induction n using Nat.twoStepInduction with
  | zero => cases s <;> decide
  | one => cases s <;> decide
  | more n a b => rw [s.value_step];omega

theorem mem_windowPrimes {s : HosoyaNeighbor} {H n p : ℕ} :
    p ∈ windowPrimes s H n ↔ p.Prime ∧ ∃ j ≤ 2*H, Odd ((s.value (n+j)).factorization p) := by
  constructor
  · intro h
    obtain ⟨j,jmem,pj⟩ := mem_biUnion.mp h
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp pj).1,j,(mem_Icc.mp jmem).2,(mem_filter.mp pj).2⟩
  · rintro ⟨_,j,le,odd⟩
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨Nat.zero_le _,le⟩,(odd_iff_mem p _).mp odd⟩

theorem mirror_support_subset (s : HosoyaNeighbor) (H n : ℕ) :
    oddBank (Icc 1 H) (mirrorPair s H n) ⊆ windowPrimes s H n := by
  intro p hp
  obtain ⟨h,hh,pm⟩ := mem_biUnion.mp hp
  have le := (mem_Icc.mp hh).2
  have odd := (odd_iff_mem _ _).mpr pm
  rw [mirrorPair,Nat.factorization_mul (value_positive _ _).ne' (value_positive _ _).ne',Finsupp.add_apply] at odd
  have left : (n+H-h)=n+(H-h) := by omega
  have right : (n+H+h)=n+(H+h) := by omega
  rw [left,right,Nat.odd_add] at odd
  apply mem_biUnion.mpr
  by_cases a : Odd ((s.value (n+(H-h))).factorization p)
  · exact ⟨H-h,mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,(odd_iff_mem _ _).mp a⟩
  · have b : Odd ((s.value (n+(H+h))).factorization p) := Nat.not_even_iff_odd.mp (fun ev => a (odd.mpr ev))
    exact ⟨H+h,mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,(odd_iff_mem _ _).mp b⟩

theorem eventually_many_odd_primes (s : HosoyaNeighbor) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, H ≤ (windowPrimes s H n).card := by
  filter_upwards [eventual_mirror_independence s H] with n ind
  have pos (i : ℕ) (_ : i ∈ Icc 1 H) : 0 < mirrorPair s H n i :=
    Nat.mul_pos (value_positive _ _) (value_positive _ _)
  simpa using (odd_prime_count pos ind).trans (card_le_card (mirror_support_subset s H n))

theorem eventually_outside_finset (H : ℕ) (P : Finset ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : HosoyaNeighbor, H-P.card ≤ ((windowPrimes s H n) \ P).card := by
  filter_upwards [eventually_many_odd_primes .upper H,eventually_many_odd_primes .lower H] with n u l
  intro s
  have h : H ≤ (windowPrimes s H n).card := by cases s <;> assumption
  have cut := Finset.card_le_card_sdiff_add_card (s:=windowPrimes s H n) (t:=P)
  omega

theorem lower_early_squares :
    mirrorPair .lower 3 0 3=10^2 ∧ mirrorPair .lower 4 2 4=49^2 := by decide

#print axioms eventually_many_odd_primes
#print axioms eventually_outside_finset
#print axioms lower_early_squares
end
end Arxiv.«2211.10788».MirroredSquareClasses
