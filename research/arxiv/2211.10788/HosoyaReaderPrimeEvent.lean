import HosoyaCompositeReaderTest

/-! Prime moduli with a prescribed odd rank divisor and injective index classes. -/
namespace Arxiv.«2211.10788».OddIndexReaders
open Polynomial OddHosoyaAction DicksonModels DicksonDivisors HosoyaGlobalRank HosoyaCoindexFibres
open Erdos478 Erdos478.FrobeniusCounts PrimeIndexSeparation
open scoped Classical
noncomputable section

def readerEvent (m n p : ℕ) : Prop :=
  n∣p-1 ∧ ¬4∣p-1 ∧ ∀ q : ↥m.primeFactors, ¬rankTest q.val p

theorem prime_weight {p m n : ℕ} [Fact p.Prime] (np : 0<n) (big : max 11 n<p) :
    testWeight (fun j => primeRoots (testPoly m n j) p)=eventValue (readerEvent m n p) := by
  have large : 11<p := (le_max_left ..).trans_lt big
  have bn : n<p := (le_max_right ..).trans_lt big
  have field (l : ℕ) (lp : 0<l) (small : l<p) : primeRoots (cyclotomic l ℤ) p=
      if l∣p-1 then l.totient else 0 := cyclotomic_residues lp small
  have fromN : 0<primeRoots (cyclotomic n ℤ) p ↔ n∣p-1 := by
    rw [field _ np bn];split_ifs <;> simp_all [Nat.totient_pos.mpr np]
  have from4 : primeRoots (cyclotomic 4 ℤ) p=0 ↔ ¬4∣p-1 := by
    rw [field _ (by decide) (by omega)];split_ifs <;> simp_all
  apply congrArg eventValue
  apply propext
  change (0<primeRoots (cyclotomic n ℤ) p ∧ primeRoots (cyclotomic 4 ℤ) p=0 ∧ _) ↔ _
  rw [fromN,from4]
  apply and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun q => not_congr ?_
  exact (rank_iff_full large (Nat.prime_of_mem_primeFactors q.property).pos).symm

theorem reader_spec {p m n : ℕ} [hp : Fact p.Prime] (large : 11<p) (odd : Odd n) (h55 : 55∣n)
    (hm : m∣n) (hit : readerEvent m n p) :
    IsSquare (5:ZMod p) ∧ ¬IsSquare (11:ZMod p) ∧ m∣fibonacciStepRank p 1 := by
  obtain ⟨dv,no4,exclude⟩ := hit
  have flags := progression_signs large odd h55 dv (fun h => no4 ((dvd_mul_right 4 n).trans h))
  have rd := split_rank large flags.1
  have prod : fibonacciStepRank p 1*coindex p=p-1 := by
    simp only [coindex,if_pos rd]
    rw [Nat.mul_comm,Nat.div_mul_cancel rd]
  have mp : 0 < m := Nat.pos_of_dvd_of_pos hm odd.pos
  have cp : m.Coprime (coindex p) := by
    apply Nat.coprime_of_dvd
    intro q pr div bad
    exact exclude ⟨q,Nat.mem_primeFactors.mpr ⟨pr,div,mp.ne'⟩⟩ ((coindex_factor_iff large q).mp bad)
  exact ⟨flags.1,flags.2,cp.dvd_of_dvd_mul_right (prod ▸ hm.trans dv)⟩

#print axioms prime_weight
#print axioms reader_spec
end
end Arxiv.«2211.10788».OddIndexReaders
