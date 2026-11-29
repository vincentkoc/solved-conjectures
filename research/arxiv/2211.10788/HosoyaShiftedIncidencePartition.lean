import HosoyaShiftedPrimeIncidences

/-! Partition every common-prime incidence into disjoint size ranges. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset
noncomputable section

def tailCount (x c r d B : ℕ) :=
  ∑ p∈x.primesLE,((commonPrimes c r d p).filter (B≤·)).card

def smallBases (y B : ℕ) := y.primesLE.filter fun q => B≤q ∧ q<y
def middleBases (y P : ℕ) := P.primesLE.filter fun q => y≤q

theorem split_tail (x c r d B y P : ℕ) :
    (tailCount x c r d B:ℝ)≤
      (∑ q∈smallBases y B,((seedHits x c r d q).card:ℝ))+
      (∑ q∈middleBases y P,((seedHits x c r d q).card:ℝ))+
      (∑ p∈x.primesLE,(((commonPrimes c r d p).filter (P<·)).card:ℝ)) := by
  classical
  let S := smallBases y B
  let M := middleBases y P
  have sp : ∀ q∈S,q.Prime := fun q h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have mp : ∀ q∈M,q.Prime := fun q h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  rw [←count_exchange _ x c r d sp,←count_exchange _ x c r d mp,←sum_add_distrib,←sum_add_distrib]
  unfold tailCount
  push_cast
  apply sum_le_sum
  intro p hp
  let A := commonPrimes c r d p
  have sub : A.filter (B≤·) ⊆ ((A∩S)∪(A∩M))∪A.filter (P<·) := by
    intro q h
    obtain ⟨hq,lo⟩ := mem_filter.mp h
    have qp := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    by_cases high : P<q
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,high⟩)
    apply mem_union_left
    by_cases small : q<y
    · exact mem_union_left _ (mem_inter.mpr ⟨hq,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small.le,qp⟩,lo,small⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hq,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,qp⟩,by omega⟩⟩)
  have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  exact_mod_cast le

#print axioms split_tail
end
end Arxiv.«2211.10788».ShiftedPrimeTails
