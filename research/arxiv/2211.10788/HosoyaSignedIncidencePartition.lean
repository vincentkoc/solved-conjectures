import HosoyaSignedFiniteTranslate
import HosoyaIndependentShiftMesh
import HosoyaEvenFactorialReturns

/-! Compare all bounded prime incidences with one forward family on a factorial return modulus. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open Finset ShiftedPrimeTails IndexDivisors
noncomputable section

def signedTail (x : ℕ) (c : ℤ) (b d B : ℕ) :=
  ∑ p∈x.primesLE,((primeDivisors c b d p).filter (B≤·)).card

def bandModulus (P : ℕ) := (2*(P+2)).factorial

private theorem common_subset {p q A : ℕ} (pp : p.Prime) (ap : 0<A) (ret : A∣Nat.fib A)
    (dv : q∣A) (c : ℤ) (b d : ℕ) (mem : q∈primeDivisors c b d p) :
    q∈commonPrimes (translatedSeed A c) (translatedOffset A c b d) d p := by
  obtain ⟨hq,hu⟩ := mem_filter.mp mem
  obtain ⟨qp,hq,nz⟩ := Nat.mem_primeFactors.mp hq
  change ((p:ℤ)+c).toNat≠0 at nz
  change q∣((p:ℤ)+c).toNat at hq
  have hp : 0≤(p:ℤ)+c := by omega
  have eq : ((p:ℤ)+c).natAbs=((p:ℤ)+c).toNat := by omega
  obtain ⟨first,second⟩ := translate_divisors ap ret dv c b d p
  apply mem_filter.mpr
  exact ⟨qp.mem_primeFactors (first.mp (by rwa [eq])) (by have := pp.pos;omega),second.mp hu⟩

theorem split_tail (x : ℕ) (c : ℤ) (b d B y P : ℕ) :
    let C := translatedSeed (bandModulus P) c
    let R := translatedOffset (bandModulus P) c b d
    (signedTail x c b d B:ℝ)≤
      (∑ q∈smallBases y B,((seedHits x C R d q).card:ℝ))+
      (∑ q∈middleBases y P,((seedHits x C R d q).card:ℝ))+
      (∑ p∈x.primesLE,(((primeDivisors c b d p).filter (P<·)).card:ℝ)) := by
  classical
  dsimp only
  let C := translatedSeed (bandModulus P) c
  let R := translatedOffset (bandModulus P) c b d
  let S := smallBases y B
  let M := middleBases y P
  have sp : ∀ q∈S,q.Prime := fun q h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have mp : ∀ q∈M,q.Prime := fun q h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  rw [←count_exchange _ x C R d sp,←count_exchange _ x C R d mp,←sum_add_distrib,←sum_add_distrib]
  unfold signedTail
  push_cast
  apply sum_le_sum
  intro p hp
  let A := primeDivisors c b d p
  let V := commonPrimes C R d p
  have sub : A.filter (B≤·) ⊆ ((V∩S)∪(V∩M))∪A.filter (P<·) := by
    intro q h
    obtain ⟨hq,lo⟩ := mem_filter.mp h
    have qp := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1
    by_cases high : P<q
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,high⟩)
    have dv : q∣bandModulus P := Nat.dvd_factorial qp.pos (by omega)
    have hv := common_subset (Nat.mem_primesLE.mp hp).2 (Nat.factorial_pos _) (even_factorial_dvd_fib P) dv c b d hq
    apply mem_union_left
    by_cases small : q<y
    · exact mem_union_left _ (mem_inter.mpr ⟨hv,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨small.le,qp⟩,lo,small⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hv,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,qp⟩,by omega⟩⟩)
  have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  exact_mod_cast le

#print axioms split_tail
end
end Arxiv.«2211.10788».SignedPrimeTails
