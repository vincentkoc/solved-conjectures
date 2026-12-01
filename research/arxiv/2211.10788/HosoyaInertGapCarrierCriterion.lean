import HosoyaInertOrderGap
import HosoyaSquareSumIndexSupport

/-! For an unrestricted divisor, all odd local gaps together detect
exactly the failure of coprimality in the two-square residue criterion. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open AlmostPrimeSupport JointCoindexLaw HosoyaCoindexFibres SquareSumIndices DicksonDivisors
open Finset
noncomputable section

theorem gap_at_divisor {p q : ℕ} [Fact p.Prime] (big : 11<p) (qp : q.Prime)
    (divides : targetOrder p∣fibonacciStepRank p 1) :
    (∃ h t : ℕ,Gap q h (h+2*t+1) p) ↔
      q∣targetOrder p ∧ Odd ((fibonacciStepRank p 1/targetOrder p).factorization q) := by
  let M := groupSize p
  let Z := fibonacciStepRank p 1
  let T := targetOrder p
  have mp : 0<M := group_positive big
  have zp : 0<Z := index_rank_pos p
  have tp : 0<T := traceOrder_pos _
  have dz : Z∣M := (order_divisors big).2
  have dt : T∣M := (order_divisors big).1
  have zle := (Nat.factorization_le_iff_dvd zp.ne' mp.ne').mpr dz q
  have tle := (Nat.factorization_le_iff_dvd tp.ne' zp.ne').mpr divides q
  have ti : (targetIndex p).factorization q=M.factorization q-T.factorization q := by
    change (M/T).factorization q=_
    rw [Nat.factorization_div dt,Finsupp.tsub_apply]
  have si : (M/Z).factorization q=M.factorization q-Z.factorization q := by rw [Nat.factorization_div dz,Finsupp.tsub_apply]
  have ord : (Z/T).factorization q=Z.factorization q-T.factorization q := by rw [Nat.factorization_div divides,Finsupp.tsub_apply]
  have dq : q∣T ↔ 1≤T.factorization q := by simpa using qp.pow_dvd_iff_le_factorization (k:=1) tp.ne'
  change _ ↔ q∣T ∧ Odd ((Z/T).factorization q)
  rw [dq,ord]
  constructor
  · rintro ⟨h,t,dv,src,tgt⟩
    have a := (qp.pow_dvd_iff_le_factorization mp.ne').mp dv
    change (M/Z).factorization q=h at src
    rw [si] at src
    rw [ti] at tgt
    exact ⟨by omega,⟨t,by omega⟩⟩
  · rintro ⟨qt,t,odd⟩
    let h := (M/Z).factorization q
    have eq : (targetIndex p).factorization q=h+2*t+1 := by dsimp [h];rw [si,ti];omega
    refine ⟨h,t,(qp.pow_dvd_iff_le_factorization mp.ne').mpr ?_,rfl,eq⟩
    rw [ti] at eq
    omega

theorem carrier_iff_no_gap {p : ℕ} [Fact p.Prime] (big : 11<p) (divides : targetOrder p∣fibonacciStepRank p 1) :
    (carrier (fibonacciStepRank p 1/targetOrder p)).Coprime (targetOrder p) ↔
      ¬∃ (q : Nat.Primes) (h t : ℕ), q.val%4=3 ∧ Gap q.val h (h+2*t+1) p := by
  let g := fibonacciStepRank p 1/targetOrder p
  unfold carrier
  rw [Nat.coprime_prod_left_iff]
  constructor
  · rintro all ⟨q,h,t,mod,hit⟩
    obtain ⟨div,odd⟩ := (gap_at_divisor big q.property divides).mp ⟨h,t,hit⟩
    have nz : g.factorization q.val≠0 := by obtain ⟨k,w⟩:=odd;change g.factorization q.val=2*k+1 at w;omega
    have mem : q.val∈inertOdd g := mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr nz,mod,odd⟩
    exact (q.property.coprime_iff_not_dvd.mp (all q.val mem)) div
  · intro none q mem
    obtain ⟨src,mod,odd⟩ := mem_filter.mp mem
    have pr := Nat.prime_of_mem_primeFactors src
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    obtain ⟨h,t,hit⟩ := (gap_at_divisor big pr divides).mpr ⟨dv,odd⟩
    exact none ⟨⟨q,pr⟩,h,t,mod,hit⟩

theorem norm_at_divisor {p n : ℕ} [Fact p.Prime] (big : 11<p) (hit : p∣lucasFibonacciSum n) :
    let g := fibonacciStepRank p 1/targetOrder p
    (∃ x y : ℕ,p∣lucasFibonacciSum (x^2+y^2)) ↔
      (¬∃ (q : Nat.Primes) (h t : ℕ),q.val%4=3 ∧ Gap q.val h (h+2*t+1) p) ∧
      n/g ≡ carrier g [MOD (targetOrder p).gcd 4] := by
  let g := fibonacciStepRank p 1/targetOrder p
  let T := targetOrder p
  let Z := fibonacciStepRank p 1
  have nz : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have dv : T∣Z := (upper_occurs_iff_order_dvd (by omega) (by omega)).mp ⟨n,hit⟩
  have gcd : n.gcd Z=g := (order_quotient_at_hit (by omega) (by omega) hit).symm
  have quotient : Z/g=T := Nat.div_div_self dv (index_rank_pos p).ne'
  have test := norm_hit_at_root (r:=0) (d:=1) (s:=n) (by simpa using hit : p∣lucasFibonacciSum (0+1*n))
  simp only [NormHit,one_mul,zero_add] at test
  change _ ↔ (¬_) ∧ n/g ≡ carrier g [MOD T.gcd 4]
  rw [test]
  change decide ((carrier (n.gcd Z)).Coprime (Z/(n.gcd Z)) ∧ n/(n.gcd Z) ≡ carrier (n.gcd Z) [MOD (Z/(n.gcd Z)).gcd 4])=true ↔ _
  rw [decide_eq_true_iff,gcd,quotient,carrier_iff_no_gap big dv]

/-- When four does not divide the target order the residual congruence
is automatic for every unrestricted divisor. -/
theorem norm_iff_no_gap_of_four_not_dvd {p n : ℕ} [Fact p.Prime] (big : 11<p)
    (hit : p∣lucasFibonacciSum n) (four : ¬4∣targetOrder p) :
    (∃ x y : ℕ,p∣lucasFibonacciSum (x^2+y^2)) ↔
      ¬∃ (q : Nat.Primes) (h t : ℕ),q.val%4=3 ∧ Gap q.val h (h+2*t+1) p := by
  let T := targetOrder p
  let Z := fibonacciStepRank p 1
  let g := Z/T
  have dv : T∣Z := (upper_occurs_iff_order_dvd (by omega) (by omega)).mp ⟨n,hit⟩
  have gcd : n.gcd Z=g := (order_quotient_at_hit (by omega) (by omega) hit).symm
  have quotient : Z/g=T := Nat.div_div_self dv (index_rank_pos p).ne'
  have unit : (n/g).Coprime T := by
    rw [←quotient,←gcd]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n (index_rank_pos p))
  refine (norm_at_divisor big hit).trans ?_
  constructor
  · exact And.left
  · intro ok
    refine ⟨ok,?_⟩
    have K : (carrier g).Coprime T := (carrier_iff_no_gap big dv).mpr ok
    have mem : T.gcd 4∈(4:ℕ).divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩
    have eq : (4:ℕ).divisors={1,2,4} := by decide
    rw [eq] at mem
    simp only [mem_insert,mem_singleton] at mem
    change n/g ≡ carrier g [MOD T.gcd 4]
    rcases mem with one|two|other
    · rw [one];exact Nat.modEq_one
    · have even : 2∣T := two ▸ Nat.gcd_dvd_left T 4
      rw [two]
      change (n/g)%2=(carrier g)%2
      exact (Nat.odd_iff.mp (Nat.coprime_two_right.mp (unit.of_dvd_right even))).trans
        (Nat.odd_iff.mp (Nat.coprime_two_right.mp (K.of_dvd_right even))).symm
    · exact (four (other ▸ Nat.gcd_dvd_left T 4)).elim

#print axioms norm_iff_no_gap_of_four_not_dvd
#print axioms gap_at_divisor
#print axioms carrier_iff_no_gap
#print axioms norm_at_divisor
end
end Arxiv.«2211.10788».NormOrderGaps
