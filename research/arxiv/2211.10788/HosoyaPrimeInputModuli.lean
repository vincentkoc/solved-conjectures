import HosoyaPolynomialJointResidues
import LucasFibonacciPrimePowerLifts

/-! Fibonacci rank moduli for distinct odd primes are distinct. Each
joint polynomial and Hosoya hit is represented inside one rank period. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Polynomial IndexDivisors

noncomputable def modulus (q : ℕ) := q*returnRank q

theorem rank_le {q : ℕ} (qp : q.Prime) : returnRank q ≤ q+1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  simpa [returnRank,qp.ne_zero] using rank_le_prime_add_one (p:=q) 1

theorem modulus_inj {q t : ℕ} (qp : q.Prime) (tp : t.Prime) (qo : q≠2) (to' : t≠2)
    (eq : modulus q=modulus t) : q=t := by
  wlog le : q≤t generalizing q t
  · exact (this tp qp to' qo eq.symm (by omega)).symm
  by_contra ne
  have d : t∣q*returnRank q := by change t∣modulus q;rw [eq];exact dvd_mul_right ..
  have rank : t∣returnRank q := (tp.dvd_mul.mp d).resolve_left (fun h => ne (((Nat.prime_dvd_prime_iff_eq tp qp).mp h).symm))
  have h := (Nat.le_of_dvd (returnRank_spec qp).1 rank).trans (rank_le qp)
  obtain ⟨a,ha⟩ := qp.odd_of_ne_two qo
  obtain ⟨b,hb⟩ := tp.odd_of_ne_two to'
  omega

theorem joint_mod {f : ℤ[X]} {r d q n : ℕ} (qp : q.Prime)
    (value : (q:ℤ)∣f.eval (n:ℤ)) (hosoya : q∣lucasFibonacciSum (r+d*n)) :
    n%modulus q∈jointHits f r d q (modulus q) := by
  let M := modulus q
  have mp : 0<M := Nat.mul_pos qp.pos (returnRank_spec qp).1
  have rem : n%M + M*(n/M)=n := Nat.mod_add_div ..
  have natq : n%M ≡ n [MOD q] := (Nat.mod_modEq n M).of_dvd (dvd_mul_right q (returnRank q))
  have residue : ((n%M:ℕ):ZMod q)=(n:ZMod q) := (ZMod.natCast_eq_natCast_iff ..).mpr natq
  have ev (k : ℕ) : (q:ℤ)∣f.eval (k:ℤ) ↔ (f.map (Int.castRingHom (ZMod q))).eval (k:ZMod q)=0 := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,eval_map]
    change (Int.castRingHom (ZMod q)) (f.eval (k:ℤ)) = 0 ↔ _
    rw [←eval₂_at_apply]
    simp
  have poly := (ev (n%M)).mpr (residue ▸ (ev n).mp value)
  have rank : returnRank q∣d*(M*(n/M)) := by dsimp [M,modulus]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  have fib := (returnRank_spec qp).2.trans (Nat.fib_dvd _ _ rank)
  have hit : q∣lucasFibonacciSum ((r+d*(n%M))+d*(M*(n/M))) := by
    rwa [Nat.add_assoc,←Nat.mul_add,rem]
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mp),poly,(lucasFibonacciSum_dvd_shift_iff fib).mp hit⟩

#print axioms modulus_inj
#print axioms joint_mod
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
