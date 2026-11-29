import CunninghamJonesEffectiveFourthOrder

/-! The complete cubic-family classification for unshifted cutoffs three through ten. -/
namespace CunninghamChain.JonesShiftedFour
private def feasible (k s n d : ℕ) : Bool :=
  let p := orbit k s n
  (k^d+1)%p.1==0 && (k^d-1)%p.2==0

private def escapes (d : ℕ) : Bool :=
  (List.range (2^d+3)).all fun k => k<2 || ([k+1,k-1] : List ℕ).all fun s =>
    s<2 || (List.range d).all fun n => n<2 || !(feasible k s n d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem first_ten : (List.range 11).all escapes=true := by decide +kernel

private theorem cutoff_ten_no_orbit {k s n d : ℕ} (hk : 1<k) (hs : 1<s) (edge : s=k+1 ∨ s+1=k)
    (hn : 2≤n) (lt : n<d) (cap : k≤2^d+2) (dd : d≤10)
    (dv : ((orbit k s n).2:ℤ)∣(k:ℤ)^d-1) (du : ((orbit k s n).1:ℤ)∣(k:ℤ)^d+1) : False := by
  have h := List.all_eq_true.mp first_ten d (List.mem_range.mpr (by omega))
  have a := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  obtain low|steps := a
  · omega
  have mem : s∈[k+1,k-1] := by simp; omega
  have b := List.all_eq_true.mp steps s mem
  simp only [Bool.or_eq_true,decide_eq_true_eq] at b
  obtain slow|depth := b
  · omega
  have c := List.all_eq_true.mp depth n (List.mem_range.mpr lt)
  have lower : 1≤k^d := Nat.one_le_pow _ _ (by omega)
  have du' : (orbit k s n).1∣k^d+1 := by exact_mod_cast du
  have dv' : (orbit k s n).2∣k^d-1 := by exact_mod_cast (show ((orbit k s n).2:ℤ)∣((k^d-1:ℕ):ℤ) by
    rw [Nat.cast_sub lower]; simpa using dv)
  have ok : feasible k s n d=true := by simp [feasible,Nat.mod_eq_zero_of_dvd du',Nat.mod_eq_zero_of_dvd dv']
  simp [ok,show ¬ n<2 by omega] at c
/-- Up to unshifted gcd ten the cubic family accounts for every coefficient
with a reducible witness of minimal shifted gcd. -/
theorem cutoff_ten {B m : ℕ} (hB : 3≤B) (small : B≤10) :
    boundedFourth B m ↔ ∃ u, 1<u ∧ cubic u=m := by
  constructor
  · intro h
    by_contra! out
    obtain ⟨k,s,n,d,hk,hs,edge,hn,nd,db,_,dv,du⟩ := bounded_orbit h out
    exact cutoff_ten_no_orbit hk hs edge hn nd (orbit_parameter_cap hk edge hn (by omega) dv du)
      (db.trans small) dv du
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨bound,four,red⟩ := cubic_degree_three hu
    exact ⟨bound,3,by decide,four,(Nat.gcd_le_left _ (by decide)).trans hB,red⟩

open ArithmeticFunction in
/-- At order 27 a noncubic coefficient satisfies the orbit and factor-order
tests. These necessary conditions alone cannot classify all cutoffs. -/
theorem noncubic_arithmetic_candidate :
    (∀ u : ℕ, cubic u≠2289) ∧ (27+1).gcd (carmichael (2289-1))=4 ∧
      Nat.gcd 27 (carmichael 2289)=27 ∧ orbit 5 4 2=(21,109) ∧
      21*109=2289 ∧ Nat.Coprime 21 109 ∧ 21^(2*27) ≡ 1 [MOD 109] ∧
      109^(2*27) ≡ 1 [MOD 21] ∧ 21^4 ≡ 1 [MOD 2288] ∧
      (109:ℤ)∣5^27-1 ∧ (21:ℤ)∣5^27+1 := by
  have cm {p : ℕ} (hp : p.Prime) (odd : p≠2) : carmichael p=p-1 := by
    simpa [Nat.totient_prime hp] using carmichael_pow_of_prime_ne_two 1 hp odd
  have a : carmichael 2289=108 := by
    rw [show 2289=(3*7)*109 by decide,carmichael_mul (by decide),carmichael_mul (by decide),
      cm (p:=3) (by decide) (by decide),cm (p:=7) (by decide) (by decide),cm (p:=109) (by decide) (by decide)]
    decide
  have b : carmichael 2288=60 := by
    rw [show 2288=2^4*(11*13) by decide,carmichael_mul (by decide),carmichael_mul (by decide),
      carmichael_two_pow_of_ne_two (by decide : 4≠2),cm (p:=11) (by decide) (by decide),cm (p:=13) (by decide) (by decide)]
    decide
  rw [show 2289-1=2288 by decide,a,b]
  refine ⟨?_,by decide +kernel⟩
  intro u
  rcases le_or_gt u 13 with low|high
  · interval_cases u <;> decide
  · have l : cubic 14≤cubic u := by unfold cubic; gcongr <;> omega
    exact ne_of_gt (lt_of_lt_of_le (by decide : 2289<cubic 14) l)

#print axioms noncubic_arithmetic_candidate
#print axioms cutoff_ten
end CunninghamChain.JonesShiftedFour
