import PierpontFreshFactors

/-! Large prime divisors inside each prescribed exponent progression. -/
namespace PierpontPrime.FactorWindows
open Finset

theorem value_coprime (a b : ℕ) : Nat.Coprime 6 (value (a+1) (b+1)) := by
  have e : value (a+1) (b+1) = 1+6*(2^a*3^b) := by unfold value; rw [pow_succ,pow_succ]; ring
  rw [e,Nat.coprime_add_mul_left_right]
  simp

theorem value_shift_lt (a b t : ℕ) (pos : 0<t) : value a b < value (a+t) (b+t) := by
  have e : 2^a*3^b * 6^t=2^(a+t)*3^(b+t) := by rw [show 6=2*3 by decide,mul_pow,pow_add,pow_add];ring
  have lt : 1<(6:ℕ)^t := one_lt_pow₀ (by decide) pos.ne'
  unfold value
  rw [← e]
  have h := Nat.mul_lt_mul_of_pos_left lt (show 0<2^a*3^b by positivity)
  omega

theorem fresh_in_progression (a b d B : ℕ) (hd : 0<d) :
    ∃ t p : ℕ, 0<t ∧ d ∣ t ∧ B<p ∧ p.Prime ∧ Nat.Coprime 6 p ∧
      p ∣ value (a+1+t) (b+1+t) := by
  classical
  let S := (range (B+1)).filter fun n => Nat.Coprime 6 n
  let Q := ∏ n ∈ S, n
  have copQ : Nat.Coprime 6 Q := Nat.Coprime.prod_right fun n hn => (mem_filter.mp hn).2
  have qpos : 0<Q := by
    apply prod_pos
    intro n hn
    have h : Nat.Coprime 6 n := (mem_filter.mp hn).2
    by_contra! bad
    have e : n=0 := by omega
    simp [e] at h
  let x := value (a+1) (b+1)
  let m := x*Q
  have cop : Nat.Coprime 6 m := (value_coprime a b).mul_right copQ
  have xpos : 0<x := by simp [x,value]
  let t := m.totient*d
  have tp : 0<t := Nat.mul_pos (Nat.totient_pos.mpr (Nat.mul_pos xpos qpos)) hd
  have e := shifted_value (a:=a+1) (b:=b+1) cop (dvd_mul_right m.totient d)
  obtain ⟨p,pr,dv,new,_⟩ := fresh_factor xpos (value_shift_lt (a+1) (b+1) t tp) e
  have cp : Nat.Coprime 6 p := Nat.Coprime.of_dvd_right dv (by
    simpa only [Nat.add_right_comm a 1 t,Nat.add_right_comm b 1 t] using value_coprime (a+t) (b+t))
  refine ⟨t,p,tp,dvd_mul_left d _,?_,pr,cp,dv⟩
  by_contra! small
  have mem : p∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),cp⟩
  exact new (Finset.dvd_prod_of_mem (fun n : ℕ => n) mem)

#print axioms PierpontPrime.FactorWindows.value_coprime
#print axioms PierpontPrime.FactorWindows.value_shift_lt
#print axioms PierpontPrime.FactorWindows.fresh_in_progression

end PierpontPrime.FactorWindows
