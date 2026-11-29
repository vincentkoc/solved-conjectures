import LucasFibonacciHalfIndexCertificates

/-! Divisibility of each prime factor's predecessor by a certified order. -/
namespace Arxiv.«2211.10788».HalfIndexOrder
noncomputable section

theorem certificate_of_prime {N J : ℕ} (pr : N.Prime) (div : J∣N-1) : HasOrderCertificate N J := by
  let : Fact N.Prime := ⟨pr⟩
  obtain ⟨a,ha,haq⟩ := reverse_lucas_primality N pr
  obtain ⟨r,hr⟩ := div
  refine ⟨a^r,?_,?_⟩
  · rw [←pow_mul,mul_comm r J,←hr,ha]
  · intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    rw [←pow_mul,←Nat.mul_div_assoc r qd,mul_comm r J,←hr]
    exact haq q qp (qd.trans ⟨r,hr⟩)

theorem certificate_dvd_pred {N J p : ℕ} (pos : 0<J) (cert : HasOrderCertificate N J)
    (pr : p.Prime) (div : p∣N) : J∣p-1 := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨b,hb,hunit⟩ := cert
  let red := ZMod.castHom div (ZMod p)
  have pow : (red b)^J=1 := by rw [←map_pow,hb,map_one]
  have nz : red b≠0 := by
    intro h
    rw [h,zero_pow pos.ne'] at pow
    exact zero_ne_one pow
  have exactOrder : orderOf (red b)=J := by
    apply orderOf_eq_of_pow_and_pow_div_prime pos pow
    intro q qp qd small
    have u := (hunit q (Nat.mem_primeFactors.mpr ⟨qp,qd,pos.ne'⟩)).map red
    rw [map_sub,map_pow,map_one,small,sub_self] at u
    exact not_isUnit_zero u
  exact exactOrder ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

#print axioms certificate_of_prime
#print axioms certificate_dvd_pred
end
end Arxiv.«2211.10788».HalfIndexOrder
