import HosoyaAlmostPrimeParameters

/-! Fixed factor budgets in a residue class. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open scoped ArithmeticFunction.Omega
open ArithmeticFunction

/-- A class contains unbounded integers with exactly k prime factors precisely when its
forced gcd leaves a prime factor available. -/
theorem unbounded_class_iff {s z k : ℕ} (hz : 0 < z) :
    (∀ B : ℕ, ∃ n > B, Nat.IsAlmostPrime k n ∧ n ≡ s [MOD z]) ↔ Ω (s.gcd z) < k := by
  let g := s.gcd z
  have gp : 0 < g := Nat.gcd_pos_of_pos_right s hz
  have gs : g ∣ s := Nat.gcd_dvd_left ..
  have gz : g ∣ z := Nat.gcd_dvd_right ..
  constructor
  · intro h
    obtain ⟨n,big,nk,cls⟩ := h g
    have dv : g ∣ n := by change s.gcd z ∣ n; rw [← cls.gcd_eq]; exact Nat.gcd_dvd_left ..
    exact (AlmostPrimeClosure.factors_lt_of_proper_dvd nk.1 dv big).trans_eq nk.2
  · intro budget B
    let Z := z/g
    let h := k-Ω g-1
    have gap : Ω g+h+1=k := by dsimp [h,g] at *; omega
    have zp : 0<Z := Nat.div_pos (Nat.le_of_dvd hz gz) gp
    have cop : (s/g).Coprime Z := Nat.coprime_div_gcd_div_gcd gp
    obtain ⟨p,_,pp,one⟩ := Nat.forall_exists_prime_gt_and_modEq 0 zp.ne' (Nat.coprime_one_left Z)
    obtain ⟨q,large,qp,cls⟩ := Nat.forall_exists_prime_gt_and_modEq B zp.ne' cop
    let n := g*(p^h*q)
    have pq : 0 < p^h*q := Nat.mul_pos (pow_pos pp.pos _) qp.pos
    have qle : q≤n := (Nat.le_mul_of_pos_left q (pow_pos pp.pos h)).trans
      (Nat.le_mul_of_pos_left _ gp)
    refine ⟨n,large.trans_le qle,⟨(Nat.mul_pos gp pq).ne',?_⟩,?_⟩
    · simp only [n,cardFactors_mul gp.ne' pq.ne',
        cardFactors_mul (pow_ne_zero h pp.ne_zero) qp.ne_zero,cardFactors_apply_prime_pow pp,
        cardFactors_apply_prime qp]
      omega
    · have ap : p^h*q ≡ s/g [MOD Z] := by simpa using (one.pow h).mul cls
      have lift := ap.mul_left' g
      simpa only [n,Z,Nat.mul_div_cancel' gz,Nat.mul_div_cancel' gs] using lift

#print axioms unbounded_class_iff
end Arxiv.«2211.10788».AlmostPrimeSupport
