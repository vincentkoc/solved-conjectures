import Mathlib

/-! A negative Jacobi symbol on a norm quotient supplies a simultaneous prime nonresidue. -/
namespace HosoyaQuadraticWitness

private theorem negative_prime_factor (A : ℕ) {N : ℕ} (negative : jacobiSym A N = -1) :
    ∃ q : ℕ, q.Prime ∧ q∣N ∧ jacobiSym A q = -1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have large : 1<N := by
      by_contra! small
      interval_cases N <;> simp at negative
    let q := N.minFac
    have pr : q.Prime := Nat.minFac_prime (by omega)
    have dv : q∣N := Nat.minFac_dvd N
    obtain ⟨k,hk⟩ := dv
    have kp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ (by omega : 0<N))
    have kl : k<N := by rw [hk];nlinarith only [Nat.mul_le_mul_right k pr.two_le,kp]
    have sym := jacobiSym.mul_right' A pr.ne_zero kp.ne'
    rw [hk,sym] at negative
    rcases jacobiSym.trichotomy A q with h|h|h
    · simp [h] at negative
    · obtain ⟨r,rp,rd,rn⟩ := ih k kl (by simpa only [h,one_mul] using negative)
      exact ⟨r,rp,rd.trans (by rw [hk];exact dvd_mul_left k q),rn⟩
    · exact ⟨q,pr,⟨k,hk⟩,h⟩

private theorem divides_coordinates {q D : ℕ} (pr : q.Prime) (bad : jacobiSym D q = -1)
    {x y : ℤ} (dv : (q:ℤ)∣x^2-(D:ℤ)*y^2) : (q:ℤ)∣x ∧ (q:ℤ)∣y := by
  let : Fact q.Prime := ⟨pr⟩
  have nonsq : ¬IsSquare ((D:ℤ):ZMod q) := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp bad
  have eq : (x:ZMod q)^2=(D:ZMod q)*(y:ZMod q)^2 := by
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (x^2-(D:ℤ)*y^2) q).mpr dv
    push_cast at z
    exact sub_eq_zero.mp z
  have yz : (y:ZMod q)=0 := by
    by_contra ne
    apply nonsq
    refine ⟨x/(y:ZMod q),?_⟩
    push_cast
    rw [←pow_two,div_pow,eq,mul_div_cancel_right₀ _ (pow_ne_zero _ ne)]
  have xz : (x:ZMod q)=0 := by
    rw [yz,zero_pow (by decide),mul_zero] at eq
    exact pow_eq_zero_iff (by decide) |>.mp eq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp xz,(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp yz⟩

theorem norm_prime_descent {A B p : ℕ} (prime : p.Prime)
    (negB : jacobiSym B p = -1) (N : ℕ) (np : 0<N) (cop : N.Coprime B)
    (character : jacobiSym A N = -1) (form : ∃ x y : ℤ,(p:ℤ)*N=x^2-(A*B:ℕ)*y^2) :
    ∃ q : ℕ, q∣N ∧ q.Prime ∧ jacobiSym A q = -1 ∧ jacobiSym B q = -1 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨q,pr,dv,negative⟩ := negative_prime_factor A character
    by_cases same : q=p
    · exact ⟨q,dv,pr,negative,same ▸ negB⟩
    by_cases target : jacobiSym B q = -1
    · exact ⟨q,dv,pr,negative,target⟩
    have one : jacobiSym B q=1 := by
      rcases jacobiSym.trichotomy B q with z|z|z
      · have c := cop.coprime_dvd_left dv
        have := jacobiSym.eq_zero_iff.mp z
        simp only [Int.gcd_natCast_natCast] at this
        exact (this.2 c.symm).elim
      all_goals omega
    have bad : jacobiSym (A*B:ℕ) q = -1 := by
      rw [Nat.cast_mul,jacobiSym.mul_left,negative,one,mul_one]
    obtain ⟨x,y,hxy⟩ := form
    have div : (q:ℤ)∣x^2-(A*B:ℕ)*y^2 := by rw [←hxy];exact dvd_mul_of_dvd_right (by exact_mod_cast dv) _
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := divides_coordinates pr bad div
    let Q := q^2
    have qp : 0<Q := pow_pos pr.pos _
    have normEq : (p:ℤ)*N=(Q:ℤ)*(a^2-(A*B:ℕ)*b^2) := by rw [hxy,ha,hb];dsimp [Q];ring
    have dn : Q∣p*N := by exact_mod_cast (show (Q:ℤ)∣(p*N:ℕ) by
      exact ⟨_,by push_cast;exact normEq⟩)
    have cp : Q.Coprime p := (pr.coprime_iff_not_dvd.mpr
      (fun hd => same ((Nat.prime_dvd_prime_iff_eq pr prime).mp hd))).pow_left _
    obtain ⟨k,hk⟩ := cp.dvd_of_dvd_mul_left dn
    have kp : 0<k := Nat.pos_of_mul_pos_left (hk ▸ np)
    have lower : k<N := by
      have big : 2≤Q := by dsimp [Q];nlinarith only [pr.two_le,sq_nonneg (q-1:ℤ)]
      rw [hk];nlinarith only [Nat.mul_le_mul_right k big,kp]
    have reduced : (p:ℤ)*k=a^2-(A*B:ℕ)*b^2 := by
      apply mul_left_cancel₀ (show (Q:ℤ)≠0 by exact_mod_cast qp.ne')
      rw [hk,Nat.cast_mul] at normEq
      linear_combination normEq
    have neg : jacobiSym A k = -1 := by
      rw [hk,jacobiSym.mul_right' _ qp.ne' kp.ne',show Q=q*q by simp [Q,pow_two],
        jacobiSym.mul_right' _ pr.ne_zero pr.ne_zero,negative] at character
      simpa using character
    have dk : k∣N := by rw [hk];exact dvd_mul_left k Q
    have ck := cop.coprime_dvd_left dk
    obtain ⟨r,rl,rp,ra,rb⟩ := ih k lower kp ck neg ⟨a,b,reduced⟩
    exact ⟨r,rl.trans dk,rp,ra,rb⟩

#print axioms norm_prime_descent
end HosoyaQuadraticWitness
