import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-! The complex logarithm modulo rational turns records a frequency up to roots of unity. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section

private def fullTurn : ℂ := 2*(Real.pi:ℂ)*Complex.I
private def turnLine : Submodule ℚ ℂ := Submodule.span ℚ {fullTurn}
abbrev FrequencySpace := ℂ ⧸ turnLine
def logClass (z : ℂ) : FrequencySpace := turnLine.mkQ (Complex.log z)

private theorem equal_exp_class {x y : ℂ} (e : Complex.exp x=Complex.exp y) :
    turnLine.mkQ x=turnLine.mkQ y := by
  obtain ⟨n,eq⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  apply (Submodule.Quotient.eq turnLine).mpr
  apply Submodule.mem_span_singleton.mpr
  refine ⟨(n:ℚ),?_⟩
  rw [eq]
  simp [Algebra.smul_def,fullTurn]

theorem logClass_mul {x y : ℂ} (hx : x≠0) (hy : y≠0) :
    logClass (x*y)=logClass x+logClass y := by
  unfold logClass
  rw [←map_add]
  apply equal_exp_class
  rw [Complex.exp_log (mul_ne_zero hx hy),Complex.exp_add,Complex.exp_log hx,Complex.exp_log hy]

theorem logClass_pow {x : ℂ} (hx : x≠0) (n : ℕ) : logClass (x^n)=n • logClass x := by
  induction n with
  | zero => simp [logClass]
  | succ n ih => rw [pow_succ,logClass_mul (pow_ne_zero _ hx) hx,ih,add_nsmul,one_nsmul]

theorem logClass_eq_iff_power {x y : ℂ} (hx : x≠0) (hy : y≠0) :
    logClass x=logClass y ↔ ∃ n : ℕ, 0<n ∧ x^n=y^n := by
  constructor
  · intro eq
    obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq turnLine).mp eq)
    refine ⟨q.den,q.den_pos,?_⟩
    have hden : (q.den:ℂ)*(q:ℂ)=(q.num:ℂ) := by exact_mod_cast q.den_mul_eq_num
    have hQ : (q:ℂ)*fullTurn=Complex.log x-Complex.log y := by simpa [Algebra.smul_def] using hq
    have e : Complex.exp ((q.den:ℂ)*Complex.log x)=Complex.exp ((q.den:ℂ)*Complex.log y) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨q.num,?_⟩
      change _ = _ + (q.num:ℂ)*fullTurn
      rw [←hden,mul_assoc,hQ]
      ring
    simpa only [Complex.exp_nat_mul,Complex.exp_log hx,Complex.exp_log hy] using e
  · rintro ⟨n,hn,eq⟩
    have same := congrArg logClass eq
    rw [logClass_pow hx,logClass_pow hy] at same
    have rational : (n:ℚ) • logClass x=(n:ℚ) • logClass y := by simpa only [Nat.cast_smul_eq_nsmul] using same
    have hnq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa [smul_smul,hnq] using congrArg (fun z : FrequencySpace => (n:ℚ)⁻¹ • z) rational

private theorem logClass_inv {x : ℂ} (hx : x≠0) : logClass x⁻¹ = -logClass x := by
  have eq := logClass_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx] at eq
  have one : logClass 1=0 := by simp [logClass]
  rw [one] at eq
  exact eq_neg_of_add_eq_zero_right eq.symm

theorem logClass_zpow {x : ℂ} (hx : x≠0) (m : ℤ) :
    logClass (x^m) = m • logClass x := by
  cases m with
  | ofNat n => simpa using logClass_pow hx n
  | negSucc n =>
    rw [zpow_negSucc,logClass_inv (pow_ne_zero _ hx),logClass_pow hx]
    simp

theorem logClass_div {x y : ℂ} (hx : x≠0) (hy : y≠0) :
    logClass (x/y)=logClass x-logClass y := by
  rw [div_eq_mul_inv,logClass_mul hx (inv_ne_zero hy),logClass_inv hy,sub_eq_add_neg]

/-- Rational dependence in the logarithm space gives exact multiplicative dependence
after an integer dilation. -/
theorem power_relation_of_span {x t : ℂ} (hx : x≠0) (ht : t≠0)
    (rel : logClass x ∈ Submodule.span ℚ {logClass t}) :
    ∃ b : ℕ, 0<b ∧ ∃ a : ℤ, x^b=t^a := by
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp rel
  have scaled := congrArg (fun z : FrequencySpace => (r.den:ℚ) • z) hr
  have hden : (r.den:ℚ)*r=(r.num:ℚ) := r.den_mul_eq_num
  have eq : logClass (t^r.num)=logClass (x^r.den) := by
    rw [logClass_zpow ht,logClass_pow hx]
    simpa only [smul_smul,hden,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul] using scaled
  obtain ⟨n,np,powers⟩ := (logClass_eq_iff_power (zpow_ne_zero _ ht) (pow_ne_zero _ hx)).mp eq
  refine ⟨r.den*n,Nat.mul_pos r.den_pos np,r.num*(n:ℤ),?_⟩
  simpa only [pow_mul,zpow_mul,zpow_natCast] using powers.symm

#print axioms power_relation_of_span

/-- A single sampling step resolves every root-of-unity coincidence in a finite spectrum. -/
theorem common_frequency_power (s : Finset ℂ) (nz : ∀ x ∈ s, x≠0) :
    ∃ D : ℕ, 0<D ∧ Set.InjOn logClass (↑(s.image (fun x => x^D)) : Set ℂ) := by
  classical
  let S := s.product s
  have witness (p : ℂ × ℂ) : ∃ n : ℕ, 0<n ∧
      (p∈S → logClass p.1=logClass p.2 → p.1^n=p.2^n) := by
    by_cases e : p∈S ∧ logClass p.1=logClass p.2
    · obtain ⟨a,b⟩ := Finset.mem_product.mp e.1
      obtain ⟨n,np,eq⟩ := (logClass_eq_iff_power (nz _ a) (nz _ b)).mp e.2
      exact ⟨n,np,fun _ _ => eq⟩
    · exact ⟨1,by decide,fun h eq => (e ⟨h,eq⟩).elim⟩
  choose e positive same using witness
  let D := ∏ p ∈ S, e p
  have dp : 0<D := Finset.prod_pos (fun p _ => positive p)
  refine ⟨D,dp,?_⟩
  intro x hx y hy eq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨n,np,powers⟩ := (logClass_eq_iff_power (pow_ne_zero _ (nz a ha)) (pow_ne_zero _ (nz b hb))).mp eq
  have lc := (logClass_eq_iff_power (nz a ha) (nz b hb)).mpr
    ⟨D*n,Nat.mul_pos dp np,by simpa only [pow_mul] using powers⟩
  have ab : (a,b)∈S := Finset.mem_product.mpr ⟨ha,hb⟩
  have base := same (a,b) ab lc
  obtain ⟨k,hk⟩ := (Finset.dvd_prod_of_mem e ab : e (a,b) ∣ D)
  change D=e (a,b)*k at hk
  change a^D=b^D
  rw [hk,pow_mul,pow_mul]
  exact congrArg (fun z : ℂ => z^k) base

#print axioms common_frequency_power

#print axioms logClass_eq_iff_power
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
