import HosoyaPrimaryTowerBounds
import Mathlib.Data.Nat.Factorization.Induction

/-! Coprime Dickson preimages of a regular trace over a prime field. -/
namespace Arxiv.«2211.10788».DicksonDivisors
open PrimaryObstructions
open scoped Classical
noncomputable section

private theorem combine_roots {G : Type*} [CommGroup G] {a b : ℕ} (cop : a.Coprime b)
    {u r s : G} (ra : r^a=u) (sb : s^b=u) : ∃ w : G, w^(a*b)=u := by
  let A := a.gcdA b
  let B := a.gcdB b
  have bez : (b:ℤ)*B+(a:ℤ)*A=1 := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [cop.gcd_eq_one,Nat.cast_one] at h
    exact (add_comm ..).trans h.symm
  have cross (z : G) (c : ℤ) (m n : ℕ) : (z^c)^(m*n)=(z^m)^(n*c) := by
    rw [←zpow_natCast,←zpow_natCast z m,←zpow_mul,←zpow_mul]
    push_cast
    congr 1
    ring
  refine ⟨r^B*s^A,?_⟩
  rw [mul_pow,cross r B a b,Nat.mul_comm a b,cross s A b a,ra,sb,←zpow_add,bez,zpow_one]

private theorem torus_iff {K : Type*} [Field K] {p : ℕ} (pos : 0<p) {w : K} (nw : w≠0) (split : Bool) :
    w^(if split then p-1 else p+1)=1 ↔ w^p=(if split then w else w⁻¹) := by
  cases split
  · simp only [Bool.false_eq_true,if_false,pow_succ]
    rw [←one_div,eq_div_iff nw]
  · simp only [if_true]
    conv_rhs => lhs; rw [show p=p-1+1 by omega,pow_succ]
    exact (mul_left_inj' nw).symm.trans (by simp)

private theorem signed_root {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra (ZMod p) K] [CharP K p] {u : K} (nu : u≠0) {t : ZMod p} (trace : traceValue u=algebraMap (ZMod p) K t)
    (n : ℕ) (root : ∃ x : ZMod p, D n x=t) :
    ∃ w : K, w≠0 ∧ w^n=u ∧ (w^p=w ∨ w^p=w⁻¹) := by
  let f := algebraMap (ZMod p) K
  obtain ⟨x,hx⟩ := root
  obtain ⟨d,nd,hd⟩ := liftTrace (f x)
  have hit : traceValue (d^n)=traceValue u := by rw [←eval_trace nd,hd,←map_D,hx,trace]
  rcases (trace_eq (pow_ne_zero _ nd) nu).mp hit with e|e
  · exact ⟨d,nd,e,frobenius_trace nd hd⟩
  · refine ⟨d⁻¹,inv_ne_zero nd,by rw [inv_pow,e,inv_inv],?_⟩
    have tr : traceValue d⁻¹=f x := by simpa only [traceValue,inv_inv,add_comm] using hd
    exact frobenius_trace (inv_ne_zero nd) tr

private theorem coorient {K : Type*} [Field K] {w u : K} {n p : ℕ} (h : w^n=u)
    (reg : u≠u⁻¹) (one : w^p=w ∨ w^p=w⁻¹) :
    w^p=if u^p=u then w else w⁻¹ := by
  classical
  have pow : (w^p)^n=u^p := by rw [←pow_mul,Nat.mul_comm,pow_mul,h]
  rcases one with f|f
  · rw [f,h] at pow
    rw [if_pos pow.symm,f]
  · rw [f,inv_pow,h] at pow
    rw [if_neg (fun eq => reg (eq.symm.trans pow.symm)),f]

theorem coprime_preimages {p a b : ℕ} [hp : Fact p.Prime] (cop : a.Coprime b) {t : ZMod p}
    (pos : t≠2) (neg : t≠ -2) (ha : ∃ x, D a x=t) (hb : ∃ x, D b x=t) :
    ∃ x, D (a*b) x=t := by
  classical
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  obtain ⟨u,nu,hu⟩ := liftTrace (f t)
  have reg : u≠u⁻¹ := by
    intro eq
    have sq : u^2=1 := calc
      u^2=u*u⁻¹ := by rw [pow_two,←eq]
      _=1 := mul_inv_cancel₀ nu
    rcases sq_eq_one_iff.mp sq with e|e
    · apply pos; apply f.injective; rw [map_ofNat,←hu,e]; norm_num [traceValue]
    · apply neg; apply f.injective; rw [map_neg,map_ofNat,←hu,e]; norm_num [traceValue]
  let split := decide (u^p=u)
  let M := if split then p-1 else p+1
  have member {w : K} (nw : w≠0) {n : ℕ} (eq : w^n=u) (or : w^p=w ∨ w^p=w⁻¹) : w^M=1 :=
    (torus_iff hp.out.pos nw split).mpr (by simpa [split] using coorient eq reg or)
  obtain ⟨r,nr,ra,fr⟩ := signed_root nu hu a ha
  obtain ⟨s,ns,sb,fs⟩ := signed_root nu hu b hb
  let R : rootsOfUnity M K := ⟨Units.mk0 r nr,(mem_rootsOfUnity' ..).mpr (member nr ra fr)⟩
  let S : rootsOfUnity M K := ⟨Units.mk0 s ns,(mem_rootsOfUnity' ..).mpr (member ns sb fs)⟩
  have rs : R^a=S^b := by apply Subtype.ext; apply Units.ext; exact ra.trans sb.symm
  obtain ⟨w,hw⟩ := combine_roots cop (u:=R^a) rfl rs.symm
  let z : K := (w.val : K)
  have nz : z≠0 := w.val.ne_zero
  have wz : z^(a*b)=u := (congrArg (fun c : rootsOfUnity M K => (c.val:K)) hw).trans ra
  have fz := (torus_iff hp.out.pos nz split).mp ((mem_rootsOfUnity' ..).mp w.property)
  have fix : (traceValue z)^p=traceValue z := by
    change (z+z⁻¹)^p=z+z⁻¹
    rw [add_pow_char,inv_pow,fz]
    by_cases h : split=true
    · rw [if_pos h]
    · rw [if_neg h,inv_inv,add_comm]
  obtain ⟨i,eq⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr fix)
  refine ⟨(i:ZMod p),f.injective ?_⟩
  rw [map_D,show f (i:ZMod p)=traceValue z by simpa [f] using eq,eval_trace nz,wz,hu]

#print axioms coprime_preimages
end
end Arxiv.«2211.10788».DicksonDivisors
