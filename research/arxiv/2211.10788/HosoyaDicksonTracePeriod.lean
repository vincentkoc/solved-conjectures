import HosoyaDicksonPrimeSupport

/-! Periodicity and stabilization of Dickson images at prime-power degrees. -/
namespace Arxiv.«2211.10788».PrimaryObstructions
open Polynomial DicksonDivisors
open scoped Classical
noncomputable section

def traceValue {K : Type*} [Field K] (u : K) := u + u⁻¹

theorem liftTrace {K : Type*} [Field K] [IsAlgClosed K] (x : K) :
    ∃ u : K, u ≠ 0 ∧ traceValue u = x := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root (X^2-C x*X+1 : K[X])
    (by have h : (X^2-C x*X+1 : K[X]).degree=2 := by compute_degree!
        rw [h]; decide)
  simp only [IsRoot.def,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_one] at hu
  have hn : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨u,hn,?_⟩
  dsimp [traceValue]
  field_simp
  linear_combination hu

theorem trace_eq {K : Type*} [Field K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    traceValue u = traceValue v ↔ u=v ∨ u=v⁻¹ := by
  constructor
  · intro h
    unfold traceValue at h
    field_simp at h
    have e : (u-v)*(u*v-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp e with eq|eq
    · exact Or.inl (sub_eq_zero.mp eq)
    · apply Or.inr
      rw [←one_div,eq_div_iff hv]
      exact sub_eq_zero.mp eq
  · rintro (rfl|rfl) <;> simp [traceValue,add_comm]

theorem eval_trace {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (n : ℕ) :
    D n (traceValue u) = traceValue (u^n) := by
  simpa only [D,traceValue,inv_pow] using dickson_one_one_eval_add_inv u u⁻¹ (mul_inv_cancel₀ hu) n

theorem frobenius_trace {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] [CharP K p] {u : K} (hu : u ≠ 0) {x : ZMod p}
    (hx : traceValue u = algebraMap (ZMod p) K x) : u^p=u ∨ u^p=u⁻¹ := by
  apply (trace_eq (pow_ne_zero _ hu) hu).mp
  have h := congrArg (·^p) hx
  rw [←map_pow,ZMod.pow_card] at h
  simpa [traceValue,add_pow_char,inv_pow,←hx] using h

def period (p : ℕ) := (p-1).lcm (p+1)

theorem period_pos {p : ℕ} (hp : p.Prime) : 0 < period p :=
  Nat.lcm_pos (by have := hp.one_lt; omega) (by omega)

theorem trace_order {p : ℕ} [hpr : Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] [CharP K p] {u : K} (hu : u ≠ 0) {x : ZMod p}
    (hx : traceValue u = algebraMap (ZMod p) K x) : orderOf u ∣ period p := by
  rcases frobenius_trace hu hx with plus|minus
  · have h : u^(p-1)=1 := by
      apply mul_right_cancel₀ hu
      rw [one_mul,←pow_succ,Nat.sub_add_cancel hpr.out.one_le,plus]
    exact (orderOf_dvd_of_pow_eq_one h).trans (Nat.dvd_lcm_left ..)
  · have h : u^(p+1)=1 := by rw [pow_succ,minus,inv_mul_cancel₀ hu]
    exact (orderOf_dvd_of_pow_eq_one h).trans (Nat.dvd_lcm_right ..)

/-- Every degree acts periodically on the entire prime field, whether a
given trace lifts to the split torus or to the norm-one torus. -/
theorem degree_congr {p m n : ℕ} [hp : Fact p.Prime] (h : m ≡ n [MOD period p]) (x : ZMod p) :
    D m x = D n x := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  obtain ⟨u,hu,hx⟩ := liftTrace (f x)
  have hd := trace_order hu hx
  have hfin : IsOfFinOrder u := by
    apply (isOfFinOrder_iff_pow_eq_one).mpr
    exact ⟨period p,period_pos hp.out,orderOf_dvd_iff_pow_eq_one.mp hd⟩
  have powers := hfin.pow_eq_pow_iff_modEq.mpr (h.of_dvd hd)
  apply f.injective
  rw [map_D,map_D,←hx,eval_trace hu,eval_trace hu,powers]

theorem compose (m n : ℕ) {R : Type*} [CommRing R] (x : R) : D (m*n) x=D m (D n x) := by
  simp only [D,dickson_one_one_mul,eval_comp]

private theorem exists_multiplier {L n k : ℕ} (hL : 0<L) (hd : n.gcd L ∣ k) :
    ∃ t : ℕ, n*t ≡ k [MOD L] := by
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨d,rfl⟩ := hd
  let z : ZMod L := (n.gcdA L : ZMod L)*d
  refine ⟨z.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have h := congrArg (Int.castRingHom (ZMod L)) (Nat.gcd_eq_gcd_ab n L)
  simp at h
  dsimp [z]
  rw [←mul_assoc]
  exact congrArg (·*(d:ZMod L)) h.symm

/-- A degree-gcd divisibility implies inclusion of Dickson images. -/
theorem image_inclusion {p n k : ℕ} [hp : Fact p.Prime] (h : n.gcd (period p) ∣ k)
    (x : ZMod p) : ∃ y : ZMod p, D n y=D k x := by
  obtain ⟨t,ht⟩ := exists_multiplier (period_pos hp.out) h
  exact ⟨D t x,(compose n t x).symm.trans (degree_congr ht x)⟩

theorem image_stabilizes {p l r e : ℕ} [hp : Fact p.Prime] (hl : l.Prime)
    (stop : ¬l^(r+1) ∣ period p) (x : ZMod p) : ∃ y : ZMod p, D (l^e) y=D (l^r) x := by
  apply image_inclusion
  obtain ⟨t,_,eq⟩ := (Nat.dvd_prime_pow hl).mp (Nat.gcd_dvd_left (l^e) (period p))
  rw [eq]
  apply pow_dvd_pow
  by_contra! big
  apply stop
  exact (pow_dvd_pow l big).trans (eq ▸ Nat.gcd_dvd_right (l^e) (period p))

#print axioms degree_congr
#print axioms image_inclusion
#print axioms image_stabilizes

end
end Arxiv.«2211.10788».PrimaryObstructions
