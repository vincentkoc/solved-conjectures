import HosoyaDicksonDivisorTests
import LucasFibonacciProgressionDivisors
import LucasFibonacciCongruenceClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Exact rank and coindex tests for prime divisors of the two Hosoya diagonals. -/
namespace Arxiv.«2211.10788».DicksonDivisors
open Polynomial

private lemma lift_trace {K : Type*} [Field K] [IsAlgClosed K] (x : K) :
    ∃ u : K, u ≠ 0 ∧ u + u⁻¹ = x := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (X^2-C x*X+1 : K[X])
    (by have h : (X^2-C x*X+1 : K[X]).degree = 2 := by compute_degree!
        rw [h]; decide)
  simp only [IsRoot.def, eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hu
  have h : u ≠ 0 := by rintro rfl; simp at hu
  refine ⟨u,h,?_⟩
  field_simp
  linear_combination hu

private lemma D_lift {K : Type*} [Field K] {u : K} (hu : u ≠ 0) (n : ℕ) :
    D n (u+u⁻¹) = u^n+(u^n)⁻¹ := by
  simpa [D,inv_pow] using dickson_one_one_eval_add_inv u u⁻¹ (mul_inv_cancel₀ hu) n

private lemma trace_two {K : Type*} [Field K] {v : K} (hv : v≠0) :
    v+v⁻¹=2 ↔ v=1 := by
  constructor
  · intro h
    field_simp at h
    have sq : (v-1)^2=0 := by linear_combination h
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp sq)
  · rintro rfl; norm_num

private lemma five_ne {p : ℕ} [Fact p.Prime] (h5 : p≠5) : (5:ZMod p) ≠ 0 := by
  exact_mod_cast (ZMod.natCast_eq_zero_iff 5 p).not.mpr
    (fun h => h5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h))

theorem base_two {p : ℕ} [Fact p.Prime] (h5 : p≠5) (n : ℕ) :
    D n (-3:ZMod p)=2 ↔ fibonacciStepRank p 1 ∣ n := by
  have h := congrArg (Int.castRingHom (ZMod p)) (trace_value n)
  simp only [map_D,map_neg,map_ofNat,map_add,map_mul,map_pow,map_one,
    Int.coe_castRingHom,Int.cast_natCast] at h
  rw [h, fibonacciStepRank_dvd_iff, one_mul, ← ZMod.natCast_eq_zero_iff]
  simp [five_ne h5]

private lemma rank_pos (p : ℕ) [Fact p.Prime] : 0 < fibonacciStepRank p 1 := by
  unfold fibonacciStepRank
  exact (Nat.find_spec (p:=fun t => 0<t ∧ p ∣ Nat.fib (1*t)) _).1

/-- The Fibonacci rank detects the entire Dickson trace orbit over the prime field. -/
theorem trace_orbit {p : ℕ} [Fact p.Prime] (h5 : p ≠ 5) (y : ZMod p) :
    (∃ n < fibonacciStepRank p 1, D n (-3 : ZMod p) = y) ↔
      D (fibonacciStepRank p 1) y = 2 := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  let z := fibonacciStepRank p 1
  let : NeZero z := ⟨(rank_pos p).ne'⟩
  obtain ⟨u,hu,hu'⟩ := lift_trace (f (-3))
  have pow_two (n : ℕ) : u^n=1 ↔ z∣n := by
    rw [← trace_two (pow_ne_zero n hu),← D_lift hu,hu',← map_D,
      ← (map_ofNat f 2), f.injective.eq_iff]
    exact base_two h5 n
  have root : IsPrimitiveRoot u z := ⟨(pow_two z).mpr dvd_rfl,fun n => (pow_two n).mp⟩
  obtain ⟨v,hv,hv'⟩ := lift_trace (f y)
  have test : D z y = 2 ↔ v^z=1 := by
    rw [← f.injective.eq_iff,map_D,map_ofNat,← hv',D_lift hv,trace_two (pow_ne_zero z hv)]
  rw [test]
  constructor
  · rintro ⟨n,_,eq⟩
    have ret : D z (D n (-3:ZMod p)) = 2 := by
      rw [D_comp_comm,(base_two h5 z).mpr dvd_rfl]
      simpa [one_add_one_eq_two] using (D_lift (K:=ZMod p) one_ne_zero n)
    exact test.mp (eq ▸ ret)
  · intro eq
    obtain ⟨n,lt,hn⟩ := root.eq_pow_of_pow_eq_one eq
    refine ⟨n,lt,f.injective ?_⟩
    rw [map_D,←hu',D_lift hu,hn,hv']

open Arxiv.«2211.10788».CongruenceClosure

/-- Reflection exchanges the divisors of the two diagonals, including the lower
counter starting at index two. -/
theorem same_prime_support (p : ℕ) [Fact p.Prime] :
    (∃ n, p ∣ lucasFibonacciSum n) ↔ ∃ m, p ∣ lowerNeighborAtAddTwo m := by
  constructor
  · rintro ⟨n,dv⟩
    let z := fibonacciStepRank p 1
    let h := (n+2)*z
    have big : n+2 ≤ h := Nat.le_mul_of_pos_right _ (rank_pos p)
    let m := h-(n+2)
    have ix : -((m+2:ℕ):ℤ)+(h:ℤ)=(n:ℤ) := by dsimp [m]; omega
    have fib : (Nat.fib h : ZMod p)=0 := by
      apply (ZMod.natCast_eq_zero_iff ..).mpr
      simpa only [one_mul] using (fibonacciStepRank_dvd_iff p 1 h).mp (dvd_mul_left ..)
    have unit : (Nat.fib (h+1):ZMod p) ≠ 0 := by
      intro hz
      have := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp fib)
        ((ZMod.natCast_eq_zero_iff ..).mp hz)
      rw [Nat.fib_coprime_fib_succ h] at this
      exact (Fact.out : p.Prime).not_dvd_one this
    have shift (v : ℤ) : (Int.fib (v+h) : ZMod p) =
        (Int.fib v : ZMod p)*(Nat.fib (h+1):ZMod p) := by
      rw [Int.fib_add,Int.fib_natCast,
        show (h:ℤ)+1=((h+1:ℕ):ℤ) by push_cast; rfl,Int.fib_natCast]
      push_cast
      simp [fib]
    have moved (v : ℤ) : (signed (v+h):ZMod p) =
        (signed v:ZMod p)*(Nat.fib (h+1):ZMod p) := by
      simp only [signed,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
      rw [show v+h+2=v+2+h by ring,shift,shift]
      ring
    have eq := moved (-((m+2:ℕ):ℤ))
    rw [ix,signed_nat,signed_lower] at eq
    push_cast at eq
    rw [(ZMod.natCast_eq_zero_iff ..).mpr dv] at eq
    refine ⟨m,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
    simpa [unit] using eq.symm
  · rintro ⟨m,dv⟩
    obtain ⟨n,he⟩ := signed_progression_hit p 1 0 (-((m+2:ℕ):ℤ))
    simp only [Nat.cast_zero,Nat.cast_one,one_mul,zero_add,signed_lower,Int.cast_mul,
      Int.cast_natCast,(ZMod.natCast_eq_zero_iff ..).mpr dv,mul_zero] at he
    exact ⟨n,(ZMod.natCast_eq_zero_iff ..).mp he⟩

private lemma D_two {R : Type*} [Field R] (n : ℕ) : D n (2:R)=2 := by
  simpa [one_add_one_eq_two] using (D_lift (K:=R) one_ne_zero n)

private lemma rank_shift {p : ℕ} [Fact p.Prime] (h5 : p≠5) (n : ℕ) :
    D (n+2*fibonacciStepRank p 1) (-3:ZMod p) = D n (-3:ZMod p) := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  obtain ⟨u,hu,hu'⟩ := lift_trace (f (-3))
  have er := congrArg f ((base_two h5 (fibonacciStepRank p 1)).mpr dvd_rfl)
  rw [map_D,map_ofNat,← hu',D_lift hu] at er
  have ret := (trace_two (pow_ne_zero _ hu)).mp er
  apply f.injective
  rw [map_D,map_D,← hu',D_lift hu,D_lift hu,pow_add,two_mul,pow_add,ret]
  simp

/-- Away from 5 and 11, one Dickson evaluation at the Fibonacci rank
decides whether a prime ever divides an upper value. -/
theorem upper_prime_divisor_iff {p : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11) :
    (∃ n, p∣lucasFibonacciSum n) ↔ D (fibonacciStepRank p 1) (27/11:ZMod p)=2 := by
  have u11 : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr
      (fun h => h11 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h))
  constructor
  · rintro ⟨n,dv⟩
    have eq := upper_trace_multiple n
    have hz := congrArg (Int.castRingHom (ZMod p)) eq
    simp only [map_sub,map_mul,map_ofNat,map_D,map_neg,Int.coe_castRingHom,Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff ..).mpr dv,mul_zero,zero_mul] at hz
    have tr : D n (-3:ZMod p)=27/11 := (eq_div_iff u11).mpr (by linear_combination hz)
    rw [←tr,D_comp_comm,(base_two h5 _).mpr dvd_rfl,D_two]
  · intro ht
    obtain ⟨n,_,hn⟩ := (trace_orbit h5 _).mpr ht
    let j := n+2*fibonacciStepRank p 1
    have jj : j-2+2=j := by dsimp [j]; have := rank_pos p; omega
    have tr : D (j-2+2) (-3:ZMod p)=27/11 := by rw [jj];exact (rank_shift h5 n).trans hn
    have hz := congrArg (Int.castRingHom (ZMod p)) (product_trace (j-2))
    simp only [map_sub,map_mul,map_ofNat,map_D,map_neg,map_pow,map_one,Int.coe_castRingHom,
      Int.cast_natCast,tr] at hz
    have zero : (11:ZMod p)*(27/11)-27=0 := by field_simp; ring
    rw [zero] at hz
    rcases (show (lucasFibonacciSum (j-2+2):ZMod p)=0 ∨ (lowerNeighborAtAddTwo (j-2):ZMod p)=0
      by simpa [five_ne h5] using hz.symm) with hu|hl
    · exact ⟨_,(ZMod.natCast_eq_zero_iff ..).mp hu⟩
    · exact (same_prime_support p).mpr ⟨_,(ZMod.natCast_eq_zero_iff ..).mp hl⟩

theorem lower_prime_divisor_iff {p : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11) :
    (∃ m, p∣lowerNeighborAtAddTwo m) ↔ D (fibonacciStepRank p 1) (27/11:ZMod p)=2 :=
  (same_prime_support p).symm.trans (upper_prime_divisor_iff h5 h11)

private abbrev tr {K : Type*} [Field K] (v : K) := v+v⁻¹

private lemma same_trace {K : Type*} [Field K] {a b : K} (ha : a≠0) (hb : b≠0) :
    tr a = tr b ↔ a=b ∨ a=b⁻¹ := by
  constructor
  · intro h
    change a+a⁻¹=b+b⁻¹ at h
    field_simp at h
    have prod : (a-b)*(a*b-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp prod with eq|eq
    · exact Or.inl (sub_eq_zero.mp eq)
    · exact Or.inr ((show a=b⁻¹ ↔ a*b=1 by rw [←one_div,eq_div_iff hb]).mpr (sub_eq_zero.mp eq))
  · rintro (rfl|rfl) <;> simp [tr,add_comm]

private def orient {K : Type*} [Field K] (b : Bool) (v : K) := if b then v⁻¹ else v
private def torusSize (p : ℕ) (b : Bool) := if b then p+1 else p-1

private lemma orient_pow {K : Type*} [Field K] (b : Bool) (v : K) (n : ℕ) :
    (orient b v)^n = orient b (v^n) := by cases b <;> simp [orient,inv_pow]

private lemma in_torus {K : Type*} [Field K] {p : ℕ} (hp : 0<p) (b : Bool) {v : K} (hv : v≠0) :
    v^(torusSize p b)=1 ↔ v^p=orient b v := by
  cases b with
  | false =>
    simp only [torusSize,orient,if_false,Bool.false_eq_true]
    have e : p=p-1+1 := by omega
    conv_rhs => lhs; rw [e,pow_succ]
    exact (mul_left_inj' hv).symm.trans (by simp)
  | true =>
    simp only [torusSize,orient,if_true,pow_succ]
    rw [←one_div,eq_div_iff hv]

private lemma prime_field_fixed {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (y : ZMod p) : (algebraMap (ZMod p) K y)^p = algebraMap (ZMod p) K y := by
  rw [←map_pow,ZMod.pow_card]

private lemma trace_orientation {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] [CharP K p] {v : K} (hv : v≠0) {y : ZMod p}
    (eq : tr v = algebraMap (ZMod p) K y) : v^p=v ∨ v^p=v⁻¹ := by
  apply (same_trace (pow_ne_zero p hv) hv).mp
  have h := congrArg (·^p) eq
  rw [prime_field_fixed] at h
  simpa [tr,add_pow_char,inv_pow,←eq] using h

private lemma descend_trace {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] [CharP K p] {v : K} {b : Bool} (h : v^p=orient b v) :
    ∃ x : ZMod p, algebraMap (ZMod p) K x = tr v := by
  have fix : (tr v)^p=tr v := by
    cases b <;> simp [tr,add_pow_char,inv_pow,h,orient,add_comm]
  obtain ⟨i,eq⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr fix)
  exact ⟨(i:ZMod p),by simpa using eq⟩

private lemma opposite {K : Type*} [Field K] {p : ℕ} {t d : K} (b : Bool) (k : ℕ)
    (ht : t^p=orient b t) (hd : d^p=orient (!b) d)
    (hit : d^k=t ∨ d^k=t⁻¹) : t=t⁻¹ := by
  have h : (d^k)^p=orient (!b) (d^k) := by rw [←pow_mul,Nat.mul_comm,pow_mul,hd,orient_pow]
  rcases hit with hit|hit <;> rw [hit] at h
  · rw [ht] at h
    cases b <;> simpa [orient,eq_comm] using h
  · rw [inv_pow,ht] at h
    cases b <;> simpa [orient,eq_comm] using h

/-- Every preimage of the first trace has a matching preimage of the second,
in the prime field itself. -/
def preimageTests (p : ℕ) : Prop := ∀ k : ℕ, (∃ x : ZMod p, D k x = -3) →
  ∃ y : ZMod p, 11 * D k y = 27

/-- The index of the Fibonacci multiplier in its split or norm-one torus. -/
noncomputable def coindex (p : ℕ) [Fact p.Prime] : ℕ :=
  let z := fibonacciStepRank p 1
  (if z ∣ p-1 then p-1 else p+1) / z

/-- The Fibonacci rank divides its torus order, and the full coindex supplies a source root. -/
theorem coindex_torus_data {p : ℕ} [Fact p.Prime] (h5 : p≠5) (h7 : p≠7) (h11 : p≠11) :
    (let z := fibonacciStepRank p 1; z ∣ (if z∣p-1 then p-1 else p+1)) ∧
    (∃ x : ZMod p, D (coindex p) x=-3) ∧
      ((∃ y : ZMod p, 11*D (coindex p) y=27) → D (fibonacciStepRank p 1) (27/11:ZMod p)=2) := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have hp : p.Prime := Fact.out
  have num {q : ℕ} (hq : q.Prime) (ne : p≠q) : (q:K)≠0 := by
    exact (CharP.cast_eq_zero_iff K p q).not.mpr (fun e => ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp e))
  have n5 : (5:K)≠0 := by exact_mod_cast num (q:=5) (by decide) h5
  have n7 : (7:K)≠0 := by exact_mod_cast num (q:=7) (by decide) h7
  have n11 : (11:K)≠0 := by exact_mod_cast num (q:=11) (by decide) h11
  obtain ⟨u,hu,eu⟩ := lift_trace (f (-3))
  obtain ⟨b,hb⟩ : ∃ b : Bool,u^p=orient b u := by
    rcases trace_orientation hu eu with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let t : K := (7*u+24)/11
  have src : u+u⁻¹=-3 := by simpa only [map_neg,map_ofNat] using eu
  have prod : (7*u+24)*(7*u⁻¹+24)=11^2 := by
    linear_combination 168*src + 49*(mul_inv_cancel₀ hu)
  have pair : t*((7*u⁻¹+24)/11)=1 := by
    dsimp [t]; rw [div_mul_div_comm,div_eq_one_iff_eq (mul_ne_zero n11 n11)]; simpa [sq] using prod
  have tinv : t⁻¹=(7*u⁻¹+24)/11 := inv_eq_of_mul_eq_one_right pair
  have ht : t≠0 := by intro eq; simp [eq] at pair
  have et : tr t = f (27/11) := by
    change t+t⁻¹=_
    rw [tinv,map_div₀,map_ofNat,map_ofNat]
    change (7*u+24)/11+(7*u⁻¹+24)/11=27/11
    rw [←add_div,div_left_inj' n11]
    linear_combination 7*src
  have distinct : t ≠ t⁻¹ := by
    intro h
    rw [tinv] at h
    have ueq : u=u⁻¹ := by
      change (7*u+24)/11=(7*u⁻¹+24)/11 at h
      simpa [n11,n7] using h
    have u2 : u^2=1 := by calc u^2=u*u⁻¹ := by rw [sq,←ueq]
                           _=1 := mul_inv_cancel₀ hu
    rcases sq_eq_one_iff.mp u2 with hu1|hu1
    · rw [hu1] at src; norm_num at src; exact n5 (by linear_combination src)
    · rw [hu1] at src; norm_num at src
      exact one_ne_zero (by linear_combination src)
  have ft : t^p=orient b t := by
    change frobenius K p t=_
    simp only [t,map_div₀,map_add,map_mul,map_ofNat,frobenius_def,hb]
    cases b <;> simp [orient,tinv,t]
  let M := torusSize p b
  have Mpos : 0<M := by have := hp.one_lt; cases b <;> simp_all [M,torusSize]
  have nz : (M:K) ≠ 0 := by
    dsimp [M,torusSize]
    cases b <;> simp [Nat.cast_sub hp.one_lt.le]
  let : NeZero (M:K) := ⟨nz⟩
  let : NeZero M := ⟨Mpos.ne'⟩
  obtain ⟨g,hg⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  have gn : g≠0 := hg.ne_zero Mpos.ne'
  have fg := (in_torus hp.pos b gn).mp hg.pow_eq_one
  let z := fibonacciStepRank p 1
  have ur (n : ℕ) : u^n=1 ↔ z∣n := by
    rw [←trace_two (pow_ne_zero n hu),←D_lift hu,eu,←map_D,←(map_ofNat f 2),f.injective.eq_iff]
    exact base_two h5 n
  have prim : IsPrimitiveRoot u z := ⟨(ur _).mpr dvd_rfl,fun n => (ur n).mp⟩
  have size : (if z ∣ p-1 then p-1 else p+1)=M := by
    cases b with
    | false =>
      have div : z∣p-1 := (ur _).mp ((in_torus hp.pos false hu).mpr hb)
      rw [if_pos div]; rfl
    | true =>
      apply if_neg
      intro div
      have eq := (in_torus hp.pos false hu).mp ((ur _).mpr div)
      have same : u=u⁻¹ := eq.symm.trans hb
      exact distinct (by rw [tinv,←same])
  obtain ⟨k,_,hk⟩ := hg.eq_pow_of_pow_eq_one ((in_torus hp.pos b hu).mpr hb)
  let c := M.gcd k
  have cdM : c∣M := Nat.gcd_dvd_left ..
  have ck : c∣k := Nat.gcd_dvd_right ..
  have zval : z=M/c := by
    rw [prim.eq_orderOf,←hk,(hg.isOfFinOrder Mpos.ne').orderOf_pow,←hg.eq_orderOf]
  have degree : coindex p=c := by
    change (if z∣p-1 then p-1 else p+1)/z=c
    rw [size,zval,Nat.div_div_self cdM Mpos.ne']
  refine ⟨?_,?_⟩
  · change z ∣ (if z∣p-1 then p-1 else p+1)
    rw [size]
    exact (ur _).mp ((in_torus hp.pos b hu).mpr hb)
  rw [degree]
  have fg' : (g^(k/c))^p=orient b (g^(k/c)) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,fg,orient_pow]
  obtain ⟨x,hx⟩ := descend_trace fg'
  constructor
  · refine ⟨x,f.injective ?_⟩
    rw [map_D,hx,D_lift (pow_ne_zero _ gn),←pow_mul,Nat.div_mul_cancel ck,hk,eu]
  rintro ⟨y,hy⟩
  obtain ⟨d,hd,ed⟩ := lift_trace (f y)
  have trhit : tr (d^c)=tr t := by
    change d^c+(d^c)⁻¹=tr t
    rw [←D_lift hd,ed,←map_D,et,map_div₀,map_ofNat,map_ofNat]
    apply (eq_div_iff n11).mpr
    have h := congrArg f hy
    rw [map_mul,map_ofNat,map_ofNat] at h
    linear_combination h
  have ft' : d^p=orient b d := by
    have hit := (same_trace (pow_ne_zero c hd) ht).mp trhit
    rcases trace_orientation hd ed with h|h
    · cases b with
      | false => exact h
      | true => exact False.elim (distinct (opposite true c ft h hit))
    · cases b with
      | true => exact h
      | false => exact False.elim (distinct (opposite false c ft h hit))
  have pow1 : (d^c)^z=1 := by
    rw [←pow_mul,zval,Nat.mul_div_cancel' cdM]
    exact (in_torus hp.pos b hd).mpr ft'
  apply f.injective
  rw [map_D,map_ofNat,←et,←trhit,D_lift (pow_ne_zero c hd),pow1]
  norm_num

private lemma coindex_seven [Fact (Nat.Prime 7)] : coindex 7=1 := by
  let z := fibonacciStepRank 7 1
  have hz : z∣8 := (fibonacciStepRank_dvd_iff 7 1 8).mpr (by decide)
  have small : ¬ z∣4 := fun h => (by decide : ¬ 7∣Nat.fib (1*4)) ((fibonacciStepRank_dvd_iff 7 1 4).mp h)
  have eq : z=8 := by
    have := Nat.le_of_dvd (by decide : 0<8) hz
    interval_cases z <;> norm_num at *
  change (if z∣7-1 then 7-1 else 7+1)/z=1
  rw [eq]; decide

/-- At an ordinary prime just one soluble equation over the prime field decides
divisibility. Its degree is the torus order divided by the Fibonacci rank. -/
theorem coindex_divisor_iff {p : ℕ} [Fact p.Prime] (h5 : p≠5) (h11 : p≠11) :
    (∃ n, p∣lucasFibonacciSum n) ↔ ∃ y : ZMod p, 11*D (coindex p) y=27 := by
  by_cases h7 : p=7
  · subst p
    refine iff_of_true ⟨4,by decide⟩ ⟨5,?_⟩
    rw [coindex_seven]
    simp only [D,dickson_one,eval_X]
    have h : (7:ZMod 7)=0 := by exact_mod_cast ZMod.natCast_self 7
    linear_combination 4*h
  obtain ⟨⟨x,hx⟩,back⟩ := (coindex_torus_data h5 h7 h11).2
  exact ⟨fun ⟨n,hd⟩ => ⟨_, upper_preimage hd _ x hx⟩,
    fun hy => (upper_prime_divisor_iff h5 h11).mpr (back hy)⟩

/-- Over every prime field the family of necessary preimage tests is complete. -/
theorem preimage_tests_iff (p : ℕ) [Fact p.Prime] :
    preimageTests p ↔ ∃ n, p ∣ lucasFibonacciSum n := by
  constructor
  · intro tests
    by_cases h5 : p=5
    · subst p; exact ⟨2,by decide⟩
    by_cases h7 : p=7
    · subst p; exact ⟨4,by decide⟩
    by_cases h11 : p=11
    · subst p
      obtain ⟨y,hy⟩ := tests 1 ⟨-3,by simp [D,dickson_one]⟩
      have bad : (11:ZMod 11)=0 := by exact_mod_cast ZMod.natCast_self 11
      rw [bad,zero_mul] at hy
      exact False.elim ((show ¬11∣27 by decide) ((ZMod.natCast_eq_zero_iff 27 11).mp (by exact_mod_cast hy.symm)))
    apply (coindex_divisor_iff h5 h11).mpr
    exact tests _ (coindex_torus_data h5 h7 h11).2.1
  · rintro ⟨n,hn⟩ k ⟨x,eq⟩
    exact ⟨_,upper_preimage hn k x eq⟩

#print axioms trace_orbit
#print axioms same_prime_support
#print axioms upper_prime_divisor_iff
#print axioms lower_prime_divisor_iff
#print axioms coindex_divisor_iff
#print axioms preimage_tests_iff
end Arxiv.«2211.10788».DicksonDivisors
