import Green33CoverCountingCertificate
import Green33CoverCountingOrder
import Green33CoverCountingWords
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Counting partial orderings and cancelling their factorials
-/

/-! Counting extensions with a prescribed absolute container size and leakage. -/
open Finset
namespace Green33AbsoluteCounting
open Green33CoverCounting
variable {G : Type*} [Fintype G] [DecidableEq G]

/-- An exceptional letter costs only the ratio of the ambient order to the
container bound. This charge changes as the known prefix grows. -/
theorem completions_card_le (X : Finset G) (M b d Q : ℕ) (sz : X.card≤M) (mp : 0<M)
    (qpos : 0<Q) (qcap : Fintype.card G/M≤Q) :
    (completions X b (b-d)).card ≤ (4*M)^b*Q^d := by
  let N := Fintype.card G
  by_cases high : M≤N
  · let q := N/M
    have qp : 0<q := Nat.div_pos high mp
    have sm : q*X.card ≤ N := (Nat.mul_le_mul_left q sz).trans (Nat.div_mul_le_self ..)
    have bound := completion_count q qp X sm b (b-d)
    have lt : N < (q+1)*M := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self q)
    have nq : 2*N ≤ (4*M)*q := by nlinarith [Nat.mul_le_mul_right M (show 1≤q from qp)]
    have qN : q≤Q := qcap
    have pow : q^(min b d)≤Q^d := (Nat.pow_le_pow_left qN _).trans (Nat.pow_le_pow_right qpos (min_le_right ..))
    have result : (completions X b (b-d)).card*q^b ≤ ((4*M)^b*Q^d)*q^b := by
      calc
        _ = (completions X b (b-d)).card*q^(b-d)*q^(min b d) := by rw [mul_assoc,←pow_add];congr 2;omega
        _ ≤ (2*N)^b*Q^d := Nat.mul_le_mul bound pow
        _ ≤ ((4*M)*q)^b*Q^d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left nq b)
        _ = _ := by rw [mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right result (Nat.pow_pos qp)
  · have w : (completions X b (b-d)).card≤N^b := by simpa [N] using card_le_univ (completions X b (b-d))
    exact (w.trans (Nat.pow_le_pow_left (by omega : N≤4*M) b)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos qpos))

#print axioms completions_card_le
end Green33AbsoluteCounting

/-! Count all injective partial orderings that can extend to a qualifying set. -/
open Finset Green33CoverCounting
namespace Green33AbsoluteCounting
variable {G : Type*} [Fintype G] [DecidableEq G]

noncomputable def prefixes (F : Finset (Finset G)) (r : ℕ) : Finset (Fin r→G) := by
  classical exact univ.filter fun f => Function.Injective f ∧ ∃ A∈F,∀ j,f j∈A

theorem orderings_le (F : Finset (Finset G)) (k : ℕ) (sz : ∀ A∈F,A.card=k) :
    F.card*k.factorial ≤ (prefixes F k).card := by
  classical
  let W (_u : Fin 0→G) := prefixes F k
  have acc (A : Finset G) (ha : A∈F) (e : (Fin 0⊕Fin k)≃A) :
      (fun j => (e (.inr j)).val) ∈ W (fun i => (e (.inl i)).val) :=
    mem_filter.mpr ⟨mem_univ _,⟨fun i j eq => Sum.inr.inj (e.injective (Subtype.ext eq)),A,ha,fun j => (e (.inr j)).property⟩⟩
  simpa [W] using ordered_sets_bound F (s:=0) (r:=k) (by simpa using sz) W acc

theorem prefixes_trivial (F : Finset (Finset G)) (r : ℕ) :
    (prefixes F r).card ≤ (Fintype.card G)^r := by simpa using card_le_univ (prefixes F r)

/-- The prefix selects a dictionary. At most N^t lists of anchors can choose
containers in that dictionary. Each suffix word has at most d exceptions. -/
theorem split_count (F : Finset (Finset G)) (s b t M d Q : ℕ) (mp : 0<M)
    (qpos : 0<Q) (qcap : Fintype.card G/M≤Q)
    (X : (Fin s→G) → (Fin t→G) → Finset G)
    (certificate : ∀ f∈prefixes F (s+b), ∃ p : Fin t→G,
      let u (i : Fin s) := f (i.castAdd b)
      let v (j : Fin b) := f (j.natAdd s)
      (X u p).card≤M ∧ b-d≤(inside (X u p) v).card) :
    (prefixes F (s+b)).card ≤ (prefixes F s).card*
      ((Fintype.card G)^t*(4*M)^b*Q^d) := by
  classical
  let D (u : Fin s→G) := univ.filter fun p : Fin t→G => (X u p).card≤M
  let W (u : Fin s→G) := (D u).biUnion fun p => completions (X u p) b (b-d)
  let target := Σ u : prefixes F s, W u.val
  have ok (f : prefixes F (s+b)) : (fun i : Fin s => f.val (i.castAdd b)) ∈ prefixes F s := by
    obtain ⟨inj,A,ha,all⟩ := (mem_filter.mp f.property).2
    exact mem_filter.mpr ⟨mem_univ _,fun i j h => Fin.ext (congrArg (fun z : Fin (s+b) => z.val) (inj h)),A,ha,fun i => all _⟩
  let code (f : prefixes F (s+b)) : target :=
    ⟨⟨fun i => f.val (i.castAdd b),ok f⟩,⟨fun j => f.val (j.natAdd s),by
      obtain ⟨p,sz,inside⟩ := certificate f.val f.property
      exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,sz⟩,mem_filter.mpr ⟨mem_univ _,inside⟩⟩⟩⟩
  have inj : Function.Injective code := by
    intro f g eq
    apply Subtype.ext
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact congrArg (fun z : target => z.1.val i) eq
    · exact congrArg (fun z : target => z.2.val i) eq
  have row (u : Fin s→G) :
      (W u).card ≤ (Fintype.card G)^t*(4*M)^b*Q^d := by
    calc
      _ ≤ ∑ p∈D u,(completions (X u p) b (b-d)).card := card_biUnion_le
      _ ≤ ∑ _p∈D u,(4*M)^b*Q^d := sum_le_sum fun p hp => completions_card_le (X u p) M b d Q (mem_filter.mp hp).2 mp qpos qcap
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
        rw [mul_assoc]
        apply Nat.mul_le_mul_right
        simpa using card_le_univ (D u)
  have bd := Fintype.card_le_of_injective code inj
  simp only [target,Fintype.card_sigma,Fintype.card_coe] at bd
  exact bd.trans (by simpa using sum_le_sum (s:=univ) (fun p (_ : p∈(univ:Finset (prefixes F s))) => row p.val))

#print axioms orderings_le
#print axioms prefixes_trivial
#print axioms split_count
end Green33AbsoluteCounting

/-! Extension bounds from containers specified by an unordered prefix. -/
open Finset Green33CoverCounting
namespace Green33AbsoluteCounting
variable {G : Type*} [Fintype G] [DecidableEq G]

theorem prefix_block (F : Finset (Finset G)) (s b t M d Q : ℕ) (mp : 0<M)
    (qpos : 0<Q) (qcap : Fintype.card G/M≤Q)
    (dict : Finset G → (Fin t→G) → Finset G)
    (cert : ∀ A∈F,∀ S⊆A,S.card=s → ∃ p, (dict S p).card≤M ∧ ((A\S)\dict S p).card≤d) :
    (prefixes F (s+b)).card ≤ (prefixes F s).card*
      ((Fintype.card G)^t*(4*M)^b*Q^d) := by
  classical
  apply split_count _ _ _ _ _ _ Q mp qpos qcap (fun u p => dict (seedSet u) p)
  intro f hf
  obtain ⟨inj,A,mem,contains⟩ := (mem_filter.mp hf).2
  let u (i : Fin s) := f (i.castAdd b)
  let v (j : Fin b) := f (j.natAdd s)
  let S := seedSet u
  have ui : Function.Injective u := fun i j h => Fin.ext (congrArg (fun z : Fin (s+b) => z.val) (inj h))
  have vi : Function.Injective v := by
    intro i j h
    have eq := congrArg (fun z : Fin (s+b) => z.val) (inj h)
    apply Fin.ext
    exact Nat.add_left_cancel eq
  have sz : S.card=s := by simp [S,seedSet,card_image_of_injective _ ui]
  have sub : S⊆A := by
    intro x hx;obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact contains _
  obtain ⟨p,small,saved⟩ := cert A mem S sub sz
  let X := dict S p
  have missed : (univ\inside X v).image v⊆(A\S)\X := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨contains _,?_⟩,fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
    intro hit
    obtain ⟨i,_,eq⟩ := mem_image.mp hit
    have bad := congrArg (fun z : Fin (s+b) => z.val) (inj eq)
    change i.val=s+j.val at bad
    omega
  have extra := (card_le_card missed).trans saved
  rw [card_image_of_injective _ vi] at extra
  have total := card_sdiff_add_card_eq_card (subset_univ (inside X v))
  rw [card_univ,Fintype.card_fin] at total
  exact ⟨p,small,show b-d≤(inside X v).card by omega⟩

#print axioms prefix_block
end Green33AbsoluteCounting

/-! A prefix count in which fourth powers of the preceding prefix length
are paid for by the factorial of the final ordering. -/
namespace Green33AbsoluteCounting

private theorem factorial_block (r s : ℕ) (sr : s≤r) :
    r.factorial ≤ s.factorial*r^(r-s) := by
  have rs : r-s≤r := Nat.sub_le ..
  calc
    _ = s.factorial*r.descFactorial (r-s) := by
      simpa only [Nat.sub_sub_self sr] using (Nat.factorial_mul_descFactorial rs).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow ..)

/-- A weighted doubling estimate for prefix families. The exceptional early
prefixes are charged once, independently of the number of subsequent blocks. -/
theorem weighted_prefix_recursion (P : ℕ→ℕ) (k D start E : ℕ)
    (base : ∀ r≤k, r≤2*start+1 → P r*r.factorial^4 ≤ E*(81*D)^r)
    (step : ∀ r≤k, 2*start+1<r →
      P r*(r/2)^ (4*(r-r/2)) ≤ P (r/2)*D^(r-r/2)) :
    P k*k.factorial^4 ≤ E*(81*D)^k := by
  suffices all : ∀ r≤k,P r*r.factorial^4 ≤ E*(81*D)^r from all _ le_rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rk
    by_cases small : r≤2*start+1
    · exact base r rk small
    · let s := r/2
      let b := r-s
      have sp : 0<s := by dsimp [s];omega
      have sr : s<r := by dsimp [s];omega
      have rb : r=s+b := by dsimp [b];omega
      have triple : r≤3*s := by dsimp [s];omega
      have fac := (factorial_block r s sr.le).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left triple b))
      have next := step r rk (by omega)
      change P r*s^(4*b) ≤ P s*D^b at next
      have hold := ih s sr (sr.le.trans rk)
      have rearr : P r*(s.factorial*(3*s)^b)^4 =
          (P r*s^(4*b))*(s.factorial^4*81^b) := by
        have ep : ((3:ℕ)^b)^4=81^b := by rw [←pow_mul,Nat.mul_comm b 4,pow_mul];norm_num
        have es : (s^b)^4=s^(4*b) := by rw [←pow_mul,Nat.mul_comm]
        simp only [mul_pow,ep,es]
        ring
      calc
        _ ≤ P r*(s.factorial*(3*s)^b)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fac 4)
        _ = _ := rearr
        _ ≤ (P s*D^b)*(s.factorial^4*81^b) := Nat.mul_le_mul_right _ next
        _ = (P s*s.factorial^4)*(81*D)^b := by rw [mul_pow];ring
        _ ≤ (E*(81*D)^s)*(81*D)^b := Nat.mul_le_mul_right _ hold
        _ = _ := by rw [mul_assoc,←pow_add,←rb]

/-- Passing from all k! orderings to sets absorbs the remaining factorial
using the exponential series. -/
theorem count_from_orderings (C k B : ℕ)
    (ord : C*k.factorial^5 ≤ 2^k*(B*k^5)^k) :
    (C:ℝ) ≤ (2*B*(Real.exp 1)^5 : ℝ)^k := by
  have kp : (0:ℝ)<k.factorial := by exact_mod_cast k.factorial_pos
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k (α:=ℝ)) k
  have e : (k:ℝ)^k ≤ (Real.exp 1)^k*k.factorial := by
    rw [←Real.exp_nat_mul, mul_one]
    exact (div_le_iff₀ kp).mp h
  have bd : (C:ℝ)*(k.factorial:ℝ)^5 ≤ 2^k*((B:ℝ)*(k:ℝ)^5)^k := by exact_mod_cast ord
  apply le_of_mul_le_mul_right (a:=(k.factorial:ℝ)^5) _ (pow_pos kp 5)
  calc
    _ ≤ _ := bd
    _ = (2*(B:ℝ))^k*((k:ℝ)^k)^5 := by simp only [mul_pow,←pow_mul]; rw [Nat.mul_comm k 5];ring
    _ ≤ (2*(B:ℝ))^k*((Real.exp 1)^k*(k.factorial:ℝ))^5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) e 5) (by positivity)
    _ = _ := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm k 5];ring

#print axioms weighted_prefix_recursion
#print axioms count_from_orderings
end Green33AbsoluteCounting
