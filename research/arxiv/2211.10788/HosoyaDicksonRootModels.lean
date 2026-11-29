import HosoyaDicksonCriticalValues
import HosoyaPrimaryTowerBounds
import Erdos478GaloisObservables

/-! Integral models for a finite family of any positive Dickson degrees. -/
namespace Arxiv.«2211.10788».DicksonModels
open Polynomial Finset DicksonDivisors Erdos478 Erdos478.FrobeniusCounts
noncomputable section

private theorem consecutive_degrees {R : Type*} [CommRing R] [Nontrivial R] (a : R) (n : ℕ) :
    (dickson 1 a n).natDegree ≤ n ∧ (dickson 1 a (n+1)).IsMonicOfDegree (n+1) := by
  induction n with
  | zero =>
    refine ⟨?_,by simpa only [Nat.zero_add,dickson_one] using isMonicOfDegree_X R⟩
    rw [dickson_zero]
    exact le_trans (natDegree_sub_le ..) (by simp)
  | succ n ih =>
    refine ⟨ih.2.natDegree_eq.le,?_⟩
    rw [dickson_add_two]
    have lead := (isMonicOfDegree_X R).mul ih.2
    have bound : (C a*dickson 1 a n).natDegree < 1+(n+1) :=
      (natDegree_mul_le ..).trans_lt (by have := ih.1; simp only [natDegree_C,zero_add]; omega)
    simpa only [Nat.add_comm 1] using lead.sub bound

private theorem homogeneous {R : Type*} [CommRing R] (b x : R) (n : ℕ) :
    (dickson 1 (b^2) n).eval (b*x)=b^n*D n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D,dickson_zero]
  | one => simp [D,dickson_one]
  | more n prev next =>
    change (dickson 1 (b^2) (n+2)).eval (b*x)=b^(n+2)*(dickson 1 1 (n+2)).eval x
    rw [dickson_add_two,dickson_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,prev,next,D]
    ring

/-- The source is shifted by 3. The monic target uses the coordinate 11y. -/
def model (R : Type*) [CommRing R] (n : ℕ) (target : Bool) : R[X] :=
  if target then dickson 1 (121:R) n-C (27*(11:R)^(n-1)) else dickson 1 (1:R) n-C (-3)

theorem model_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (n : ℕ) (b : Bool) :
    (model R n b).map f=model T n b := by
  cases b <;> simp [model,map_dickson,_root_.map_ofNat]

theorem model_degree (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 0<n) (b : Bool) :
    (model R n b).IsMonicOfDegree n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases b <;> simp only [model,Bool.false_eq_true,if_false,if_true]
  · exact (consecutive_degrees (1:R) n).2.sub (by simp)
  · exact (consecutive_degrees (121:R) n).2.sub (by rw [natDegree_C]; omega)

theorem model_separable {n : ℕ} (hn : 0<n) (b : Bool) : (model ℚ n b).Separable := by
  cases b with
  | false =>
    apply shifted_separable 1 (-3) hn
    norm_num
  | true =>
    apply shifted_separable 121 (27*11^(n-1)) hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ (121:ℚ) k, Nat.succ_sub_one]
    rw [show (121:ℚ)^k=(11^k)^2 by rw [←pow_mul, mul_comm k 2,pow_mul]; norm_num]
    have hp : (0:ℚ)<11^k := by positivity
    nlinarith only [sq_pos_of_pos hp]

theorem model_roots {p n : ℕ} [Fact p.Prime] (hn : 0<n) (h11 : p ≠ 11) (b : Bool) :
    0 < primeRoots (model ℤ n b) p ↔
      if b then ∃ x : ZMod p, 11*D n x=27 else ∃ x : ZMod p, D n x= -3 := by
  have count : 0 < primeRoots (model ℤ n b) p ↔ ∃ x : ZMod p, (model (ZMod p) n b).eval x=0 := by
    change 0 < Nat.card (RootPairs.solutions (model ℤ n b) (ZMod p)) ↔ _
    rw [Nat.card_pos_iff]
    have eq (x : ZMod p) : (model ℤ n b).eval₂ (Int.castRingHom (ZMod p)) x=
        (model (ZMod p) n b).eval x := by rw [←eval_map,model_map]
    constructor
    · rintro ⟨⟨x,hx⟩,_⟩
      exact ⟨x,(eq x).symm.trans hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨⟨⟨x,(eq x).trans hx⟩⟩,inferInstance⟩
  rw [count]
  cases b with
  | false => simp only [model,Bool.false_eq_true,if_false,eval_sub,eval_C,sub_eq_zero,D]
  | true =>
    have nz : (11:ZMod p) ≠ 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr
        (fun h => h11 ((Nat.prime_dvd_prime_iff_eq Fact.out (by decide)).mp h))
    have eq (y : ZMod p) : (model (ZMod p) n true).eval (11*y)=11^(n-1)*(11*D n y-27) := by
      simp only [model,if_true,eval_sub,eval_C,show (121:ZMod p)=11^2 by norm_num,homogeneous]
      have h : (11:ZMod p)^n=11^(n-1)*11 := by rw [←pow_succ,Nat.sub_add_cancel hn]
      rw [h]; ring
    simp only [if_true]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x/11,sub_eq_zero.mp <| (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (n-1) nz)⟩
      rw [←eq,show 11*(x/11)=x by field_simp,hx]
    · rintro ⟨y,hy⟩
      exact ⟨11*y,by rw [eq,hy,sub_self,mul_zero]⟩

#print axioms model_degree
#print axioms model_separable
#print axioms model_roots
end
end Arxiv.«2211.10788».DicksonModels
