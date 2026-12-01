import HosoyaPairedTorusOrders
import HosoyaCoindexSourceTests

/-! Complete target fibres, including all even and ramified conductor levels at good observation primes. -/
namespace Arxiv.«2211.10788».JointCoindexLaw
open Polynomial DicksonDivisors DicksonDivisors.PrimeFieldTrace HosoyaCoindexFibres
open DicksonModels Erdos478.FrobeniusCounts
noncomputable section

theorem target_fibre_card {p : ℕ} [hp : Fact p.Prime] (large : 11<p) (n : ℕ) :
    Nat.card {x : ZMod p // D n x=27/11} =
      if (groupSize p).gcd n∣targetIndex p then (groupSize p).gcd n else 0 := by
  obtain ⟨b,v,size,tr,asym,ord⟩ := target_coordinates large
  let K := AlgebraicClosure (ZMod p)
  let M := torusSize p b
  have pos : 0<M := by change 0<torusSize p b; rw [←size]; exact group_positive large
  let : NeZero M := ⟨pos.ne'⟩
  let : NeZero (M:K) := ⟨by cases b <;> simp [M,torusSize,Nat.cast_sub hp.out.one_lt.le]⟩
  have card : Nat.card (rootsOfUnity M K)=M := by
    obtain ⟨g,good⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
    exact good.card_rootsOfUnity
  rw [←tr,trace_fibre_card n v asym,power_fibre_card,card,ord,targetIndex,size]

private theorem scaled {R : Type*} [CommRing R] (b x : R) (n : ℕ) :
    (dickson 1 (b^2) n).eval (b*x)=b^n*D n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [D,dickson_zero]
  | one => simp [D,dickson_one]
  | more n prev next =>
    change (dickson 1 (b^2) (n+2)).eval (b*x)=b^(n+2)*(dickson 1 1 (n+2)).eval x
    rw [dickson_add_two,dickson_add_two]
    simp only [eval_sub,eval_mul,eval_X,eval_C,prev,next,D]
    ring

theorem target_model_card {p n : ℕ} [Fact p.Prime] (large : 11<p) (pos : 0<n) :
    primeRoots (model ℤ n true) p=Nat.card {y : ZMod p // D n y=27/11} := by
  have nz : (11:ZMod p)≠0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  let e : ZMod p ≃ ZMod p := {
    toFun := fun y => 11*y
    invFun := fun y => y/11
    left_inv := fun y => by field_simp
    right_inv := fun y => by field_simp }
  have same (y : ZMod p) : D n y=27/11 ↔
      (model ℤ n true).eval₂ (Int.castRingHom (ZMod p)) (e y)=0 := by
    rw [←eval_map,model_map]
    change _ ↔ (model (ZMod p) n true).eval (11*y)=0
    simp only [model,if_true,eval_sub,eval_C,show (121:ZMod p)=11^2 by norm_num,scaled]
    rw [show (11:ZMod p)^n=11^(n-1)*11 by rw [←pow_succ,Nat.sub_add_cancel pos]]
    rw [eq_div_iff nz]
    constructor
    · intro h
      linear_combination 11^(n-1)*h
    · intro h
      apply (mul_left_cancel₀ (pow_ne_zero (n-1) nz))
      linear_combination h
  exact (Nat.card_congr (e.subtypeEquiv same)).symm

theorem target_iff_full {p n : ℕ} [Fact p.Prime] (large : 11<p) (pos : 0<n) :
    n∣targetIndex p ↔ primeRoots (model ℤ n true) p=n := by
  have dm : targetIndex p∣groupSize p := Nat.div_dvd_of_dvd (order_divisors large).1
  rw [target_model_card large pos,target_fibre_card large]
  constructor
  · intro dv
    rw [Nat.gcd_eq_right (dv.trans dm),if_pos dv]
  · split
    · rename_i dv
      intro eq
      exact eq ▸ dv
    · omega

#print axioms target_fibre_card
#print axioms target_model_card
#print axioms target_iff_full
end
end Arxiv.«2211.10788».JointCoindexLaw
