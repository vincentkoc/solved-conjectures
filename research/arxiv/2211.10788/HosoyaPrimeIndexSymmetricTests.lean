import HosoyaTargetTraceOrder
import HosoyaTracePowerFibres
import HosoyaDicksonRootModels

/-! At an index coprime to a layer, either both Dickson fibres have a prime-field root
or neither does. This supplies obstructions in both directions. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport
open DicksonDivisors DicksonDivisors.PrimeFieldTrace HosoyaCoindexFibres DicksonModels
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments Polynomial

private theorem recover_power {G : Type*} [CommGroup G] {n k : ℕ} (cop : n.Coprime k)
    {u v : G} (eq : v^k=u^n) : ∃ z : G, z^k=u := by
  let a := n.gcdA k
  let b := n.gcdB k
  have bez : (n:ℤ)*a+(k:ℤ)*b=1 := by
    rw [←Nat.gcd_eq_gcd_ab,cop.gcd_eq_one];rfl
  refine ⟨v^a*u^b,?_⟩
  calc (v^a*u^b)^k = (v^k)^a*(u^k)^b := by
         rw [mul_pow,←zpow_natCast (v^a),←zpow_natCast (u^b),←zpow_mul,←zpow_mul,
           mul_comm a,mul_comm b,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
       _ = u^((n:ℤ)*a+(k:ℤ)*b) := by rw [eq,zpow_add,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
       _ = u := by rw [bez,zpow_one]

theorem coprime_trace_preimages {p k n : ℕ} [hp : Fact p.Prime] {x y : ZMod p}
    (cop : n.Coprime k) (trn : D n x = y) (distinct : y ≠ 2 ∧ y ≠ -2) :
    (∃ a : ZMod p,D k a=x) ↔ ∃ a : ZMod p,D k a=y := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨D n a,by rw [D_comp_comm,ha,trn]⟩
  · rintro ⟨a,ha⟩
    let K := AlgebraicClosure (ZMod p)
    let f := algebraMap (ZMod p) K
    obtain ⟨u,un,ux⟩ := lift_trace (f x)
    obtain ⟨b,orientU⟩ : ∃ b : Bool,u^p=orient b u := by
      rcases trace_orientation un ux with e|e
      · exact ⟨false,e⟩
      · exact ⟨true,e⟩
    have uy : tr (u^n)=f y := by rw [←trn,map_D,←ux,D_lift un]
    have asym : u^n≠(u^n)⁻¹ := by
      intro e
      have sq : (u^n)^2=1 := by rw [pow_two];nth_rw 2 [e];exact mul_inv_cancel₀ (pow_ne_zero n un)
      rcases sq_eq_one_iff.mp sq with pos|neg
      · apply distinct.1
        apply f.injective
        simpa [←uy,pos,tr,one_add_one_eq_two] using (map_ofNat f 2).symm
      · apply distinct.2
        apply f.injective
        rw [←uy,neg,map_neg,map_ofNat]
        norm_num [tr]
    have orPow : (u^n)^p=orient b (u^n) := by rw [pow_right_comm,orientU,orient_pow]
    obtain ⟨v,_,ev⟩ := lift_matching (pow_ne_zero n un) asym orPow ((congrArg f ha).trans uy.symm)
    let M := torusSize p b
    let U : rootsOfUnity M K := ⟨Units.mk0 u un,(mem_rootsOfUnity' _ _).mpr ((in_torus hp.out.pos b un).mpr orientU)⟩
    have eq : v^k=U^n := rootsOfUnity.coe_injective ev
    obtain ⟨w,hw⟩ := recover_power cop eq
    refine ⟨fieldTrace w,f.injective ?_⟩
    rw [map_D,map_fieldTrace,D_lift w.val.ne_zero,←ux]
    have val := congrArg (fun e : rootsOfUnity M K => e.val.val) hw
    change w.val.val^k = u at val
    rw [val]

theorem symmetric_root_test {p k n : ℕ} [hp : Fact p.Prime] (large : 11<p) (level : 0<k)
    (cop : n.Coprime k) (hit : p ∣ lucasFibonacciSum n) :
    (0 < primeRoots (model ℤ k false) p) ↔ 0 < primeRoots (model ℤ k true) p := by
  have nz {a : ℕ} (ap : a.Prime) (diff : p≠a) : (a:ZMod p)≠0 := by
    exact (ZMod.natCast_eq_zero_iff ..).not.mpr fun dv => diff ((Nat.prime_dvd_prime_iff_eq hp.out ap).mp dv)
  have n11 : (11:ZMod p)≠0 := by exact_mod_cast nz (a:=11) (by decide) (by omega)
  have n5 : (5:ZMod p)≠0 := by exact_mod_cast nz (a:=5) (by decide) (by omega)
  have n7 : (7:ZMod p)≠0 := by exact_mod_cast nz (a:=7) (by decide) (by omega)
  have dist : (27/11:ZMod p)≠2 ∧ (27/11:ZMod p)≠ -2 := by
    constructor
    · intro eq;apply n5;field_simp at eq;linear_combination eq
    · intro eq;apply pow_ne_zero 2 n7;field_simp at eq;linear_combination eq
  rw [model_roots level (by omega),model_roots level (by omega)]
  simp only [Bool.false_eq_true,if_false,if_true]
  rw [coprime_trace_preimages cop (target_trace_at_hit (by omega) hit) dist]
  exact exists_congr fun y => by rw [eq_div_iff n11,mul_comm]

#print axioms coprime_trace_preimages
#print axioms symmetric_root_test
end Arxiv.«2211.10788».AlmostPrimeSupport
