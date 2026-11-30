import HosoyaDoubleCoindexTests
import HosoyaInertFive

/-! A level divisible by four or five can have a full source fibre only at split primes. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open DicksonDivisors DicksonDivisors.PrimeFieldTrace OddHosoyaAction HosoyaGlobalRank
noncomputable section

theorem split_of_minus_rank {p : ℕ} [hp : Fact p.Prime] (large : 11<p)
    (div : fibonacciStepRank p 1 ∣ p-1) : IsSquare (5:ZMod p) := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  obtain ⟨u,un,trace⟩ := lift_trace (f (-3))
  have base := (base_two (p:=p) (by omega) (p-1)).mpr div
  have unity : u^(p-1)=1 := by
    apply (trace_two (pow_ne_zero _ un)).mp
    rw [←D_lift un,trace,←map_D,base,map_ofNat]
  have fixed : u^p=u := by
    calc
      u^p = u^(p-1+1) := congrArg (u^·) (by have := hp.out.pos;omega)
      _ = _ := by rw [pow_succ,unity,one_mul]
  obtain ⟨i,eq⟩ := (mem_bot_iff_intCast p K).mp ((Subfield.mem_bot_iff_pow_eq_self K p).mpr fixed)
  let x : ZMod p := i
  have lift : f x=u := by simpa [x,f] using eq
  have nz : x≠0 := by intro zero;apply un;rw [←lift,zero,map_zero]
  have equation : x+x⁻¹ = -3 := by
    apply f.injective
    simpa [map_add,map_inv₀,lift,tr] using trace
  have rel := congrArg (fun z : ZMod p => z*x) equation
  simp only [add_mul,inv_mul_cancel₀ nz] at rel
  refine ⟨2*x+3,?_⟩
  linear_combination -4*rel

theorem forced_split {p n : ℕ} [hp : Fact p.Prime] (large : 11<p) (src : rankTest n p)
    (level : 4∣n ∨ 5∣n) : IsSquare (5:ZMod p) := by
  have dn := (coindex_factor_iff large n).mpr src
  have dm : n ∣ groupSize p := dn.trans (Nat.div_dvd_of_dvd
    (coindex_torus_data (by omega : p≠5) (by omega : p≠7) (by omega : p≠11)).1)
  by_contra inert
  have neg : ¬fibonacciStepRank p 1 ∣ p-1 := fun d => inert (split_of_minus_rank large d)
  rw [groupSize,if_neg neg] at dm
  rcases level with four|five
  · have sd : rankTest 2 p := (coindex_factor_iff large _).mp ((by decide : 2∣4).trans (four.trans dn))
    have sq := ZMod.exists_sq_eq_neg_one_iff.mp ((rank_two_iff large).mp sd)
    have dvd := four.trans dm
    omega
  · have cl := (Inert.inert_classes large).mp inert
    have dvd := five.trans dm
    omega

#print axioms split_of_minus_rank
#print axioms forced_split
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
