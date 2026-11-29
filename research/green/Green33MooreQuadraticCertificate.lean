import Green33IntegralQuadraticReadout
import Green33MooreCentralTrace
import Green33MooreQuarterTrace
import Green33AbelianPrimeFactors
import Green33CayleyEqualityBasis

/-! A selected residue of the budget forces an integral quadratic
certificate for abelian Cayley graphs attaining the Moore order. -/
namespace Green33MooreOrbit
open Finset Green33PerfectCayley
open scoped Pointwise
/-- At the chosen root, every sufficiently large perfect size gives a
nonzero bounded coefficient and a bounded additive error in a square. -/
theorem moore_quadratic {p : ℕ} [Fact p.Prime] (s : ℕ) (odd : Odd s)
    (sizep : p=4*s+1) (quart : (2:ZMod p)^(2*s) = -1)
    (a : ZMod p) (sq : a^2= -1) (root : (-(2*a))^s=1)
    (n : ℕ) (yes : perfectCayley n) (hit : ((2*n+1:ℕ):ZMod p)=a)
    (large : (3*p+1)^2 ≤ 2*n+1) :
    ∃ u z e:ℤ,u≠0 ∧ |u|≤2*p ∧ z^2=((2*n+1:ℕ):ℤ)*u^2+e ∧ |e|≤3*p*(1+4*p) := by
  classical
  obtain ⟨G,g,f,d,S,zero,stable,num,full,ord⟩:=yes
  let T:=insert 0 S
  have tz : 0∈T := mem_insert_self ..
  have symm (y:G) (hy:y∈T) : -y∈T := by
    obtain rfl|hy := mem_insert.mp hy
    · simpa using tz
    · exact mem_insert_of_mem (stable y hy)
  have size : T.card=2*n+1 := by simp only [T,card_insert_of_notMem zero,num]
  have bigp : 2<p := by rcases odd with ⟨v,hv⟩; omega
  have two : (2:ZMod p)≠0 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) bigp)
  have div : p∣Fintype.card G := by
    have eq : (2*n+1)^2+1=2*Fintype.card G := by rw [ord];ring
    have hq : ((2*Fintype.card G:ℕ):ZMod p)=0 := by
      rw [←eq]; push_cast
      push_cast at hit
      rw [hit,sq];ring
    exact ((Fact.out : p.Prime).dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp hq)).resolve_left
      (Nat.not_dvd_of_pos_of_lt (by decide) bigp)
  obtain ⟨π,onto⟩:=Green33AbelianDefect.prime_quotient G Fact.out div
  let d2 : (ZMod p)ˣ := Units.mk0 2 two
  let h:=d2^s
  have hh : (h:ZMod p)^2 = -1 := by
    simpa only [h,d2,Units.val_pow_eq_pow_val,Units.val_mk0,←pow_mul,Nat.mul_comm s 2] using quart
  let x (i:(ZMod p)ˣ):ℝ:= (traceAt T π i).re
  let R:=Real.sqrt (2*n+1:ℕ)
  have rootR : R^2=(2*n+1:ℕ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have high : 3*(p:ℝ)+1≤R := by
    have bound : (3*(p:ℝ)+1)^2≤(2*n+1:ℕ) := by exact_mod_cast large
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr bound
  have same (i:(ZMod p)ˣ) : x (h*i)=x i := by
    have avoid : (-(2*(T.card:ZMod p)))^s≠ -1 := by
      rw [size,hit,root];intro neg
      apply two;linear_combination neg
    exact congrArg Complex.re (trace_quarter T tz symm full n size ord π onto s two quart avoid i.ne_zero).symm
  have law (i:(ZMod p)ˣ) : |x i^2+x (d2*i)-R^2|≤1 := by
    have id := trace_double T tz symm full n size ord π onto i.ne_zero
    have lift : ((x i:ℂ)^2+(x (d2*i):ℂ))=(2:ℂ)*n := by
      simp only [x,trace_real T symm,Units.val_mul,d2,Units.val_mk0]
      linear_combination id
    have re : x i^2+x (d2*i)=2*(n:ℝ) := by exact_mod_cast lift
    rw [re,rootR];push_cast;norm_num
  obtain ⟨t,tr⟩:=central_trace T π
  obtain ⟨u,z,non,cap,err⟩:=quarter_readout s odd sizep h hh x (fun i=>d2*i) same R
    (by
      have pp:(2:ℝ)<p:=by exact_mod_cast bigp
      linarith) law t tr
  have cap' : |(u:ℝ)|≤2*p := by exact_mod_cast cap
  obtain ⟨e,eq,b⟩:=Green33RationalTrace.bounded_square_error rootR (show 0≤3*(p:ℝ) by positivity) high cap' err
  refine ⟨u,z,e,non,cap,eq,?_⟩
  have v : |(e:ℝ)|≤3*p*(1+4*p) := by nlinarith only [b]
  exact_mod_cast v

#print axioms moore_quadratic
end Green33MooreOrbit
