import HosoyaDilateParameterSurvivors
import HosoyaRoughGapInterpolation

/-! Blocks of base indices supporting the whole multiplicative pattern. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Finset NeighborRoughGaps

def pattern (y : ℝ) (H n : ℕ) : Prop := ∀ k : ℕ, 0<k → k≤H → jointlyRough y (k*n)

private theorem at_index {Y n : ℕ} (large : 2≤n) (div : 24∣n)
    (no : ∀ p : ℕ, p.Prime → p<Y → ¬(p∣lucasFibonacciSum n ∨ p∣lowerNeighborAtAddTwo (n-2)))
    {y : ℝ} (below : y<(Y:ℝ)) : jointlyRough y n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' large
  have ix : m+2-2=m := by omega
  rw [ix] at no
  let U := lucasFibonacciSum (m+2)
  let V := lowerNeighborAtAddTwo m
  have fp := Nat.fib_pos.mpr (by omega : 0< m+2)
  have U1 : 1<U := by dsimp [U,lucasFibonacciSum];omega
  have V1 : 1<V := by dsimp [V,lowerNeighborAtAddTwo];omega
  have both : 1<U*V := by nlinarith only [U1,V1,mul_le_mul U1.le V1.le (Nat.zero_le _) (Nat.zero_le _)]
  have rough (x : ℕ) (hx : 1<x) (ex : ∀ p : ℕ,p.Prime → p<Y → ¬p∣x) : y<(x.minFac:ℝ) := by
    apply below.trans_le (Nat.cast_le.mpr ?_)
    by_contra! small
    exact ex _ (Nat.minFac_prime (by omega)) small x.minFac_dvd
  have evenm : Even m := by obtain ⟨b,e⟩ := div;exact ⟨12*b-1,by omega⟩
  have prod := lucasFibonacciSum_mul_lowerNeighbor m
  rw [evenm.neg_one_pow] at prod
  have mul : U*V+1=11*(Nat.fib (m+2))^2 := by
    exact_mod_cast (by linarith only [prod] : (U:ℤ)*V+1=11*(Nat.fib (m+2):ℤ)^2)
  unfold jointlyRough
  rw [ix,show 11*(Nat.fib (m+2))^2-1=U*V by omega]
  exact ⟨div,rough U U1 (fun p pr py hit => no p pr py (Or.inl hit)),
    rough V V1 (fun p pr py hit => no p pr py (Or.inr hit)),
    rough _ both (fun p pr py hit => no p pr py (pr.dvd_mul.mp hit))⟩

/-- The gap length is independent of H in this range. Decreasing the number of dilates
raises the common cutoff like 1/H. -/
theorem dyadic_block {h H : ℕ} (hh : 2≤h) (hp : 0<H) (width : 8*H≤radius h)
    {y : ℝ} (below : y<(limit h H:ℝ)) (a : ℕ) :
    ∃ n∈Ioc a (a+gapLength (2*h)), pattern y H n := by
  let T := radius (2*h)
  let B := radius h
  let Y₀ := valueLimit (2*h)
  let Y := limit h H
  let M := returnStep Y₀ T
  let W := parameterWindow Y₀ (depthParameter (2*h))
  have Mp : 0<M := return_step_pos ..
  have div24 : 24∣M := dvd_mul_right ..
  have Mlarge := Nat.le_of_dvd Mp div24
  obtain ⟨l,lp,bound,avoid⟩ := block_parameter hh hp width (a/M)
  let t := a/M+l
  have tp : 0<t := Nat.add_pos_right _ lp
  have high := Nat.le_mul_of_pos_right M tp
  have inside : a<M*t := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul Mp).mp (by dsimp [t];omega)
  have out : M*t≤a+gapLength (2*h) := by
    change M*(a/M+l)≤a+M*W
    rw [Nat.mul_add,Nat.mul_comm M (a/M)]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.mul_le_mul_left M bound.le)
  refine ⟨M*t,mem_Ioc.mpr ⟨inside,out⟩,?_⟩
  intro k kp kh
  have eq : k*(M*t)=M*(k*t) := by ring
  rw [eq]
  have highk : M≤M*(k*t) := Nat.le_mul_of_pos_right M (Nat.mul_pos kp tp)
  have six : 6≤T := by
    dsimp [T];rw [radius_power]
    exact (by decide : 6≤2^3).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ⟨_,_,_,BT,_⟩ := ranks_scale hp width
  have zT := (sieve_level_parameters hh).2.1.trans_le BT
  apply at_index (by omega) (dvd_mul_of_dvd_left div24 _) _ below
  intro p pr py hit
  have : Fact p.Prime := ⟨pr⟩
  let m := M*(k*t)-2
  have idx : M*(k*t)=m+2 := by dsimp [m];omega
  change p∣lucasFibonacciSum (M*(k*t)) ∨ p∣lowerNeighborAtAddTwo m at hit
  rw [idx] at hit
  obtain ⟨q,mem,bad⟩ := project_dilate (B:=B) py (limit_le h H) six zT kp kh
    ((show H≤B by dsimp [B];omega).trans BT) idx hit
  exact avoid q mem bad

#print axioms dyadic_block
end Arxiv.«2211.10788».RoughMultiples
