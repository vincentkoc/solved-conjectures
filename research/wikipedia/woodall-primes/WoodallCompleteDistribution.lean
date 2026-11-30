import WoodallConductorModes

/-! # Exact equidistribution of affine exponential values over every complete block -/

open Finset AddChar ZMod
namespace WoodallPrimes.ResidueDistribution

def count (m a b g N : ℕ) (r : ZMod m) : ℕ :=
  ((range N).filter (fun n => (value a b g n:ZMod m)=r)).card

theorem complete_count {m a b g : ℕ} [NeZero m] (ha : a.Coprime m)
    (hg : g.Coprime m) (r : ZMod m) :
    count m a b g (m.totient*m) r=m.totient := by
  let M := m.totient*m
  let x := fun n => (value a b g n:ZMod m)
  have horth (z : ZMod m) :
      (∑ k : ZMod m, stdAddChar (k*z)) = if z=0 then (m:ℂ) else 0 := by
    by_cases hz : z=0
    · simp [hz]
    · rw [if_neg hz]
      simp_rw [mul_comm _ z]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m hz)
  have h0 (k : ZMod m) (hk : k ≠ 0) :
      (∑ n ∈ range M, stdAddChar (k*(x n-r)))=0 := by
    simp_rw [mul_sub,sub_eq_add_neg,map_add_eq_mul,← Finset.sum_mul]
    rw [show ∑ n ∈ range M, stdAddChar (k*x n) = 0 from all_modes ha hg k hk,zero_mul]
  have hcut : (∑ n ∈ range M, ∑ k : ZMod m, stdAddChar (k*(x n-r))) = (M:ℂ) := by
    rw [Finset.sum_comm,Fintype.sum_eq_single (0:ZMod m) (fun k hk => h0 k hk)]
    simp
  simp_rw [horth,sub_eq_zero] at hcut
  have hsum : (∑ n ∈ range M, if x n=r then (m:ℂ) else 0) =
      (count m a b g M r:ℂ)*m := by
    rw [← Finset.sum_filter]
    simp [count,x]
  rw [hsum] at hcut
  have hh : count m a b g M r*m=m.totient*m := by exact_mod_cast hcut
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos m) hh

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.complete_count
