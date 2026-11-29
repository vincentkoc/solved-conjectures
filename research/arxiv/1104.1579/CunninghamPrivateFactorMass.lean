import CunninghamSingularSeriesGrowth

/-! The mean number of admissible prime divisors loses at most 2H+1
when every prime below the determinant bound at depth H is removed. -/
namespace CunninghamChain.PrivateFactors
open Finset Real Filter Topology
noncomputable section

def cutoff (H : ℕ) := 2*(2^H)^2
def moduli (H y : ℕ) := y.primesLE.filter (cutoff H < ·)
def mass (S : Finset ℕ) : ℝ := ∑ q∈S, 1/(q.totient:ℝ)

private theorem dyadic_mass (k : ℕ) : mass (2^k).primesLE ≤ k := by
  induction k with
  | zero => norm_num [mass,Nat.primesLE]
  | succ k ih =>
    let n := 2^k
    have npos : 0<n := by dsimp [n]; positivity
    let low := n.primesLE
    let high := (2*n).primesLE.filter (n < ·)
    have disj : Disjoint low high := disjoint_left.mpr fun p h₁ h₂ =>
      (not_lt_of_ge (Nat.mem_primesLE.mp h₁).1) (mem_filter.mp h₂).2
    have eq : (2*n).primesLE=low∪high := by
      ext p
      simp only [low,high,mem_union,mem_filter,Nat.mem_primesLE]
      constructor
      · rintro ⟨le,pr⟩; by_cases p≤n <;> grind
      · rintro (⟨le,pr⟩|⟨⟨le,pr⟩,_⟩) <;> exact ⟨by omega,pr⟩
    have sub : high⊆Ioc n (2*n) := fun p hp =>
      mem_Ioc.mpr ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
    have bound : mass high ≤ 1 := by
      calc
        _ ≤ ∑ _p∈high,1/(n:ℝ) := by
          apply sum_le_sum
          intro p hp
          have pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
          have lt := (mem_filter.mp hp).2
          rw [Nat.totient_prime pr]
          exact one_div_le_one_div_of_le (by exact_mod_cast npos) (by exact_mod_cast (show n≤p-1 by omega))
        _ ≤ ∑ _p∈Ioc n (2*n),1/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)
        _ = 1 := by simp [Nat.card_Ioc,show 2*n-n=n by omega, npos.ne']
    rw [pow_succ',show 2*(2^k)=2*n from rfl,eq,mass,sum_union disj,Nat.cast_succ]
    exact add_le_add ih bound

theorem window_mass (H y : ℕ) : mass y.primesLE-(2*H+1) ≤ mass (moduli H y) := by
  let low := y.primesLE.filter (fun p => ¬cutoff H < p)
  have part : mass (moduli H y)+mass low=mass y.primesLE := by
    exact sum_filter_add_sum_filter_not _ _ _
  have sub : low⊆(cutoff H).primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_of_not_gt (mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
  have bd : mass low ≤ mass (cutoff H).primesLE := sum_le_sum_of_subset_of_nonneg sub (by intros;positivity)
  have e : cutoff H=2^(2*H+1) := by simp [cutoff,pow_succ',pow_mul,Nat.mul_comm 2 H]
  rw [e] at bd
  have b := bd.trans (dyadic_mass _)
  push_cast at b
  linarith

theorem mass_lower : ∀ᶠ y : ℕ in atTop, log (log ((y:ℝ)+1)) ≤ mass y.primesLE := by
  filter_upwards [prime_euler_product_log_bounds,eventually_ge_atTop 2] with y h hy
  have l := Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1<y+1 by omega))) h.1
  have base (p : ℕ) (hp : p∈y.primesLE) : 0<1-1/(p:ℝ) := by
    have pp : 1<(p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr pp)
  rw [Real.log_prod (fun p hp => inv_ne_zero (base p hp).ne')] at l
  apply l.trans (sum_le_sum fun p hp => ?_)
  have pr := Nat.prime_of_mem_primesLE hp
  have pos : (1:ℝ)<p := by exact_mod_cast pr.one_lt
  rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  apply (Real.log_le_sub_one_of_pos (inv_pos.mpr (base p hp))).trans_eq
  rw [show 1-1/(p:ℝ)=((p:ℝ)-1)/p by field_simp,inv_div]
  field_simp [(sub_pos.mpr pos).ne']
  ring

#print axioms window_mass
#print axioms mass_lower
end
end CunninghamChain.PrivateFactors
