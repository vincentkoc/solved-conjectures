import Erdos478MeanDeficit
import Green33PrimeDensitySieve

/-! The harmonic root count in the Erdős 478 notebook supplies a periodic
sieve for prime divisors of polynomial values. -/
namespace Green33PolynomialBudgets
open Finset Polynomial Filter Green33OrderSieve Erdos478.MeanDeficit
open scoped Classical Topology

def rootPrime (F:ℤ[X]) (p:ℕ):Prop:=p.Prime ∧ ∃ x:ZMod p,F.eval₂ (Int.castRingHom _) x=0

/-- The sum of reciprocals of primes at which a monic rationally
irreducible integer polynomial has a root diverges. -/
theorem irreducible_root_reciprocals (f:ℤ[X]) (monic:f.Monic) (ir:Irreducible (f.map (algebraMap ℤ ℚ))) :
    ¬Summable (fun p=>if rootPrime f p then (p:ℝ)⁻¹ else 0) := by
  classical
  let w (p:ℕ):ℝ:=if rootPrime f p then (p:ℝ)⁻¹ else 0
  intro finiteMass
  have wn (p:ℕ):0≤w p:=by dsimp [w];split_ifs <;> positivity
  have bound (p:ℕ) (hp:p.Prime):(rootCount f p:ℝ)/p≤(f.natDegree:ℝ)*w p:=by
    let : Fact p.Prime:=⟨hp⟩
    let g:=f.map (Int.castRingHom (ZMod p))
    have gn:g≠0:=(monic.map _).ne_zero
    have id:rootCount f p=g.roots.toFinset.card:=by simp [rootCount,hp,g]
    by_cases yes:rootPrime f p
    · have le:rootCount f p≤f.natDegree:=by
        rw [id]
        exact (Multiset.toFinset_card_le _).trans ((card_roots' g).trans_eq (monic.natDegree_map _))
      rw [show w p=(p:ℝ)⁻¹ by simp [w,yes],div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
    · have empty:g.roots.toFinset=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have root:= (mem_roots gn).mp (Multiset.mem_toFinset.mp hx)
        exact yes ⟨hp,x,by simpa only [IsRoot,g,eval_map] using root⟩
      rw [id,empty,card_empty,Nat.cast_zero,zero_div]
      exact mul_nonneg (Nat.cast_nonneg _) (wn p)
  obtain ⟨C,low⟩:=irreducible_root_mass f monic ir
  have logs:Tendsto (fun n:ℕ=>Real.log n) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,lower,upper⟩:=(low.and (logs.eventually_gt_atTop (C+(f.natDegree:ℝ)*∑' p,w p))).exists
  have comparison:primeMass (rootCount f) (2^n)≤(f.natDegree:ℝ)*∑' p,w p:=by
    unfold primeMass
    calc
      _ ≤ ∑ p∈Nat.primesLE (2^n),(f.natDegree:ℝ)*w p:=sum_le_sum (fun p hp=>bound p (Nat.mem_primesLE.mp hp).2)
      _ = _ := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (finiteMass.sum_le_tsum _ (fun p _=>wn p)) (Nat.cast_nonneg _)
  linarith only [lower,upper,comparison]

/-- Any prescribed finite range of primes may be discarded. -/
theorem irreducible_root_period (f:ℤ[X]) (monic:f.Monic) (ir:Irreducible (f.map (algebraMap ℤ ℚ)))
    (B:ℕ) {ε:ℝ} (ep:0<ε) :
    ∃ S:Finset ℕ,(∀ p∈S,rootPrime f p ∧ B<p) ∧ ((period S).totient:ℝ)≤ε*period S := by
  apply sparse_period_of_reciprocals _ (fun _ h=>h.1.1) _ ep
  intro bounded
  apply irreducible_root_reciprocals f monic ir
  apply (summable_congr_atTop ?_).mp bounded
  filter_upwards [eventually_gt_atTop B] with p large
  simp [large]

#print axioms irreducible_root_reciprocals
#print axioms irreducible_root_period
end Green33PolynomialBudgets
