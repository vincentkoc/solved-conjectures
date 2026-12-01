import CunninghamJonesQuinticActualGroups
import CunninghamJonesTypicalPrimePowers

/-! An explicit count of the parameters whose Jones quintic has group S₄. -/
namespace CunninghamChain.QuinticRunge
open Polynomial JonesRootLifts JonesFactorCounting Module Finset Filter
open scoped Classical Topology
noncomputable section

theorem degree_24_iff {t : ℕ} (odd : Odd t) :
    finrank ℚ (quintic t).SplittingField=24 ↔ hasRoot t 5 := by
  rw [quintic_splitting_degree odd]
  split_ifs <;> simp_all

theorem quintic_gap {s t : ℕ} (hs : 3 ≤ s) (os : Odd s) (ot : Odd t) (lt : s<t)
    (a : finrank ℚ (quintic s).SplittingField=24)
    (b : finrank ℚ (quintic t).SplittingField=24) : 5*(s+1)<t :=
  parameter_separation hs os ot lt (by decide) ((degree_24_iff os).mp a) ((degree_24_iff ot).mp b)

def fullDegree (t : ℕ) : Prop := finrank ℚ (quintic t).SplittingField=120

theorem quintic_exception_count (N : ℕ) :
    ((oddParameters N).filter (fun t => ¬fullDegree t)).card
      ≤ Nat.log 5 N+1 := by
  let S := (oddParameters N).filter (fun t => ¬fullDegree t)
  have mem {t : ℕ} (m : t∈S) : t≤N ∧ 3≤t ∧ Odd t ∧ finrank ℚ (quintic t).SplittingField=24 := by
    obtain ⟨q,bad⟩ := mem_filter.mp m
    obtain ⟨upper,lo,odd⟩ := mem_filter.mp q
    refine ⟨Nat.lt_succ_iff.mp (mem_range.mp upper),lo,odd,?_⟩
    change finrank ℚ (quintic t).SplittingField≠120 at bad
    rw [quintic_splitting_degree odd] at bad ⊢
    split_ifs at * <;> simp_all
  have strict {a b : ℕ} (ha : a∈S) (hb : b∈S) (lt : a<b) : Nat.log 5 a<Nat.log 5 b := by
    obtain ⟨_,lo,oa,av⟩ := mem ha
    obtain ⟨_,_,ob,bv⟩ := mem hb
    have gap := quintic_gap lo oa ob lt av bv
    apply (Nat.le_log_iff_pow_le (by decide : 1<5) ob.pos.ne').mpr
    rw [pow_succ]
    have x := Nat.pow_log_le_self 5 oa.pos.ne'
    omega
  rw [←card_range (Nat.log 5 N+1)]
  apply card_le_card_of_injOn (s:=S) (Nat.log 5)
  · intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem ha).1))
  · intro a ha b hb eq
    rcases lt_trichotomy a b with h|h|h
    · exact ((strict ha hb h).ne eq).elim
    · exact h
    · exact ((strict hb ha h).ne eq.symm).elim

theorem full_quintic_density :
    Tendsto (fun N : ℕ => (((oddParameters N).filter
      fullDegree).card:ℝ)/(oddParameters N).card)
      atTop (𝓝 1) := by
  apply complement_density fullDegree
  have logL : Tendsto (fun N : ℕ => Real.logb 5 N/N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_logb_div_mul_add_atTop (b:=5) 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have oneL : Tendsto (fun N : ℕ => (1:ℝ)/N) atTop (𝓝 0) := by
    exact tendsto_natCast_atTop_atTop.const_div_atTop 1
  have lim := (logL.add oneL).const_mul (4:ℝ)
  simp only [add_zero,mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [eventually_ge_atTop (8:ℕ)] with N high
  have den : N≤4*(oddParameters N).card := by rw [odd_parameter_count];omega
  have pos : 0<((oddParameters N).card:ℝ) := by exact_mod_cast (by omega : 0<(oddParameters N).card)
  have np : 0<(N:ℝ) := by positivity
  have le := (Nat.cast_le (α:=ℝ)).mpr (quintic_exception_count N)
  push_cast at le
  have logBound : (Nat.log 5 N:ℝ)≤Real.logb 5 N := by simpa only [Nat.cast_ofNat] using Real.natLog_le_logb N 5
  have bound := le.trans (add_le_add logBound (le_refl (1:ℝ)))
  change _≤4*(Real.logb 5 N/N+1/N)
  rw [←add_div,mul_div_assoc',div_le_div_iff₀ pos np]
  have dr : (N:ℝ)≤4*(oddParameters N).card := by exact_mod_cast den
  have nn : 0≤Real.logb 5 N+1 := by linarith [logBound,Nat.cast_nonneg (α:=ℝ) (Nat.log 5 N)]
  nlinarith only [mul_le_mul_of_nonneg_right bound np.le,mul_le_mul_of_nonneg_left dr nn]

#print axioms quintic_gap
#print axioms quintic_exception_count
#print axioms full_quintic_density
end
end CunninghamChain.QuinticRunge
