import CunninghamJonesShortBinaryOrders
import Mathlib.Analysis.SpecificLimits.Normed

/-! A dyadic estimate for arbitrary diverging losses in the square-root order threshold. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

def sufficientOrder (L : ℕ→ℕ) (q : ℕ) : Prop :=
  q.Prime ∧ Odd q ∧ q≤(L q*orderOf (2:ZMod q))^2

def shortDegrees (L : ℕ→ℕ) (X : ℕ) :=
  (range (X+1)).filter fun q => q.Prime ∧ ¬sufficientOrder L q

theorem short_degrees_mono (L : ℕ→ℕ) : Monotone fun X => (shortDegrees L X).card := by
  intro X Y le
  apply card_le_card
  intro q h
  obtain ⟨mem,fail⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp mem) (by omega)),fail⟩

theorem short_degrees_band {L : ℕ→ℕ} {K n : ℕ} (kp : 0<K) (np : 2≤n)
    (large : ∀ q≥2^n,K≤L q) :
    n*K^2*(shortDegrees L (4^n)).card ≤ n*K^2*2^n+4^n := by
  let u : ℕ := 2^n
  let A := shortDegrees L (4^n)
  let S := A.filter (fun q => u≤q)
  let E := A.filter (fun q => ¬u≤q)
  have uu : u^2=4^n := by dsimp [u];rw [←Nat.pow_right_comm]
  have wt := weighted_short_orders S n (u/K) (by
    intro q h
    obtain ⟨hA,ge⟩ := mem_filter.mp h
    obtain ⟨mem,p,bad⟩ := mem_filter.mp hA
    have le : q≤4^n := Nat.le_of_lt_succ (mem_range.mp mem)
    have neq : q≠2 := by
      have base : 4≤u := Nat.pow_le_pow_right (by decide : 0<2) np
      omega
    have odd := p.odd_of_ne_two neq
    have low : (L q*orderOf (2:ZMod q))^2<q := Nat.lt_of_not_ge fun ok => bad ⟨p,odd,ok⟩
    have small := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (low.le.trans (le.trans_eq uu.symm))
    refine ⟨p,odd,ge,(Nat.le_div_iff_mul_le kp).2 ?_⟩
    exact (Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_right _ (large q ge)).trans small))
  have paid : n*K^2*S.card≤4^n := by
    calc _ = K^2*(n*S.card) := by ring
         _ ≤ K^2*(u/K)^2 := Nat.mul_le_mul_left _ wt
         _ = (u/K*K)^2 := by ring
         _ ≤ u^2 := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
         _ = _ := uu
  have sm : E.card≤u := by
    apply (card_le_card (t:=range u) ?_).trans_eq (card_range _)
    intro q h
    exact mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp h).2)
  have split : S.card+E.card=A.card := card_filter_add_card_filter_not (s:=A) (fun q => u≤q)
  change n*K^2*A.card ≤ _
  rw [←split,Nat.mul_add]
  have early := Nat.mul_le_mul_left (n*K^2) sm
  change n*K^2*E.card ≤ n*K^2*2^n at early
  omega

theorem short_degrees_grid {L : ℕ→ℕ} (grow : Tendsto L atTop atTop) (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, n*b*(shortDegrees L (4^n)).card ≤ 2*4^n := by
  let K := b+1
  obtain ⟨start,all⟩ := eventually_atTop.mp (grow.eventually_ge_atTop K)
  have s : Tendsto (fun n : ℕ => (K:ℝ)^2*((n:ℝ)^1/2^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)).const_mul ((K:ℝ)^2)
  filter_upwards [s.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop start,eventually_ge_atTop (2:ℕ)] with n fee high np
  rw [pow_one,←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at fee
  have pay : K^2*n≤2^n := by exact_mod_cast fee.le
  have bound := short_degrees_band (L:=L) (K:=K) (n:=n) (by dsimp [K];omega) np
    (fun q h => all q (high.trans ((Nat.lt_two_pow_self (n:=n)).le.trans h)))
  have big : n*K^2*2^n≤4^n := by
    calc _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ (by simpa [Nat.mul_comm] using pay)
         _ = _ := by rw [←mul_pow];norm_num
  have Kb : b≤K^2 := by dsimp [K];nlinarith only [Nat.zero_le (b^2)]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n Kb)).trans (by omega)

#print axioms short_degrees_band
#print axioms short_degrees_grid
end
end CunninghamChain.JonesFactorCounting
