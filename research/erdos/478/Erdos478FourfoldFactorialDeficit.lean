import Erdos478FourfoldDeficitWindows
import Erdos478AbundanceRate

/-! A coefficient-four threshold holds for a growing number of primes below every large cutoff. The counting argument uses the earlier reflected-orbit abundance estimate for the witness budget. -/
namespace Erdos478.TrimmedSchur
open Real Filter Finset EffectiveResolvent ReflectedOrbit
open scoped Classical
noncomputable section

/-- The count and the missing residues are both expressed directly in the cutoff and the
factorial image. The positive counting constant can depend on the additive slack. -/
theorem abundant_fourfold_deficit {ε : ℝ} (hε : 0<ε) :
    ∃ γ : ℝ, 0<γ ∧ ∀ᶠ X : ℕ in atTop, let T := log (log X)
      exp (exp (γ*T/log T)) ≤
        (((range (X+1)).filter fun p => p.Prime ∧ 4*T ≤
          (p-1-((Ico 1 p).image (fun j => j.factorial % p)).card : ℕ)*
            (log T-log (log T)+log 16-3+ε)).card : ℝ) := by
  obtain ⟨d,large⟩ := exists_nat_gt (8*log 2/ε)
  have dp : 0<(d:ℝ) := lt_trans (by positivity) large
  have dn : 0<d := by exact_mod_cast dp
  have cost : 4*log 2/d≤ε/2 := by
    apply (div_le_iff₀ dp).mpr
    linarith only [(div_lt_iff₀ hε).mp large]
  let γ : ℝ := 1/(2*d)
  refine ⟨γ,by dsimp [γ]; positivity,?_⟩
  have tt : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [abundant_linear_gaps d (2*d) (half_pos hε),
    tt.eventually_gt_atTop 0,(tendsto_log_atTop.comp (tendsto_log_atTop.comp tt)).eventually_ge_atTop
      (log 16-3+ε)] with X important positive largeLog
  let T := log (log X)
  let a := log T-log (log T)+log 16-3+ε
  change 0<T at positive
  change log 16-3+ε≤log (log T) at largeLog
  obtain ⟨tp,n,hd,hn,hl,count⟩ := important
  change 0<log T at tp
  let Q :=  n*(n+1)
  have qpos : 0<(Q:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn (Nat.succ_pos _))
  have qcast : (Q:ℝ)=(n:ℝ)*(n+1) := by simp [Q]
  have hQA : 4*T≤(Q:ℝ)*a := by
    rw [qcast]
    apply hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [a,T]
    linarith only [cost]
  have apos : 0≤a := by by_contra! neg; linarith [mul_neg_of_pos_of_neg qpos neg]
  have upper : a≤log T := by dsimp [a]; linarith only [largeLog]
  have qscale := hQA.trans (mul_le_mul_of_nonneg_left upper qpos.le)
  have counts := count_exponential (n:=Q) dn (hd.trans (by
    change n≤n*(n+1)
    simpa using Nat.mul_le_mul_left n (show 1≤n+1 by omega)))
  have lower : γ*T/log T≤2*(Q:ℝ)/(16*d) := by
    dsimp [γ]
    field_simp [dp.ne',tp.ne']
    linarith only [qscale]
  apply (exp_le_exp.mpr (exp_le_exp.mpr lower)).trans (counts.trans ?_)
  have subsets : ((range (X+1)).filter (CompleteEvenWitness n)) ⊆
      ((range (X+1)).filter fun p => p.Prime ∧ 4*T ≤
        (p-1-((Ico 1 p).image (fun j => j.factorial % p)).card : ℕ)*a) := by
    intro p hp
    obtain ⟨hpX,prime,_,_,deficit⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hpX,prime,hQA.trans (mul_le_mul_of_nonneg_right ?_ apos)⟩
    exact_mod_cast (by omega : Q≤p-1-((Ico 1 p).image (fun j => j.factorial % p)).card)
  exact_mod_cast count.le.trans (card_le_card subsets)

#print axioms abundant_fourfold_deficit
end
end Erdos478.TrimmedSchur
