import Erdos478CommonPeriodCost

/-! A common cutoff and a common lower count apply to every positive
modulus in an exponentially growing range. -/
namespace Erdos478.CyclotomicWitness
open Finset Real Filter EffectiveResolvent ReflectedOrbit TrimmedSchur
open scoped Classical
noncomputable section

def deficit (p : ℕ) := p-1-((Ico 1 p).image (fun j ↦ j.factorial%p)).card

theorem uniform_class_one {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ,0 < γ ∧ ∀ᶠ X : ℕ in atTop, let T := log (log X)
      0 < T ∧ 0 < log T ∧ ∀ h : ℕ, 0 < h → (h:ℝ) ≤ exp (γ*T/log T) →
        exp (exp (γ*T/log T)) ≤ (((range (X+1)).filter fun p ↦ p.Prime ∧ h∣p-1 ∧
          4*T ≤ (deficit p:ℝ)*(log T-log (log T)+log 16-3+ε)).card : ℝ) := by
  obtain ⟨d,large⟩ := exists_nat_gt (8*log 2/ε)
  have dp : 0<(d:ℝ) := lt_trans (by positivity) large
  have dn : 0<d := by exact_mod_cast dp
  have cost : 4*log 2/d≤ε/2 := by
    apply (div_le_iff₀ dp).mpr
    linarith only [(div_lt_iff₀ hε).mp large]
  let γ : ℝ := 1/(16*d)
  refine ⟨γ,by dsimp [γ];positivity,?_⟩
  filter_upwards [abundant_moduli d (300*d) dn (half_pos hε),
    loglog_tends.eventually_gt_atTop 0,(tendsto_log_atTop.comp (tendsto_log_atTop.comp loglog_tends)).eventually_ge_atTop
      (log 16-3+ε)] with X important positive largeLog
  let T := log (log X)
  let a := log T-log (log T)+log 16-3+ε
  change 0<T at positive
  change log 16-3+ε≤log (log T) at largeLog
  obtain ⟨tp,n,_,hn,hl,count⟩ := important
  change 0<log T at tp
  let Q := n*(n+1)
  have npos : 0<n := by omega
  have qpos : 0<(Q:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos npos (Nat.succ_pos _))
  have hQA : 4*T≤(Q:ℝ)*a := by
    rw [show (Q:ℝ)=(n:ℝ)*(n+1) by simp [Q]]
    apply hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp [a,T]
    linarith only [cost]
  have apos : 0≤a := by by_contra! neg;linarith [mul_neg_of_pos_of_neg qpos neg]
  have upper : a≤log T := by dsimp [a];linarith only [largeLog]
  have qscale := hQA.trans (mul_le_mul_of_nonneg_left upper qpos.le)
  have en : 0<8*d := by omega
  have lim : 2*(8*d)≤Q := (by omega : 2*(8*d)≤n).trans (by
    change n≤n*(n+1);simpa using Nat.mul_le_mul_left n (show 1≤n+1 by omega))
  have lower : γ*T/log T≤2*(Q:ℝ)/(16*((8*d:ℕ):ℝ)) := by
    dsimp [γ]
    push_cast
    field_simp [dp.ne',tp.ne']
    linarith only [qscale]
  have cp := (exp_le_exp.mpr lower).trans (first_exponential en lim)
  have mp := (exp_le_exp.mpr (exp_le_exp.mpr lower)).trans (count_exponential en lim)
  refine ⟨positive,tp,?_⟩
  intro h hp hw
  let H := max h 2
  have sub : h∣H := by
    by_cases eq : h=1
    · rw [eq];exact one_dvd _
    · change h∣max h 2
      rw [max_eq_left (by omega)]
  have hs : h≤2^(periodBudget n d) := by exact_mod_cast hw.trans cp
  have small : H≤2^(periodBudget n d) := by
    have ej : 1≤periodBudget n d := (Nat.le_div_iff_mul_le en).mpr (by change 1*(8*d)≤Q;omega)
    exact max_le hs (by simpa using Nat.pow_le_pow_right (by decide : 0<2) ej)
  have mass := count H (show 1<H by dsimp [H];omega) small
  apply mp.trans
  have inclusion : ((range (X+1)).filter (Witness n H)) ⊆
      ((range (X+1)).filter fun p ↦ p.Prime ∧ h∣p-1 ∧ 4*T≤(deficit p:ℝ)*a) := by
    intro p hit
    obtain ⟨hx,⟨prime,_,_,bound⟩,order⟩ := mem_filter.mp hit
    apply mem_filter.mpr
    refine ⟨hx,prime,sub.trans order,hQA.trans (mul_le_mul_of_nonneg_right ?_ apos)⟩
    exact_mod_cast (by unfold deficit;change _+Q≤p-1 at bound;omega : Q≤deficit p)
  exact_mod_cast mass.le.trans (card_le_card inclusion)

#print axioms deficit
#print axioms uniform_class_one
end
end Erdos478.CyclotomicWitness
