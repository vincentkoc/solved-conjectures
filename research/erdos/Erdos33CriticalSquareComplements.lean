import Erdos33UniformRowEstimate

/-! Sharp-scale square completions become equidistributed modulo every
fixed odd modulus. The conclusion also holds along a single sequence of
finite cutoffs with a different complement at each cutoff. -/

open Filter Finset Real Erdos33FiniteWeightedCover Erdos33ResidueHistogram
  Erdos33UniformRowEstimate Erdos33ResidueDiscrepancy
open scoped Topology

namespace Erdos33CriticalSquareComplements

theorem sparse_prime_class {p : ℕ} [prime : Fact p.Prime] (odd : Odd p) {c d : ℝ}
    (gap : ((p:ℝ)-1)*c+p*d<4*p/π) :
    ∀ᶠ X : ℕ in atTop, ∀ A : Finset ℕ, (∀ a∈A,a ≤ X) → covers A X →
      ∀ i : ZMod p, (count A i:ℝ) ≤ d*sqrt X → c*sqrt X ≤ A.card := by
  filter_upwards [uniform_lower gap] with X h
  intro A old cv i sparse
  have low := h A old cv i
  rw [prime_score odd] at low
  have pp : (1:ℝ)<p := by exact_mod_cast prime.out.one_lt
  apply le_of_mul_le_mul_left (a:=(p:ℝ)-1) _ (by linarith)
  nlinarith only [low,mul_le_mul_of_nonneg_left sparse (Nat.cast_nonneg p)]

theorem along {q : ℕ} [NeZero q] (odd : Odd q) (X : ℕ → ℕ)
    (grow : Tendsto X atTop atTop) (A : ℕ → Finset ℕ)
    (old : ∀ n,∀ a∈A n,a ≤ X n) (cv : ∀ n,covers (A n) (X n))
    (crit : Tendsto (fun n => ((A n).card:ℝ)/sqrt (X n)) atTop (𝓝 (4/π))) (i : ZMod q) :
    Tendsto (fun n => (count (A n) i:ℝ)/sqrt (X n)) atTop (𝓝 (4/(π*q))) := by
  have qp : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  let diff := fun n => (count (A n) i:ℝ)/sqrt (X n)-(((A n).card:ℝ)/sqrt (X n))/q
  have err : Tendsto diff atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    let c := 4*(q:ℝ)/π-ε/2
    obtain ⟨t,tp,ev⟩ := floor_choice (q:=q) (c:=c) (by dsimp [c];linarith)
    have upper := crit.eventually_lt_const (show 4/π < 4/π+ε/(2*q) from lt_add_of_pos_right _ (by positivity))
    filter_upwards [grow.eventually ev,grow.eventually_ge_atTop q,upper] with n lower large upper
    let r := sqrt (X n:ℝ)
    have rp : 0<r := sqrt_pos.2 (by exact_mod_cast (NeZero.pos q).trans_le large)
    have disc := finite_discrepancy odd (by omega) (A n) (old n) (cv n) i tp
    have up := (div_lt_iff₀ rp).mp upper
    have prod := mul_lt_mul_of_pos_left up qp
    have coeff : (q:ℝ)*((4/π+ε/(2*q))*r)-c*r=ε*r := by dsimp [c];field_simp;ring
    have cap : |(count (A n) i:ℝ)-((A n).card:ℝ)/q|<ε*r := by
      change c*r ≤ _ at lower
      linarith only [disc,prod,coeff,lower]
    rw [Real.dist_eq,sub_zero]
    have form : diff n=((count (A n) i:ℝ)-((A n).card:ℝ)/q)/r := by dsimp [diff,r];ring
    rw [form,abs_div,abs_of_pos rp]
    exact (div_lt_iff₀ rp).mpr cap
  have joined := err.add (crit.div_const (q:ℝ))
  have c : (0:ℝ)+4/π/q=4/(π*q) := by rw [zero_add,div_div]
  rw [c] at joined
  exact joined.congr (fun n => by dsimp [diff];ring)

noncomputable def basisPrefix (S : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter (fun x => x∈S)

theorem prefix_covers (S : Set ℕ) (basis : Erdos33.AdditiveBasisCondition S) (X : ℕ) :
    covers (basisPrefix S X) X := by
  classical
  intro n nX
  obtain ⟨s,a,ha,eq⟩ := basis n
  exact ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),ha⟩,s,eq.symm⟩

theorem positive_count (S : Set ℕ) (basis : Erdos33.AdditiveBasisCondition S) (X : ℕ) :
    (basisPrefix S X).card=(S∩Set.Icc 1 X).ncard+1 := by
  classical
  obtain ⟨s,a,ha,eq⟩ := basis 0
  have az : a=0 := by omega
  have zero : 0∈basisPrefix S X := mem_filter.mpr ⟨by simp,az ▸ ha⟩
  have exactSet : (↑((basisPrefix S X).erase 0):Set ℕ)=S∩Set.Icc 1 X := by
    ext n
    change (n ∈ (basisPrefix S X).erase 0) ↔ n∈S ∧ 1≤n ∧ n≤X
    simp only [mem_erase,basisPrefix,mem_filter,mem_range]
    constructor
    · rintro ⟨hn,hnX,hs⟩
      exact ⟨hs,by omega,by omega⟩
    · rintro ⟨hs,hn,hnX⟩
      exact ⟨by omega,by omega,hs⟩
  rw [←exactSet,Set.ncard_coe_finset,card_erase_of_mem zero]
  have := card_pos.mpr (show (basisPrefix S X).Nonempty from ⟨0,zero⟩)
  omega

theorem host_critical {q : ℕ} [NeZero q] (odd : Odd q) (S : Set ℕ)
    (basis : Erdos33.AdditiveBasisCondition S) (X : ℕ → ℕ) (grow : Tendsto X atTop atTop)
    (crit : Tendsto (fun n => ((S∩Set.Icc 1 (X n)).ncard:ℝ)/sqrt (X n)) atTop (𝓝 (4/π)))
    (i : ZMod q) :
    Tendsto (fun n => (count (basisPrefix S (X n)) i:ℝ)/sqrt (X n)) atTop (𝓝 (4/(π*q))) := by
  classical
  have rootsUp := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have extra : Tendsto (fun n => 1/sqrt (X n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop rootsUp
  apply along odd X grow (fun n => basisPrefix S (X n))
    (fun n _ hx => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)) (fun n => prefix_covers S basis (X n))
  simpa only [positive_count S basis,Nat.cast_add,Nat.cast_one,add_div,add_zero] using
    (show Tendsto (fun n => ((S∩Set.Icc 1 (X n)).ncard:ℝ)/sqrt (X n)+1/sqrt (X n)) atTop (𝓝 (4/π+0))
      from crit.add extra)

end Erdos33CriticalSquareComplements
