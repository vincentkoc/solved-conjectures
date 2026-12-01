import Green51DependentSurvivorEstimates

/-! # Linear independence of a bounded-mean sparse random subset -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51SparseOrbitCounts Green51LabelledOmissions
open scoped Topology Classical BigOperators

namespace Green51LabelledCoverPaths

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

noncomputable def hasDependence (D S : Finset V) : Prop :=
  ∃ r≤S.card,∃ x∈badDraws D r,tupleSet x ⊆ S

theorem coin_mean {V : Type*} [Fintype V] (D : Finset V) (n : ℕ) :
    orderMoment (coinSet D n) 1=D.card*rate n := by
  classical
  rw [orderMoment,subset_moment D (coinSet D n) (fun _ => independent_subset _ _ _)]
  calc
    _ = ∑ _∈D.powersetCard 1,rate n := by
      apply sum_congr rfl
      intro R hR
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hR
      have eq := coin_inclusion D R sub n
      rw [sz,pow_one] at eq
      exact (inclusion_fintype _ _ _ _).trans eq
    _ = _ := by simp

theorem cap_event {V : Type*} [Fintype V] (D : Finset V) (n B : ℕ) (pos : 0<B)
    (P₀ : Finset V → Prop) (O : ℕ → Finset V → Prop) (cost : ℕ → ℝ)
    (cert : ∀ S,P₀ S → ∃ r≤S.card,O r S)
    (each : ∀ r,event_mean (fun u => O r (coinSet D n u))≤cost r) :
    event_mean (fun u => P₀ (coinSet D n u)) ≤ (∑ r∈range B,cost r)+D.card*rate n/(B:ℝ) := by
  classical
  let P := fun u : V → Fin n → Fin 2 => P₀ (coinSet D n u)
  let A : Finset (Finset V) := univ.filter P₀
  have equiv (u : V → Fin n → Fin 2) : P u ↔ coinSet D n u∈A := by simp [P,A]
  have same : event_mean P=event_mean (fun u => coinSet D n u∈A) := by
    apply congrArg event_mean
    funext u
    exact propext (equiv u)
  have truncated : shortMass A B (coinSet D n) ≤
      event_mean (fun u => ∃ r∈range B,O r (coinSet D n u)) := by
    rw [short_identity]
    apply finite_mean_mono
    intro u
    split_ifs with y h h
    · rfl
    · obtain ⟨r,le,obs⟩ := cert _ ((equiv u).mpr y.1)
      exact (h ⟨r,mem_range.mpr (lt_of_le_of_lt le y.2),obs⟩).elim
    · norm_num
    · rfl
  have bd := (truncated.trans (marked_union (range B) (fun r u => O r (coinSet D n u)))).trans
    (sum_le_sum (fun r _ => each r))
  have tail := (abs_le.mp (short_error A B (coinSet D n) pos)).2
  rw [coin_mean] at tail
  change event_mean P ≤ _
  rw [same]
  linarith

theorem cap_dependence (D : Finset V) (n B : ℕ) (pos : 0<B) :
    event_mean (fun u => hasDependence D (coinSet D n u)) ≤
      (∑ r∈range B,(∑ d∈range r,(patternCount r d:ℝ)*(D.card:ℝ)^d)*(rate n)^r)+
        D.card*rate n/(B:ℝ) := by
  apply cap_event D n B pos _ (fun r S => ∃ x∈badDraws D r,tupleSet x ⊆ S) _ (fun _ h => h)
  exact fun r => dependent_bernoulli D r n

theorem vanishing_cap {P m : ℕ → ℝ} (cost : ℕ → ℕ → ℝ) {lam : ℝ}
    (nn : ∀ i,0≤P i) (level : ∀ r,Tendsto (fun i => cost r i) atTop (𝓝 0))
    (scale : Tendsto m atTop (𝓝 lam))
    (cap : ∀ i B,0<B → P i≤(∑ r∈range B,cost r i)+m i/(B:ℝ)) :
    Tendsto P atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun i => ha.trans_le (nn i))
  · intro a ha
    obtain ⟨B,hB⟩ := exists_nat_gt (max (lam/a) 0)
    have pos : (0:ℝ)<B := (le_max_right _ _).trans_lt hB
    have small : lam/(B:ℝ)<a := by
      apply (div_lt_iff₀ pos).mpr
      have h := (div_lt_iff₀ ha).mp ((le_max_left _ _).trans_lt hB)
      linarith [mul_comm a (B:ℝ)]
    have part := tendsto_finsetSum (range B) (fun r _ => level r)
    simp only [sum_const_zero] at part
    have bound := part.add (scale.div_const (B:ℝ))
    rw [zero_add] at bound
    filter_upwards [bound.eventually_lt_const small] with i hi
    exact (cap i B (by exact_mod_cast pos)).trans_lt hi

theorem sparse_independence {V : ℕ → Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module F (V i)]
    [∀ i,Fintype (V i)] (D : (i : ℕ) → Finset (V i)) (n : ℕ → ℕ) {lam : ℝ}
    (scale : Tendsto (fun i => ((D i).card:ℝ)*rate (n i)) atTop (𝓝 lam))
    (rare : Tendsto (fun i => rate (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => event_mean (fun u => hasDependence (D i) (coinSet (D i) (n i) u))) atTop (𝓝 0) := by
  apply vanishing_cap _ _ (fun r => lower_rank_error scale rare r) scale
    (fun i B => cap_dependence (D i) (n i) B)
  intro i
  rw [event_card]
  positivity

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.hasDependence
#print axioms Green51LabelledCoverPaths.coin_mean
#print axioms Green51LabelledCoverPaths.cap_event
#print axioms Green51LabelledCoverPaths.cap_dependence
#print axioms Green51LabelledCoverPaths.vanishing_cap
#print axioms Green51LabelledCoverPaths.sparse_independence
