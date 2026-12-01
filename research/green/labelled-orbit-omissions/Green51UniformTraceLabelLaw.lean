import Green51IndependentLabelIndicators
import Green51RankedLabelDiscrepancies

/-! # Labelled independent thinning for uniform sparse trace constraints -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51SparseOrbitCounts
open scoped Topology Classical BigOperators

namespace Green51LabelledOmissions

variable {α : Type*}

theorem inclusion_fintype {X : Type*} (i j : Fintype X) (Y : X → Finset α) (R : Finset α) :
    @inclusion α X i Y R = @inclusion α X j Y R := by
  rw [Subsingleton.elim i j]

noncomputable def coinSet (D : Finset α) (n : ℕ) : (α → Fin n → Fin 2) → Finset α :=
  independentSet D (fun _ => 0)

theorem coin_inclusion [Fintype α] (D R : Finset α) (sub : R⊆D) (n : ℕ) :
    inclusion (coinSet D n) R=(rate n)^R.card := by
  unfold coinSet
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,rate] using
    independent_inclusion D R sub (fun _ : Fin n => (0:Fin 2))

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem trace_inclusion_difference (D : Finset (K×K)) (nz : ∀ y∈D,y≠0)
    (w : F) (n r : ℕ) (ε : ℝ) (ep : 0≤ε)
    (pairs : ∀ a,((pairRows D a).card:ℝ)≤(D.card:ℝ)^2*ε) :
    orderDifference D r (inclusion (omitted (n:=n) D w)) (inclusion (coinSet D n)) ≤
      ∑ d∈range r,(patternCount r d:ℝ)*(D.card*rate n)^d*ε := by
  apply (ordered_upper _ _ _ _).trans
  calc
    _ = ∑ x∈distinctDraws D r,traceDifference x w n := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨ins,inj⟩ := (distinct_draws_mem _ _).mp hx
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp (tuple_in_draw hx)
      rw [tuple_inclusion D w n r x ins]
      unfold traceDifference
      apply congrArg (fun v : ℝ => |passingMass x (fun _ => w) n-v|)
      have coin := coin_inclusion D (tupleSet x) sub n
      rw [sz] at coin
      exact (inclusion_fintype _ _ _ _).trans coin
    _ ≤ _ := ordered_discrepancy D nz w n r ε ep pairs

theorem uniform_trace_variation {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)] (D : (i : ℕ) → Finset (K i×K i))
    (w : ℕ → F) (n : ℕ → ℕ) (ε : ℕ → ℝ) (lam : ℝ)
    (nz : ∀ i y,y∈D i → y≠0) (ep : ∀ i,0≤ε i)
    (pairs : ∀ i a,((pairRows (D i) a).card:ℝ)≤((D i).card:ℝ)^2*ε i)
    (scale : Tendsto (fun i => ((D i).card:ℝ)*rate (n i)) atTop (𝓝 lam))
    (rare : Tendsto (fun i => rate (n i)) atTop (𝓝 0)) (thin : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => variation (omitted (n:=n i) (D i) (w i)) (coinSet (D i) (n i))) atTop (𝓝 0) := by
  apply variation_limit D _ _ lam (fun _ _ => filter_subset _ _) (fun _ _ => independent_subset _ _ _)
  · intro r
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sparse_rank_error scale thin r)
    · intro i
      exact sum_nonneg (fun _ _ => abs_nonneg _)
    · intro i
      exact trace_inclusion_difference (D i) (nz i) (w i) (n i) r (ε i) (ep i) (pairs i)
  · exact critical_moments D w n ε lam nz ep pairs scale rare thin

end Green51LabelledOmissions

#print axioms Green51LabelledOmissions.inclusion_fintype
#print axioms Green51LabelledOmissions.coinSet
#print axioms Green51LabelledOmissions.coin_inclusion
#print axioms Green51LabelledOmissions.trace_inclusion_difference
#print axioms Green51LabelledOmissions.uniform_trace_variation
