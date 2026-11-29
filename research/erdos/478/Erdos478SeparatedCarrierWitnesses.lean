import Erdos478BoxCollisionCapacity

/-! Exact disjoint collision witnesses in both halves with squared
separation of all chosen gap lengths. -/
namespace Erdos478.DoublingErasures
open ProgressionErasures Finset Filter Topology PrimeSpacing RobustHalves SplittingDensity AffineEndpointSets
open scoped Classical
noncomputable section

theorem separated_band_witnesses (S : List (ℕ × ℕ)) {lo n : ℕ} (bands : Bands lo S)
    (enough : 2*n≤S.length) : ∀ᶠ p : ℕ in atTop,p.Prime → Active S p →
      ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
        ∃ x k : Fin n → ℕ,(∀ i,Collision p (x i) (k i)) ∧ (∀ i,k i≤bandCap S) ∧ (∀ i,1<k i) ∧
          (∀ i j,i<j → (k i)^2<k j) ∧ (∀ i,x i∈J ∧ x i+k i∈J) ∧
          Function.Injective (fun i => x i+k i) ∧ ∀ i j,x i≠x j+k j := by
  let K := bandCap S
  filter_upwards [eventually_gt_atTop ((K+2*K+2)^(K*K)),
    eventually_gt_atTop ((range (K+1)).sup cutoff)] with p large cuts pr populated J half
  let : Fact p.Prime := ⟨pr⟩
  have size : (0+2*K+2)^(K*K)<p :=
    (Nat.pow_le_pow_left (by omega) (K*K)).trans_lt large
  have no : ¬Cluster p K K := by
    rintro ⟨i,j,k,l,ci,cj,ki,lj,le,near,diff⟩
    have far := separated_of_large pr large ci cj ki lj le diff
    omega
  obtain ⟨x₀,k₀,info,inc₀,gaps⟩ := select_pairs bands populated no (fun a ha =>
    (le_sup (f:=cutoff) (mem_range.mpr (show a < K + 1 from Nat.lt_succ_of_le ha))).trans_lt cuts) J half
  obtain ⟨f,strict,positive,sq⟩ := alternate_bands (n:=n) enough k₀ (fun i => (info i).1.2.1) inc₀ gaps
  let x := x₀ ∘ f
  let k := k₀ ∘ f
  have data (i : Fin n) := info (f i)
  have inc : StrictMono k := inc₀.comp strict
  have pairs (i) : Collision p (x i) (k i) := (data i).1
  have cap (i) : k i≤K := (data i).2.1
  have ne {i j} (diff : i≠j) {a c : ℕ} (ai : a=x i ∨ a=x i+k i)
      (cj : c=x j ∨ c=x j+k j) : a≠c := by
    intro eq
    exact different_endpoints pr size (pairs i) (pairs j) (cap i) (cap j)
      (fun same => diff (inc.injective same)) ai cj (congrArg (fun u : ℕ => (u:ZMod p)) eq)
  have inj : Function.Injective (fun i => x i+k i) := by
    intro i j eq
    by_contra diff
    exact ne diff (Or.inr rfl) (Or.inr rfl) eq
  have sep (i j) : x i≠x j+k j := by
    by_cases eq : i=j
    · subst j
      have pos := (pairs i).2.1
      omega
    · exact ne eq (Or.inl rfl) (Or.inr rfl)
  exact ⟨x,k,pairs,cap,positive,sq,fun i => (data i).2.2,inj,sep⟩

#print axioms separated_band_witnesses
end
end Erdos478.DoublingErasures
