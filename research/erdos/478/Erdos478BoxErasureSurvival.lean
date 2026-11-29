import Erdos478BoxCollisionCapacity
import Erdos478DeficitAfterWindowErasures

/-! Count surviving distinct factorial collisions simultaneously for every
collection of modular boxes of fixed rank chosen at a given prime. -/
namespace Erdos478.AffineEndpointSets
open ProgressionErasures Finset Filter Topology PrimeSpacing RobustHalves SplittingDensity
open scoped Classical
noncomputable section

def BoxSurvival (r b D p H : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ), W.card≤b → (∀ w∈W,InBox p r H w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial % p)).card+D≤S.card

theorem box_survival_mono {r b D p h H : ℕ} (le : h≤H) (good : BoxSurvival r b D p H) :
    BoxSurvival r b D p h := by
  intro J half W small boxes
  apply good J half W small
  intro w hw
  obtain ⟨o,g,rows⟩ := boxes w hw
  refine ⟨o,g,?_⟩
  intro x hx
  obtain ⟨c,short,eq⟩ := rows x hx
  exact ⟨c,fun j => (short j).trans le,eq⟩

private theorem erasure_count {n s p : ℕ} (x k : Fin n → ℕ) (J : Finset ℕ)
    (W : Finset (Finset ℕ)) (ends : ∀ i,x i∈J ∧ x i+k i∈J)
    (upper : Function.Injective (fun i => x i+k i)) (apart : ∀ i j,x i≠x j+k j)
    (same : ∀ i,(x i).factorial%p=(x i+k i).factorial%p)
    (loss_per_set : ∀ w∈W,(univ.filter (fun i => x i∈w ∨ x i+k i∈w)).card ≤ s) :
    let S := J \ W.biUnion id
    (S.image (fun i => i.factorial % p)).card+n≤S.card+s*W.card := by
  let lost (w : Finset ℕ) := univ.filter (fun i => x i∈w ∨ x i+k i∈w)
  let bad := W.biUnion lost
  let keep := univ \ bad
  let S := J \ W.biUnion id
  have size : bad.card ≤ s*W.card := card_biUnion_le.trans ((sum_le_sum loss_per_set).trans_eq (by simp [Nat.mul_comm]))
  have live (i) (hi : i∈keep) : x i∈S ∧ x i+k i∈S := by
    have clear : ∀ w∈W,¬(x i∈w ∨ x i+k i∈w) := by
      intro w hw hit
      exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨mem_univ _,hit⟩⟩)
    refine ⟨mem_sdiff.mpr ⟨(ends i).1,?_⟩,mem_sdiff.mpr ⟨(ends i).2,?_⟩⟩
    · intro hit
      obtain ⟨w,hw,yes⟩ := mem_biUnion.mp hit
      exact clear w hw (Or.inl yes)
    · intro hit
      obtain ⟨w,hw,yes⟩ := mem_biUnion.mp hit
      exact clear w hw (Or.inr yes)
  have bound := paired_image_bound S keep x (fun i => x i+k i) (fun i => i.factorial%p)
    (fun i hi => (live i hi).2) (fun i hi => (live i hi).1) upper.injOn
    (fun i _ j _ => apart i j) (fun i _ => same i)
  have rest : n≤keep.card+bad.card := by
    simpa only [keep,card_univ,Fintype.card_fin] using
      (card_le_card_sdiff_add_card (s:=univ) (t:=bad))
  change (S.image (fun i => i.factorial % p)).card+n≤S.card+s*W.card
  omega

theorem box_survival_from_bands (S : List (ℕ × ℕ)) {lo r b D : ℕ} (bands : Bands lo S)
    (enough : 2*(D+(r+1)*b)≤S.length) : ∀ᶠ p : ℕ in atTop,p.Prime → Active S p →
      ∀ H,¬Exceptional (obstruction (r+1) (bandCap S)) p (coefficientBound r H) → BoxSurvival r b D p H := by
  let K := bandCap S
  filter_upwards [eventually_gt_atTop ((K+2*K+2)^(K*K)),
    eventually_gt_atTop ((range (K+1)).sup cutoff)] with p large cuts pr populated H good
  let : Fact p.Prime := ⟨pr⟩
  have size : (0+2*K+2)^(K*K)<p :=
    (Nat.pow_le_pow_left (by omega) (K*K)).trans_lt large
  have no : ¬Cluster p K K := by
    rintro ⟨i,j,k,l,ci,cj,ki,lj,le,near,diff⟩
    have far := separated_of_large pr large ci cj ki lj le diff
    omega
  intro J half W small short
  obtain ⟨x₀,k₀,info,inc₀,gaps⟩ := select_pairs bands populated no (fun a ha =>
    (le_sup (f:=cutoff) (mem_range.mpr (show a < K + 1 from Nat.lt_succ_of_le ha))).trans_lt cuts) J half
  let n := D+(r+1)*b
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
  have bound := erasure_count x k J W (fun i => (data i).2.2) inj sep
    (fun i => (pairs i).2.2.2) (fun w hw => at_most_rank_succ x k pairs cap positive sq good (short w hw))
  have loss := Nat.mul_le_mul_left (r+1) small
  dsimp only [n] at bound
  dsimp only
  omega

#print axioms BoxSurvival
#print axioms box_survival_mono
#print axioms box_survival_from_bands
end
end Erdos478.AffineEndpointSets
