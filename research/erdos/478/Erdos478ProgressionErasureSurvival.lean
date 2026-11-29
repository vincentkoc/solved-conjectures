import Erdos478ProgressionPairSelection
import Erdos478DeficitAfterWindowErasures

/-! Count surviving distinct factorial collisions simultaneously for every
collection of modular progressions chosen at a given prime. -/
namespace Erdos478.ProgressionErasures
open Finset Filter Topology PrimeSpacing RobustHalves SplittingDensity
open scoped Classical
noncomputable section

def survives (b D p H : ℕ) : Prop :=
  ∀ J∈({Ico 1 (p/2),Ioo (p/2) p} : Finset (Finset ℕ)),
    ∀ W : Finset (Finset ℕ), W.card≤b → (∀ w∈W,InProgression p H w) →
      let S := J \ W.biUnion id
      (S.image (fun i => i.factorial % p)).card+D≤S.card

/-- Any two prescribed indices already fit a progression of span one. -/
theorem two_points_span_one (p x y : ℕ) : InProgression p 1 {x,y} := by
  refine ⟨x,(y:ZMod p)-x,?_⟩
  intro z mem
  rcases (by simpa only [mem_insert,mem_singleton] using mem : z=x ∨ z=y) with rfl|rfl
  · exact ⟨0,by decide,by simp⟩
  · exact ⟨1,le_rfl,by simp⟩

theorem survives_mono {b D p h H : ℕ} (le : h≤H) (good : survives b D p H) :
    survives b D p h := by
  intro J half W lim short
  apply good J half W lim
  intro w hw
  obtain ⟨s,d,hits⟩ := short w hw
  refine ⟨s,d,?_⟩
  intro x hx
  obtain ⟨i,hi,eq⟩ := hits x hx
  exact ⟨i,hi.trans le,eq⟩

private theorem erasure_count {n p : ℕ} (x k : Fin n → ℕ) (J : Finset ℕ)
    (W : Finset (Finset ℕ)) (ends : ∀ i,x i∈J ∧ x i+k i∈J)
    (upper : Function.Injective (fun i => x i+k i)) (apart : ∀ i j,x i≠x j+k j)
    (same : ∀ i,(x i).factorial%p=(x i+k i).factorial%p)
    (two : ∀ w∈W,(univ.filter (fun i => x i∈w ∨ x i+k i∈w)).card≤2) :
    let S := J \ W.biUnion id
    (S.image (fun i => i.factorial % p)).card+n≤S.card+2*W.card := by
  let lost (w : Finset ℕ) := univ.filter (fun i => x i∈w ∨ x i+k i∈w)
  let bad := W.biUnion lost
  let keep := univ \ bad
  let S := J \ W.biUnion id
  have size : bad.card≤2*W.card := card_biUnion_le.trans ((sum_le_sum two).trans_eq (by simp [Nat.mul_comm]))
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
  change (S.image (fun i => i.factorial % p)).card+n≤S.card+2*W.card
  omega

theorem survival_from_bands (S : List (ℕ × ℕ)) {lo b D : ℕ} (bands : Bands lo S)
    (enough : D+2*b≤S.length) : ∀ᶠ p : ℕ in atTop,p.Prime → Active S p →
      ∀ H,¬Obstructed (commonForm (bandCap S)) p H → survives b D p H := by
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
  obtain ⟨x,k,data,inc,gaps⟩ := select_pairs bands populated no (fun a ha =>
    (le_sup (f:=cutoff) (mem_range.mpr (show a < K + 1 from Nat.lt_succ_of_le ha))).trans_lt cuts) J half
  have pairs (i) := (data i).1
  have cap (i) := (data i).2.1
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
    (fun i => (pairs i).2.2.2) (fun w hw => at_most_two x k pairs cap inc gaps size good w (short w hw))
  dsimp only at bound ⊢
  omega

#print axioms two_points_span_one
#print axioms survives_mono
#print axioms survival_from_bands
end
end Erdos478.ProgressionErasures
