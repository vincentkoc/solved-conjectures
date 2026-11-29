import HosoyaJointUnitMass
import HosoyaJointGcdFrequencyLimit
import HosoyaPrimeAtomResidues

/-! Residue classes witnessing a whole finite pattern, and a union
bound for the surviving incidences of large common primes. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology IndexDivisors PrimeGcdAtoms ShiftedGcdLaw ShiftedPrimeTails
open scoped Classical
noncomputable section

def shifts (F : Finset Test) := insert 0 (F.image Test.c)
def classes (F : Finset Test) (A a B : ℕ) :=
  combine (coprime_roughProduct A B) {a} (allowed (shifts F) (roughProduct A B))

theorem classes_card (F : Finset Test) {A a : ℕ} (lt : a<A) (B : ℕ) :
    (classes F A a B).card=(allowed (shifts F) (roughProduct A B)).card := by
  rw [classes,allowed,combine_card (coprime_roughProduct A B) (singleton_subset_iff.mpr (mem_range.mpr lt))
    (filter_subset ..),card_singleton,one_mul]

theorem classes_sub {F : Finset Test} {c A a B : ℕ} (incl : c∈shifts F) :
    classes F A a B⊆candidates A a c B := by
  intro v hv
  obtain ⟨⟨u,b⟩,pair,eq⟩ := mem_image.mp hv
  obtain ⟨ua,good⟩ := mem_product.mp pair
  obtain ⟨lt,unit⟩ := mem_filter.mp good
  refine mem_image.mpr ⟨(u,b),mem_product.mpr ⟨ua,mem_filter.mpr ⟨lt,?_,unit c incl⟩⟩,eq⟩
  simpa only [Nat.add_zero] using unit 0 (mem_insert_self ..)

theorem classes_reduced (F : Finset Test) {A a B : ℕ} (ap : 0<A) (au : a.Coprime A) :
    classes F A a B⊆reduced (A*roughProduct A B) := by
  intro v hv
  obtain ⟨lt,unit,_⟩ := candidate_properties ap au (classes_sub (c:=0) (mem_insert_self ..) hv)
  exact mem_filter.mpr ⟨mem_range.mpr lt,unit⟩

def large (x B : ℕ) (t : Test) := x.primesLE.filter fun p => ((commonPrimes t.c t.r t.d p).filter (B≤·)).Nonempty

theorem large_le (x B : ℕ) (t : Test) : (large x B t).card≤tailCount x t.c t.r t.d B := by
  unfold tailCount
  calc
    _ = ∑ _p∈large x B t,1 := by simp
    _ ≤ ∑ p∈large x B t,((commonPrimes t.c t.r t.d p).filter (B≤·)).card :=
      sum_le_sum fun p hp => card_pos.mpr (mem_filter.mp hp).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)

theorem classes_count (F : Finset Test) (ok : good F) {A a : ℕ} (ap : 0<A) (ret : A∣Nat.fib A)
    (lt : a<A) (au : a.Coprime A) (pad : ∀ t∈F,t.k^2∣A) (localOk : localHit F A a) (B x : ℕ) :
    (inClasses x (A*roughProduct A B) (classes F A a B)).card≤
      (seeds F x).card+∑ t∈F,tailCount x t.c t.r t.d B := by
  have cover : inClasses x (A*roughProduct A B) (classes F A a B)⊆seeds F x∪F.biUnion (large x B) := by
    intro p hp
    obtain ⟨px,h⟩ := mem_filter.mp hp
    by_cases yes : hit F p
    · exact mem_union_left _ (mem_filter.mpr ⟨px,yes⟩)
    unfold hit at yes
    push Not at yes
    obtain ⟨t,ht,no⟩ := yes
    have cand := classes_sub (mem_insert_of_mem (mem_image_of_mem Test.c ht)) h
    obtain ⟨q,hq,big⟩ := (candidate_good ap ret lt au (pad t ht) (ok t ht).2
      (Nat.mem_primesLE.mp px).2 (localOk t ht) cand).resolve_left no
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨px,q,mem_filter.mpr ⟨hq,big⟩⟩⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun t _ => large_le x B t)) _))

#print axioms classes_card
#print axioms classes_count
end
end Arxiv.«2211.10788».JointPrimeGcd
