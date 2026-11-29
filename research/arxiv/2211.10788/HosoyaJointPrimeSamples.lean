import HosoyaPrimeAtomLocalTest
import HosoyaPrimeGcdTightness

/-! Finite prime samples for simultaneous exact shifted Hosoya gcd values. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Topology PrimeGcdAtoms ShiftedGcdLaw CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

structure Test where
  c : ℕ
  r : ℕ
  d : ℕ
  k : ℕ
  deriving DecidableEq

def hit (F : Finset Test) (n : ℕ) : Prop := ∀ t∈F,value t.c t.r t.d n=t.k
def localHit (F : Finset Test) (A n : ℕ) : Prop := ∀ t∈F,clipped A t.c t.r t.d n=t.k
def seeds (F : Finset Test) (x : ℕ) := x.primesLE.filter (hit F)
def localSeeds (F : Finset Test) (A x : ℕ) := x.primesLE.filter (localHit F A)
def localUnits (F : Finset Test) (A : ℕ) := (reduced A).filter (localHit F A)
def frequency (F : Finset Test) (x : ℕ) : ℝ := (seeds F x).card/(x.primeCounting:ℝ)
def good (F : Finset Test) := ∀ t∈F,0<t.d ∧ 0<t.k

theorem local_of_hit {F : Finset Test} {A p : ℕ} (pad : ∀ t∈F,t.k∣A) (h : hit F p) : localHit F A p :=
  fun t ht => by rw [clipped,h t ht,Nat.gcd_eq_right (pad t ht)]

theorem sample_clipping (F : Finset Test) (j x : ℕ) (pad : ∀ t∈F,t.k∣j.factorial) :
    (seeds F x).card≤(localSeeds F j.factorial x).card ∧
    (localSeeds F j.factorial x).card≤(seeds F x).card+∑ t∈F,(mismatches x j t.c t.r t.d).card := by
  have sub : seeds F x⊆localSeeds F j.factorial x := by
    intro p hp
    obtain ⟨px,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨px,local_of_hit pad h⟩
  let bad := F.biUnion fun t => mismatches x j t.c t.r t.d
  have cover : localSeeds F j.factorial x⊆seeds F x∪bad := by
    intro p hp
    obtain ⟨pr,h⟩ := mem_filter.mp hp
    by_cases yes : hit F p
    · exact mem_union_left _ (mem_filter.mpr ⟨pr,yes⟩)
    unfold hit at yes
    push Not at yes
    obtain ⟨t,ht,miss⟩ := yes
    exact mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨pr,fun eq => miss (eq.symm.trans (h t ht))⟩⟩)
  exact ⟨card_le_card sub,(card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))⟩

theorem joint_clip_error (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) {ε : ℝ} (ep : 0<ε) :
    ∃ J : ℕ,∀ᶠ x : ℕ in atTop,∀ j≥J,
      (∑ t∈F,((mismatches x j t.c t.r t.d).card:ℝ)/x.primeCounting)<ε := by
  induction F using Finset.induction_on generalizing ε with
  | empty => exact ⟨0,Eventually.of_forall (by intros;simp [ep])⟩
  | @insert t F no ih =>
    have valid : good F := fun i hi => ok i (mem_insert_of_mem hi)
    obtain ⟨J,old⟩ := ih valid (half_pos ep)
    obtain ⟨K,new⟩ := clipping_tightness bv t.c t.d (ok t (mem_insert_self ..)).1 (half_pos ep)
    refine ⟨max J K,?_⟩
    filter_upwards [old,new,eventually_ge_atTop (t.r*t.r)] with x h g rx
    intro j big
    rw [sum_insert no]
    have a := h j ((le_max_left ..).trans big)
    have b := g j ((le_max_right ..).trans big) t.r (Nat.le_sqrt.mpr rx)
    linarith only [a,b]

#print axioms sample_clipping
#print axioms joint_clip_error
end
end Arxiv.«2211.10788».JointPrimeGcd
