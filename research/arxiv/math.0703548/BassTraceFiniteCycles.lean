import BassTraceFrobeniusTransport
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! A Frobenius-stable rank vector separates into finite power cycles. -/

set_option pp.fullNames true

open Function Finset
namespace Arxiv.«math.0703548».PrimeCycles

variable {R G : Type*} [CommRing R] [Group G] {p : ℕ} [Fact p.Prime] [CharP R p]

theorem support_image (v : ConjClasses G →₀ R) (fixed : v = transport p v) :
    ∀ [DecidableEq (ConjClasses G)], v.support.image (classPower p) = v.support := by
  intro _
  symm
  apply Finset.eq_of_subset_of_card_le _ Finset.card_image_le
  intro c hc
  let w := v.mapRange (frobenius R p) (map_zero _)
  have nz : (w.mapDomain (classPower p)) c ≠ 0 := by
    change transport p v c ≠ 0
    rw [←fixed]
    exact Finsupp.mem_support_iff.mp hc
  by_contra hn
  apply nz
  apply Finsupp.mapDomain_of_not_mem_image_support
  rintro ⟨a,ha,rfl⟩
  exact hn (mem_image_of_mem _ (Finsupp.support_mapRange ha))

theorem value_at_power (v : ConjClasses G →₀ R) (fixed : v = transport p v) {c : ConjClasses G}
    (hc : c ∈ v.support) : v (classPower p c) = (v c)^p := by
  classical
  have inj : Set.InjOn (classPower p) (v.support : Set (ConjClasses G)) :=
    card_image_iff.mp (congrArg Finset.card (support_image v fixed))
  let w := v.mapRange (frobenius R p) (map_zero _)
  calc
    v (classPower p c) = (w.mapDomain (classPower p)) (classPower p c) :=
      congrArg (fun u : ConjClasses G →₀ R => u (classPower p c)) fixed
    _ = w c := by
      rw [Finsupp.mapDomain_apply_eq_sum]
      apply sum_eq_single c
      · intro a ha ne
        have h := mem_filter.mp ha
        exact (ne (inj (Finsupp.support_mapRange h.1) hc h.2)).elim
      · intro hn
        apply Finsupp.notMem_support_iff.mp
        intro h
        exact hn (mem_filter.mpr ⟨h,rfl⟩)
    _ = (v c)^p := rfl

theorem bounded_cycle (v : ConjClasses G →₀ R) (fixed : v = transport p v) {c : ConjClasses G}
    (hc : c ∈ v.support) : ∃ d : ℕ, 0 < d ∧ d ≤ v.support.card ∧
      (classPower p)^[d] c = c ∧ (v c)^(p^d) = v c := by
  classical
  let f : v.support → v.support := fun x =>
    ⟨classPower p x.1,by simpa only [support_image v fixed] using mem_image_of_mem (classPower p) x.2⟩
  have inj' := card_image_iff.mp (congrArg Finset.card (support_image v fixed))
  have inj : Injective f := fun x y e => Subtype.ext (inj' x.2 y.2 (congrArg Subtype.val e))
  let x : v.support := ⟨c,hc⟩
  let d := minimalPeriod f x
  have per : f^[d] x = x := isPeriodicPt_minimalPeriod f x
  have forget : Semiconj Subtype.val f (classPower p) := fun _ => rfl
  have coeff : Semiconj (fun t : v.support => v t.1) f (fun r : R => r^p) :=
    fun t => value_at_power v fixed t.2
  have powit (j : ℕ) (r : R) : (fun a : R => a^p)^[j] r = r^(p^j) := by
    induction j generalizing r with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply,ih,←pow_mul,pow_succ']
  refine ⟨d,minimalPeriod_pos_of_mem_periodicPts (inj.mem_periodicPts x),?_,?_,?_⟩
  · simpa [d] using (minimalPeriod_le_card (f:=f) (x:=x))
  · exact ((forget.iterate_right d) x).symm.trans (congrArg Subtype.val per)
  · rw [←powit]
    exact ((coeff.iterate_right d) x).symm.trans (congrArg (fun t : v.support => v t.1) per)

#print axioms Arxiv.«math.0703548».PrimeCycles.support_image
#print axioms Arxiv.«math.0703548».PrimeCycles.value_at_power
#print axioms Arxiv.«math.0703548».PrimeCycles.bounded_cycle
end Arxiv.«math.0703548».PrimeCycles
