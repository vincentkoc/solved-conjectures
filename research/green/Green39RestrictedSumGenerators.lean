import Mathlib

/-! # Compressing a finite set by injectivity of its short subset sums -/

open Finset
open scoped Pointwise Classical

namespace Green39RestrictedSumGenerators

variable {G : Type*} [AddCommGroup G]

def unique (r : ℕ) (X : Finset G) : Prop :=
  ∀ P ⊆ X, ∀ Q ⊆ X, P.card ≤ r → Q.card ≤ r → P.sum id = Q.sum id → P = Q

noncomputable def sums (r : ℕ) (X : Finset G) : Finset G :=
  ((X.powerset.filter fun U => U.card ≤ r).image fun U => U.sum id)

theorem mem_sums {r : ℕ} {X : Finset G} {g : G} :
    g ∈ sums r X ↔ ∃ U ⊆ X, U.card ≤ r ∧ U.sum id = g := by
  simp [sums, and_assoc]

omit [AddCommGroup G] in
theorem erase_sub {P X : Finset G} {t : G} (sub : P⊆insert t X) : P.erase t⊆X := by
  intro y hy
  exact (mem_insert.mp (sub (mem_of_mem_erase hy))).resolve_left (ne_of_mem_erase hy)

theorem remove {P : Finset G} {t : G} (h : t∈P) : t+(P.erase t).sum id=P.sum id := by
  simpa only [id_eq] using add_sum_erase P id h

theorem extension {X : Finset G} {t : G} {r : ℕ} (ok : unique r X)
    (outside : t ∉ sums r X - sums (r-1) X) : unique r (insert t X) := by
  intro P p Q q ps qs eq
  have old {U : Finset G} (inc : U⊆insert t X) (miss : t∉U) : U⊆X := by
    intro z hz
    exact (mem_insert.mp (inc hz)).resolve_left (fun e => miss (e ▸ hz))
  have force {P Q : Finset G} (inc : P⊆insert t X) (qsub : Q⊆X)
      (ps : P.card≤r) (qs : Q.card≤r) (hp : t∈P) (eq : P.sum id=Q.sum id) : False := by
    apply outside
    have bound : (P.erase t).card≤r-1 := by rw [card_erase_of_mem hp];omega
    refine Finset.mem_sub.mpr ⟨Q.sum id,mem_sums.mpr ⟨Q,qsub,qs,rfl⟩,
      (P.erase t).sum id,mem_sums.mpr ⟨_,erase_sub inc,bound,rfl⟩,?_⟩
    have e := (remove hp).trans eq
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using e.symm)
  by_cases hp : t∈P
  · by_cases hq : t∈Q
    · have e : (P.erase t).sum id = (Q.erase t).sum id :=
        add_left_cancel ((remove hp).trans (eq.trans (remove hq).symm))
      have same := ok _ (erase_sub p) _ (erase_sub q) ((card_le_card (erase_subset ..)).trans ps)
        ((card_le_card (erase_subset ..)).trans qs) e
      simpa only [insert_erase hp,insert_erase hq] using congrArg (insert t) same
    · exact (force p (old q hq) ps qs hp eq).elim
  · by_cases hq : t∈Q
    · exact (force q (old p hp) qs ps hq eq.symm).elim
    · exact ok _ (old p hp) _ (old q hq) ps qs eq

theorem encode (T : Finset G) {r : ℕ} (rp : 0<r) :
    ∃ X ⊆ T, unique r X ∧ T ⊆ sums r X - sums (r-1) X := by
  classical
  let F := T.powerset.filter (unique r)
  have nonempty : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro P p Q q _ _ _
    exact (subset_empty.mp p).trans (subset_empty.mp q).symm
  obtain ⟨X,hx,best⟩ := exists_max_image F card nonempty
  obtain ⟨inc,valid⟩ := mem_filter.mp hx
  have sub := mem_powerset.mp inc
  refine ⟨X,sub,valid,?_⟩
  intro t ht
  by_contra bad
  have miss : t∉X := by
    intro h
    apply bad
    refine Finset.mem_sub.mpr ⟨t, mem_sums.mpr ⟨{t},singleton_subset_iff.mpr h,by simp only [card_singleton];omega,by simp⟩,
      0,mem_sums.mpr ⟨∅,empty_subset _,by simp,by simp⟩,by simp⟩
  have feasible : insert t X∈F := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ht sub),extension valid bad⟩
  have upper := best _ feasible
  rw [card_insert_of_notMem miss] at upper
  omega

#print axioms extension
#print axioms encode

end Green39RestrictedSumGenerators
