import Erdos722NormalizedSublineSupport

/-! Every puncture on a standard subfield line induces a complete subsystem. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

theorem subfield_infty (S : Subfield K) {U : Finset (OnePoint K)}
    (mem : ∀ p : OnePoint K, p∈U ↔ overField S p) : closedAt ∞ U := by
  intro B hb h3 p hp
  obtain ⟨no,card,sum⟩ := (centered_infty B).mp hb
  by_contra bad
  have sub : B∩U ⊆ B.erase p := fun x hx ↦ mem_erase.mpr
    ⟨fun e ↦ bad (e ▸ (mem_inter.mp hx).2),(mem_inter.mp hx).1⟩
  have eq : B∩U=B.erase p := eq_of_subset_of_card_le sub (by rwa [card_erase_of_mem hp,card])
  have rest (x : OnePoint K) (hx : x∈B.erase p) : coord x∈S := by
    have h := (mem x).mp ((mem_inter.mp (eq ▸ hx)).2)
    cases x with
    | infty => exact S.zero_mem
    | coe a => exact h
  have good := S.sum_mem rest
  have cancel : (∑ x ∈ B.erase p,coord x)+coord p=0 := (sum_erase_add B coord hp).trans sum
  have cp : coord p∈S := (CharTwo.add_eq_zero.mp cancel) ▸ good
  apply bad
  cases p with
  | infty => exact (no hp).elim
  | coe a => exact (mem _).mpr cp

omit [CharP K 2] in
theorem reciprocal_overField (S : Subfield K) {a : K} (ha : a∈S) (p : OnePoint K) :
    overField S (reciprocalChart a • p) ↔ overField S p := by
  cases p with
  | infty => simp only [chart_infty,overField];exact iff_of_true S.zero_mem trivial
  | coe x =>
    by_cases e : x=a
    · subst x
      simp only [chart_pole,overField];exact iff_of_true trivial ha
    · rw [chart_finite e]
      change 1/(x-a)∈S ↔ x∈S
      rw [one_div]
      refine ⟨fun h ↦ ?_,fun h ↦ S.inv_mem (S.sub_mem h ha)⟩
      have diff : x-a∈S := by simpa only [inv_inv] using S.inv_mem h
      simpa only [sub_add_cancel] using S.add_mem diff ha

theorem standard_closed (S : Subfield K) {U : Finset (OnePoint K)}
    (mem : ∀ p : OnePoint K, p∈U ↔ overField S p) {t : OnePoint K} (ht : t∈U) : closedAt t U := by
  cases t with
  | infty => exact subfield_infty S mem
  | coe a =>
    let g := reciprocalChart a
    have ha : a∈S := (mem _).mp ht
    have eq (p : OnePoint K) : p∈move g U ↔ overField S p := by
      obtain ⟨x,hx⟩ := (MulAction.toPerm g).surjective p
      change g • x = p at hx
      subst p
      exact ((mem_move g U x).trans (mem x)).trans (reciprocal_overField S ha x).symm
    apply (closedAt_move g (↑a) U).mp
    simpa only [g,chart_pole] using subfield_infty S eq

theorem subfieldLine_closed {U : Finset (OnePoint K)} (line : isSubfieldLine U) {t : OnePoint K}
    (ht : t∈U) : closedAt t U := by
  obtain ⟨S,g,h⟩ := line
  have mem (p : OnePoint K) := (member_in_chart g U p).trans (h p)
  have th : g⁻¹ • t∈move g⁻¹ U := (mem_move g⁻¹ U t).mpr ht
  exact (closedAt_move g⁻¹ t U).mp (standard_closed S mem th)

#print axioms subfield_infty
#print axioms reciprocal_overField
#print axioms subfieldLine_closed
end Erdos722.TwoPunctures
