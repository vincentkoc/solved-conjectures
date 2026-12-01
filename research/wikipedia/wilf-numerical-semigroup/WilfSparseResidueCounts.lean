import WilfSparseLevels
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-! Coordinates counting the elements below the conductor in individual nonzero residue classes. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

variable {m : ℕ} {S : AddSubmonoid ℕ}

noncomputable def tally (S : AddSubmonoid ℕ) (hm : 0 < m) (i : Fin m) :=
  ((off S m).filter fun x => residue hm x=i).card

theorem tally_sum (S : AddSubmonoid ℕ) (hm : 0 < m) :
    ∑ i,tally S hm i=(off S m).card :=
  (card_eq_sum_card_fiberwise (f:=residue hm) (fun _ _ => mem_univ _)).symm

theorem tally_zero (hm : 0 < m) (i : Fin m) (hi : i.val=0) : tally S hm i=0 := by
  unfold tally
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ho,he⟩ := mem_filter.mp hx
  have hmod : x%m=0 := (congrArg Fin.val he).trans hi
  exact (mem_off.mp ho).2.2 (Nat.dvd_of_mod_eq_zero hmod)

theorem tally_at_nonzero (hS : IsNumericalSemigroup S) (hm : 0 < m) (hmem : m∈S)
    {K s : ℕ} (hs : s < m) (hc : conductor S=m*K+s+1) (i : Fin m) (hi : i.val≠0) :
    tally S hm i=ceiling K s i.val-level hS hm i := by
  have hset : (off S m).filter (fun x => residue hm x=i)=
      (Ico (level hS hm i) (ceiling K s i.val)).image (fun q => point m q i.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ho,he⟩ := mem_filter.mp hx
      obtain ⟨hb,hxS,_⟩ := mem_off.mp ho
      have hp : point m (x/m) i.val=x := he ▸ split_point hm x
      apply mem_image.mpr
      exact ⟨x/m,mem_Ico.mpr ⟨(level_le_iff hS hm hmem i _).mpr (by rw [hp]; exact hxS),
        (point_below hs i _).mp (by rw [hp,← hc]; exact hb)⟩,hp⟩
    · intro hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨hlo,hup⟩ := mem_Ico.mp hq
      have he := point_residue hm q i
      refine mem_filter.mpr ⟨mem_off.mpr ⟨hc ▸ (point_below hs i q).mpr hup,
        (level_le_iff hS hm hmem i q).mp hlo,?_⟩,he⟩
      intro hd
      exact hi ((congrArg Fin.val he).symm.trans (Nat.mod_eq_zero_of_dvd hd))
  unfold tally
  have hinj : Function.Injective (fun q => point m q i.val) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  rw [hset,card_image_of_injective _ hinj,Nat.card_Ico]

theorem tally_frobenius (hS : IsNumericalSemigroup S) (hm : 0 < m) (hmem : m∈S)
    {K s : ℕ} (hs : s < m) (hs0 : 0 < s) (hc : conductor S=m*K+s+1) :
    tally S hm ⟨s,hs⟩=0 := by
  let i : Fin m := ⟨s,hs⟩
  have hgap := frobenius_gap hS hc
  have h : ¬ level hS hm i ≤ K := fun hk => hgap ((level_le_iff hS hm hmem i K).mp hk)
  rw [tally_at_nonzero hS hm hmem hs hc i (by exact Nat.ne_of_gt hs0)]
  change K+(if s ≤ s then 1 else 0)-level hS hm i=0
  rw [if_pos le_rfl]
  omega

def allowed (m s : ℕ) := (univ : Finset (Fin m)).filter fun i => i.val≠0 ∧ i.val≠s

noncomputable def counts (S : AddSubmonoid ℕ) (hm : 0 < m) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (tally S hm)

theorem counts_apply (hm : 0 < m) (i : Fin m) : counts S hm i=tally S hm i := rfl

theorem counts_mem (hS : IsNumericalSemigroup S) (hm : 0 < m) (hmem : m∈S)
    {K s : ℕ} (hs : s < m) (hs0 : 0 < s) (hc : conductor S=m*K+s+1) :
    counts S hm∈(allowed m s).finsuppAntidiag ((off S m).card) := by
  rw [mem_finsuppAntidiag']
  constructor
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact tally_sum S hm
  · intro i hi
    have hne := Finsupp.mem_support_iff.mp hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun he => hne (tally_zero hm i he),?_⟩
    intro he
    have h : i=⟨s,hs⟩ := Fin.ext he
    exact hne (h ▸ tally_frobenius hS hm hmem hs hs0 hc)

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.tally_at_nonzero
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.counts_mem

end WilfNumericalSemigroupConjecture.SparseDefect
