import Green51SignatureRequests
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Placing the requested signatures into fibres -/

namespace Green51SignaturePacking

open Finset
open scoped Classical

/-- Place one token from its proper pool into each requested slot. Unused tokens
can all go into any one bin when the total signatures agree. -/
theorem fill {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (base : ι) (α : ι → K) (β : κ → K) (slots : Fin 3 → Finset ι)
    (hits : ∀ i, (∑ t, if i ∈ slots t then tag t else 0) = α i)
    (cap : ∀ t, (slots t).card ≤ (univ.filter (fun j => β j = tag t)).card)
    (total : (∑ j, β j) = ∑ i, α i) :
    ∃ dest : κ → ι, ∀ i, (∑ j ∈ univ.filter (fun j => dest j = i), β j) = α i := by
  classical
  let pool (t : Fin 3) := univ.filter (fun j => β j = tag t)
  let pick (t : Fin 3) : ↥(slots t) ↪ ↥(pool t) := Classical.choice <|
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_coe]; exact cap t)
  let Role := Σ t : Fin 3, ↥(slots t)
  let take (r : Role) : κ := (pick r.1 r.2).val
  have colour (r : Role) : β (take r) = tag r.1 := (mem_filter.mp (pick r.1 r.2).property).2
  have inj : Function.Injective take := by
    rintro ⟨t,i⟩ ⟨u,j⟩ heq
    have tags := (colour ⟨t,i⟩).symm.trans ((congrArg β heq).trans (colour ⟨u,j⟩))
    have same : t = u := (show Function.Injective tag by decide) tags
    subst u
    have inside : i = j := (pick t).injective (Subtype.ext heq)
    subst j
    rfl
  let e : Role ↪ κ := ⟨take,inj⟩
  let dest := Function.extend take (fun r : Role => r.2.val) (fun _ => base)
  have atRole (r : Role) : dest (take r) = r.2.val := inj.extend_apply _ _ r
  let mass (i : ι) := ∑ j ∈ univ.filter (fun j => dest j = i), β j
  have away (i : ι) (diff : i ≠ base) : mass i = α i := by
    have fibre : univ.filter (fun j => dest j = i) =
        (univ.filter (fun r : Role => r.2.val = i)).map e := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_map]
      constructor
      · intro hj
        by_cases found : ∃ r : Role, take r = j
        · obtain ⟨r,rfl⟩ := found
          exact ⟨r, (atRole r).symm.trans hj,rfl⟩
        · have same : dest j = base := Function.extend_apply' _ _ _ found
          exact (diff (hj.symm.trans same)).elim
      · rintro ⟨r,hr,rfl⟩
        exact (atRole r).trans hr
    change (∑ j ∈ univ.filter (fun j => dest j = i), β j) = _
    rw [fibre, sum_map, sum_filter]
    change (∑ r : Role, if r.2.val = i then β (take r) else 0) = _
    simp_rw [colour]
    rw [Fintype.sum_sigma]
    convert hits i using 1
    apply sum_congr rfl
    intro t _
    change (∑ y : ↥(slots t), if (y:ι) = i then tag t else 0) = _
    rw [Finset.sum_coe_sort (f := fun y : ι => if y = i then tag t else 0)]
    simp
  refine ⟨dest, fun i => ?_⟩
  by_cases hi : i = base
  · subst i
    have all : (∑ i, mass i) = ∑ i, α i := by
      simpa [mass, Finset.sum_fiberwise_of_maps_to (fun j (_:j∈(univ : Finset κ)) => mem_univ (dest j))] using total
    have rest : (∑ i ∈ univ.erase base, mass i) = ∑ i ∈ univ.erase base, α i :=
      sum_congr rfl (fun i hi => away i (mem_erase.mp hi).1)
    rw [←add_sum_erase univ mass (mem_univ base),←add_sum_erase univ α (mem_univ base),rest] at all
    exact add_right_cancel all
  · exact away i hi

end Green51SignaturePacking

#print axioms Green51SignaturePacking.fill
