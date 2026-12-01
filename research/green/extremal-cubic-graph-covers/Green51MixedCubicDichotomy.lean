import Green51CubicCoverRanks

/-! # Exclusion of two lower-degree sheets by additivity in the inverse direction -/

open scoped Pointwise

open Finset Green51FibreGraphs Green51CubicOmissions
open scoped Classical

namespace Green51CubicRigidity

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {I : Type*} [Fintype I]

theorem active_everywhere (L : K×K →ₗ[F] (I → F)) (onto : Function.Surjective (vertical L))
    (s : K) : ∃ t : K,L (s,t)=0 := by
  obtain ⟨t,hit⟩ := onto (-(L (s,0)))
  refine ⟨t,?_⟩
  calc L (s,t)=L ((s,0)+(0,t)) := by simp
       _ = L (s,0) + vertical L t := map_add _ _ _
       _ = 0 := by rw [hit,add_neg_cancel]

private theorem nonconstant (B A c : K) (large : 3 ≤ Fintype.card K) (nc : c≠0)
    (eq : ∀ s : K,s≠0 → B*s+A*s^2=c) : False := by
  classical
  obtain ⟨t,ht⟩ := exists_mem_notMem_of_card_lt_card (s := ({0,1} : Finset K)) (t := univ) (by
    have bd := card_insert_le 0 ({1} : Finset K);simp only [card_singleton,card_univ] at bd ⊢;omega)
  have nt : t≠0 := fun h => ht.2 (by simp [h])
  have n1 : t≠1 := fun h => ht.2 (by simp [h])
  have sum : 1+t≠0 := fun h => n1 (add_left_cancel (h.trans (CharTwo.add_self_eq_zero 1).symm))
  have law : B*(1+t)+A*(1+t)^2 = (B*1+A*1^2)+(B*t+A*t^2) := by ring_nf <;> reduce_mod_char!
  rw [eq _ sum,eq 1 one_ne_zero,eq t nt,CharTwo.add_self_eq_zero] at law
  exact nc law

theorem exclude_two (u b a z : I → K) (d e : Fin 2 → K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) (large : 3 ≤ Fintype.card K)
    (onto : Function.Surjective (vertical (phases u b a))) (c : K) (nc : c≠0)
    (silent : vertical (phases u b a) c=0) : ¬mixed_cover u b a z d e := by
  intro cover
  apply nonconstant (d 0+d 1) (e 0+e 1) c large nc
  intro s ns
  obtain ⟨t,ht⟩ := active_everywhere (phases u b a) onto s
  have shift := (shift_zero _ _ _ ht c).trans silent
  obtain ⟨i,hi⟩ := companion_phase u b a z d e non odd cover s t ns ht
  obtain ⟨j,hj⟩ := companion_phase u b a z d e non odd cover s (t+c) ns shift
  have diff : i≠j := by
    rintro rfl
    have close : t+c=t+0 := hj.trans (hi.symm.trans (add_zero t).symm)
    exact nc (add_left_cancel close)
  have both : d i*s+e i*s^2+(d j*s+e j*s^2)=c := by
    rw [←hi,←hj,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have cases : ∀ i : Fin 2,i=0 ∨ i=1 := by decide
  rcases cases i with rfl|rfl <;> rcases cases j with rfl|rfl <;> first | exact (diff rfl).elim | (convert both using 1 <;> ring)

end Green51CubicRigidity

#print axioms Green51CubicRigidity.active_everywhere
#print axioms Green51CubicRigidity.exclude_two
