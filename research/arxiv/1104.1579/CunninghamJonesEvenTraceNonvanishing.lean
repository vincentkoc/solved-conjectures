import CunninghamJonesEvenTraceResolvent

/-! Nonvanishing of the partial-trace obstruction under the full permutation group. -/
namespace CunninghamChain.JonesEvenTrace
open Finset Polynomial
open scoped Classical
noncomputable section
variable {I L : Type*} [Fintype I] [Field L] [CharZero L]

theorem distinct_images (A : ℤ[X]) (r : I ↪ L) (pos : 0<A.natDegree)
    (small : A.natDegree<Fintype.card I) : ∃ i j, atValue A (r i)≠atValue A (r j) := by
  by_contra! constant
  have nonempty : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i⟩:=nonempty
  let p:=A.map (Int.castRingHom L)
  have inj : Function.Injective (Int.castRingHom L) := Int.cast_injective
  have dp : p.natDegree=A.natDegree := natDegree_map_eq_of_injective inj A
  let c:=atValue A (r i)
  have zero : p-C c=0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ r.injective
    · intro j
      rw [eval_sub,eval_C,sub_eq_zero]
      exact (eval_map _ _).trans (constant j i)
    · rw [natDegree_sub_C,dp];exact small
  have eq:=sub_eq_zero.mp zero
  have dp0 : p.natDegree=0 := by rw [eq,natDegree_C]
  omega

theorem nonzero_at_symmetric_roots (A : ℤ[X]) (r : I ↪ L) (pos : 0<A.natDegree)
    (small : A.natDegree<Fintype.card I)
    (transports : ∀ π : Equiv.Perm I, ∃ g : L ≃+* L, ∀ i, g (r i)=r (π i))
    {s : Finset I} (nonempty : s.Nonempty) (proper : ∃ b, b∉s) :
    obstruction A s (rootPolynomial (r : I → L))≠0 := by
  classical
  have permute (π : Equiv.Perm I) : ∃ g : L ≃+* L, ∀ i,
      g (atValue A (r i))=atValue A (r (π i)) := by
    obtain ⟨g,h⟩:=transports π
    exact ⟨g, fun i => (map_atValue g.toRingHom A (r i)).trans (congrArg (atValue A) (h i))⟩
  rw [obstruction_roots]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  have count : t.card=s.card := (mem_powersetCard.mp ht).2
  have ne : t.Nonempty := card_pos.mp (count.symm ▸ nonempty.card_pos)
  have out : ∃ b,b∉t := by
    by_contra! h
    have eq:=eq_univ_iff_forall.mpr h
    have full : s=univ := eq_univ_of_card _ (by rw [←count,eq,card_univ])
    obtain ⟨b,hb⟩:=proper
    exact hb (full ▸ mem_univ b)
  exact proper_sum_ne_zero ne out (distinct_images A r pos small) permute

#print axioms nonzero_at_symmetric_roots
end
end CunninghamChain.JonesEvenTrace
