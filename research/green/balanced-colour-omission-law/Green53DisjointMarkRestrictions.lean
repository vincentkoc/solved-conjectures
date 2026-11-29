import Green51IndependentOmissionMarks

/-! # Bernoulli probabilities on disjoint finite sets of directions -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51BalancedOmissions

noncomputable def mark_probability {ι : Type*} (U : Finset ι) (p : ℝ) (P : Finset ι → Prop) : ℝ :=
  ∑ S∈U.powerset.filter P, mark_mass U.card S.card p

theorem mark_probability_congr {ι : Type*} (U : Finset ι) (p : ℝ) {P Q : Finset ι → Prop}
    (h : ∀ S⊆U,P S ↔ Q S) : mark_probability U p P=mark_probability U p Q := by
  classical
  unfold mark_probability
  congr 1
  exact filter_congr fun S hs => h _ (mem_powerset.mp hs)

theorem mark_probability_eq {ι : Type*} (U : Finset ι) (p : ℝ) (P : Finset ι → Prop)
    (E : Finset (Finset ι)) (h : ∀ S,S∈E ↔ S⊆U ∧ P S) :
    mark_probability U p P=∑ S∈E,mark_mass U.card S.card p := by
  classical
  apply sum_congr _ (fun _ _ => rfl)
  ext S;rw [h];simp

theorem mark_probability_size {ι : Type*} (U : Finset ι) (p : ℝ) (b : ℕ) :
    mark_probability U p (fun S => S.card=b)=(U.card.choose b:ℝ)*mark_mass U.card b p := by
  classical
  rw [mark_probability_eq _ _ _ (U.powersetCard b) (fun _ => mem_powersetCard)]
  calc _ = ∑ _S∈U.powersetCard b,mark_mass U.card b p :=
          sum_congr rfl fun _ hs => by rw [(mem_powersetCard.mp hs).2]
       _ = _ := by simp

theorem split_mark_probability {ι : Type*} [DecidableEq ι] (U V : Finset ι) (dis : Disjoint U V)
    (p : ℝ) (P Q : Finset ι → Prop) :
    mark_probability (U∪V) p (fun S => P (S∩U) ∧ Q (S∩V))=
      mark_probability U p P * mark_probability V p Q := by
  classical
  let X := U.powerset.filter P
  let Y := V.powerset.filter Q
  let Z := (U∪V).powerset.filter fun S => P (S∩U) ∧ Q (S∩V)
  have sep (a b : Finset ι) (ha : a⊆U) (hb : b⊆V) :
      (a∪b)∩U=a ∧ (a∪b)∩V=b := by
    have bu : Disjoint b U := dis.symm.mono_left hb
    have av : Disjoint a V := dis.mono_left ha
    simp [union_inter_distrib_right,inter_eq_left.mpr ha,inter_eq_left.mpr hb,
      disjoint_iff_inter_eq_empty.mp bu,disjoint_iff_inter_eq_empty.mp av]
  have join (s : Finset ι) (hs : s⊆U∪V) : s∩U∪s∩V=s := by
    rw [←inter_union_distrib_left,inter_eq_left.mpr hs]
  rw [mark_probability_eq _ _ _ Z (fun _ => by simp only [Z,mem_filter,mem_powerset]),
    mark_probability_eq _ _ _ X (fun _ => by simp [X]),mark_probability_eq _ _ _ Y (fun _ => by simp [Y]),sum_mul_sum]
  rw [←sum_product']
  apply sum_bij' (fun s _ => (s∩U,s∩V)) (fun ab _ => ab.1∪ab.2)
  · intro s hs
    have hz := (mem_filter.mp hs).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hz.1⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hz.2⟩⟩
  · rintro ⟨a,b⟩ hab
    obtain ⟨ah,bh⟩ := mem_product.mp hab
    obtain ⟨au,ap⟩ := mem_filter.mp ah
    obtain ⟨bv,bp⟩ := mem_filter.mp bh
    obtain ⟨l,r⟩ := sep a b (mem_powerset.mp au) (mem_powerset.mp bv)
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union (mem_powerset.mp au) (mem_powerset.mp bv)),
      by simpa only [Prod.fst,Prod.snd,l] using ap,by simpa only [Prod.fst,Prod.snd,r] using bp⟩
  · intro s hs
    exact join s (mem_powerset.mp (mem_filter.mp hs).1)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ah,bh⟩ := mem_product.mp hab
    obtain ⟨l,r⟩ := sep a b (mem_powerset.mp (mem_filter.mp ah).1) (mem_powerset.mp (mem_filter.mp bh).1)
    exact Prod.ext l r
  · intro s hs
    have hj := join s (mem_powerset.mp (mem_filter.mp hs).1)
    have d : Disjoint (s∩U) (s∩V) := dis.mono inter_subset_right inter_subset_right
    have c := congrArg Finset.card hj
    rw [card_union_of_disjoint d] at c
    have hu := card_le_card (show s∩U⊆U from inter_subset_right)
    have hv := card_le_card (show s∩V⊆V from inter_subset_right)
    dsimp only
    unfold mark_mass
    rw [card_union_of_disjoint dis,←c,show U.card+V.card-((s∩U).card+(s∩V).card)=
      (U.card-(s∩U).card)+(V.card-(s∩V).card) by omega,pow_add,pow_add]
    ring

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.mark_probability
#print axioms Green51BalancedOmissions.mark_probability_congr
#print axioms Green51BalancedOmissions.mark_probability_size
#print axioms Green51BalancedOmissions.split_mark_probability
#print axioms Green51BalancedOmissions.mark_probability_eq
