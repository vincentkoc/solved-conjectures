import Erdos722RegularPairTargets

/-! Only pairs touching the support of the local relabelling can alter the marked winner count. -/
namespace Erdos722.OddRegularPoisson
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

private theorem fixed_pair_away {U : Finset X} {u : Perm X}
    (fix : ∀ x∉U,u x=x) (s : Finset X × Finset X) (far : Disjoint (pairPoints s) U) :
    pairRelabel u s=s := by
  have fixed (A : Finset X) (sub : A⊆pairPoints s) : A.map u.toEmbedding=A := by
    apply eq_of_subset_of_card_le _ (by simp)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    simpa only [Equiv.toEmbedding_apply,fix x (disjoint_left.mp far (sub hx))] using hx
  exact Prod.ext (fixed s.1 subset_union_left) (fixed s.2 subset_union_right)

omit [DecidableEq X] in
theorem pair_relabel_mul (u g : Perm X) (s : Finset X × Finset X) :
    pairRelabel (u*g) s=pairRelabel u (pairRelabel g s) := by
  change ((s.1.map _,s.2.map _) : Finset X × Finset X)=((s.1.map _).map _,(s.2.map _).map _)
  rw [map_map,map_map]
  rfl

private theorem far_pair_iff (g u : Perm X) (U : Finset X) (fix : ∀ x∉U,u x=x)
    (z : Finset X × Finset X) :
    Disjoint (pairPoints (pairRelabel g z)) U ↔ Disjoint (pairPoints (pairRelabel (u*g) z)) U := by
  constructor
  · intro far
    rwa [pair_relabel_mul,fixed_pair_away fix _ far]
  · intro far
    have inv : ∀ x∉U,u⁻¹ x=x := by
      intro x hx
      apply u.injective
      exact (u.apply_symm_apply x).trans (fix x hx).symm
    have back := fixed_pair_away inv _ far
    rw [←pair_relabel_mul,inv_mul_cancel_left] at back
    rwa [back]

theorem marked_exposure_error (P T : Finset (Finset X × Finset X)) {s t : Finset X × Finset X}
    (src : s∈P) (dst : t∈T)
    (shape : s.1.card=t.1.card ∧ s.2.card=t.2.card ∧ (s.2∩s.1).card=(t.2∩t.1).card)
    (nz : (pairPoints t).Nonempty) (g : Perm X) :
    let h := forceMarked s.1 s.2 t.1 t.2 g
    let U := pairPoints (pairRelabel g s)∪pairPoints t
    let near (w : Perm X) := markedContacts (markedWinners P T w) (fun z => pairPoints (pairRelabel w z)) U
    |((markedWinners P T g).card:ℝ)+1-(markedWinners P T h).card|≤(near g).card+(((near h).erase s).card:ℝ) := by
  classical
  let h := forceMarked s.1 s.2 t.1 t.2 g
  let u := markedMover (s.1.map g.toEmbedding) (s.2.map g.toEmbedding) t.1 t.2
  let U := pairPoints (pairRelabel g s)∪pairPoints t
  let W := markedWinners P T
  let far (w : Perm X) (z : Finset X × Finset X) := Disjoint (pairPoints (pairRelabel w z)) U
  let N (w : Perm X) := markedContacts (W w) (fun z => pairPoints (pairRelabel w z)) U
  have sh : (s.1.map g.toEmbedding).card=t.1.card ∧ (s.2.map g.toEmbedding).card=t.2.card ∧
      ((s.2.map g.toEmbedding)∩(s.1.map g.toEmbedding)).card=(t.2∩t.1).card := by
    simpa only [card_map,←map_inter] using shape
  have fix : ∀ x∉U,u x=x := (markedMover_spec sh).1
  have unchanged : (W g).filter (far g)=(W h).filter (far h) := by
    ext z
    have iff_far : far g z ↔ far h z := far_pair_iff g u U fix z
    by_cases old : far g z
    · have eq : pairRelabel h z=pairRelabel g z := (pair_relabel_mul u g z).trans (fixed_pair_away fix _ old)
      change z∈(markedWinners P T g).filter (far g) ↔ z∈(markedWinners P T h).filter (far h)
      simp only [markedWinners,mem_filter,old,iff_far.mp old,and_true]
      exact and_congr_right fun _ => congrArg (fun p => p∈T) eq.symm |> Iff.of_eq
    · simp only [mem_filter,old,mt iff_far.mpr old,and_false]
  have img : pairRelabel h s=t := Prod.ext (force_marked_images shape g).1 (force_marked_images shape g).2
  have member : s∈N h := by
    obtain ⟨x,hx⟩ := nz
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨src,show pairRelabel h s∈T by rwa [img]⟩,?_⟩
    change ¬Disjoint (pairPoints (pairRelabel h s)) U
    rw [img]
    exact fun d => disjoint_left.mp d hx (mem_union_right _ hx)
  have parts (w : Perm X) : ((W w).filter (far w)).card+(N w).card=(W w).card :=
    card_filter_add_card_filter_not ..
  have eqn : ((W g).card:ℝ)+1-(W h).card=(N g).card-(((N h).erase s).card:ℝ) := by
    have o := parts g
    have n := parts h
    rw [unchanged] at o
    have m := card_erase_add_one member
    exact_mod_cast (show ((W g).card:ℤ)+1-(W h).card=(N g).card-(((N h).erase s).card:ℤ) by omega)
  change |((W g).card:ℝ)+1-(W h).card|≤(N g).card+(((N h).erase s).card:ℝ)
  rw [eqn]
  have old : (0:ℝ)≤(N g).card := Nat.cast_nonneg _
  have new : (0:ℝ)≤((N h).erase s).card := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith only [old],by linarith only [new]⟩

#print axioms pair_relabel_mul
#print axioms marked_exposure_error
end
end Erdos722.OddRegularPoisson
