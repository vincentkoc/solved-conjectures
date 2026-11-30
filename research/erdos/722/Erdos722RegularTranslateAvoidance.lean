import Erdos722RegularLabellingRates

/-! An unoriented pair test and a coset test avoid all regular translation matches. -/
namespace Erdos722.RegularPacking
open Finset Equiv CyclicPacking BlockRefinements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
private theorem reverse_regular_match (g : G) (e : Perm G) {A B : Finset G}
    (hit : translateMatch A B (Equiv.mulRight g) e) : translateMatch B A (Equiv.mulRight g⁻¹) e := by
  change (A.map e.toEmbedding).map (Equiv.mulRight g).toEmbedding=B.map e.toEmbedding at hit
  change (B.map e.toEmbedding).map (Equiv.mulRight g⁻¹).toEmbedding=A.map e.toEmbedding
  have eq : (Equiv.mulRight g).toEmbedding.trans (Equiv.mulRight g⁻¹).toEmbedding=Function.Embedding.refl G := by
    ext x
    change x*g*g⁻¹=x
    simp
  rw [←hit,map_map,eq,map_refl]

private theorem ordered_pairs_by {X Y : Type*} [LinearOrder Y] (f : X ↪ Y) (S : Finset X) :
    ((S ×ˢ S).filter fun ab => f ab.1 < f ab.2).card = S.card.choose 2 := by
  let : LinearOrder X := LinearOrder.lift' f f.injective
  exact card_product_filter_lt (s:=S)

theorem avoid_regular_matches (D : Finset (Finset G)) {k : ℕ}
    (uniform : ∀ A∈D,A.card=k) (meet : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card≤1)
    (room : 2*k≤Fintype.card G) (R : ℝ)
    (self : ∀ g:G,g≠1 → ((fixedBlocks g k).card:ℝ)/((Fintype.card G).choose k:ℝ)≤R)
    (budget : ((Fintype.card G-1:ℕ):ℝ)*
      ((D.card.choose 2:ℝ)*(1/((Fintype.card G-k).choose k:ℝ)) + D.card*R)<1) :
    ∃ e : Perm G,∀ g:G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) e := by
  classical
  let rank := Fintype.equivFin (Finset G)
  let P := (D ×ˢ D).filter fun AB => rank AB.1<rank AB.2
  let M := (univ : Finset G).erase 1
  let off (g : G) := P.biUnion fun AB => labelHits AB.1 AB.2 (Equiv.mulRight g)
  let diag (g : G) := D.biUnion fun A => blockHit (fixedBlocks g k) A
  let bad := M.biUnion fun g => off g ∪ diag g
  let n := Fintype.card G
  let c : ℝ := 1/((n-k).choose k:ℝ)
  have pc : P.card=D.card.choose 2 := ordered_pairs_by rank.toEmbedding D
  have mc : M.card=n-1 := by simp [M,n]
  have om (g : G) (mg : g∈M) : ((off g).card:ℝ)≤P.card*(c*n.factorial) := by
    apply real_biUnion_card
    intro AB h
    obtain ⟨inside,lt⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp inside
    exact distinct_label_rate (mem_erase.mp mg).1 (uniform _ ha) (uniform _ hb)
      (meet _ ha _ hb (fun eq => (ne_of_lt lt) (congrArg rank eq))) room
  have dm (g : G) (mg : g∈M) : ((diag g).card:ℝ)≤D.card*(R*n.factorial) := by
    apply real_biUnion_card
    intro A ha
    rw [self_label_rate g (uniform A ha)]
    exact mul_le_mul_of_nonneg_right (self g (mem_erase.mp mg).1) (by positivity)
  have bound : (bad.card:ℝ) ≤ M.card*((P.card*c+D.card*R)*n.factorial) := by
    apply real_biUnion_card
    intro g mg
    calc
      _ ≤ ((off g).card:ℝ)+(diag g).card := by exact_mod_cast card_union_le (off g) (diag g)
      _ ≤ _ := (add_le_add (om g mg) (dm g mg)).trans_eq (by ring)
  rw [mc,pc] at bound
  have lim : (bad.card:ℝ) < n.factorial := by
    refine bound.trans_lt ?_
    rw [←mul_assoc]
    simpa only [one_mul] using mul_lt_mul_of_pos_right budget (by positivity : 0<(n.factorial:ℝ))
  have small : bad.card<(univ : Finset (Perm G)).card := by
    rw [card_univ,Fintype.card_perm]
    exact_mod_cast lim
  obtain ⟨e,_,clear⟩ := exists_mem_notMem_of_card_lt_card small
  have diff {g : G} (ng : g≠1) {A B : Finset G} (a : A∈D) (b : B∈D) (lt : rank A<rank B)
      (h : translateMatch A B (Equiv.mulRight g) e) : False := by
    apply clear
    apply mem_biUnion.mpr
    refine ⟨g,mem_erase.mpr ⟨ng,mem_univ _⟩,mem_union_left _ ?_⟩
    exact mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,lt⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine ⟨e,?_⟩
  intro g ng A a B b h
  rcases lt_trichotomy (rank A) (rank B) with lt|eq|gt
  · exact diff ng a b lt h
  · have same := rank.injective eq
    subst B
    apply clear
    refine mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨ng,mem_univ _⟩,mem_union_right _ ?_⟩
    refine mem_biUnion.mpr ⟨A,a,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨?_,h⟩⟩⟩
    exact mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (uniform A a)⟩
  · exact diff (inv_ne_one.mpr ng) b a gt (reverse_regular_match g e h)

#print axioms avoid_regular_matches
end
end Erdos722.RegularPacking
