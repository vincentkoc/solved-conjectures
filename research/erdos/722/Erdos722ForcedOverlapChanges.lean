import Erdos722CommonBlockSizeBias

/-! Only common blocks touching the two exposed images can change in the size-biased coupling. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section
variable {X : Type*} [DecidableEq X]

def winners (D T : Finset (Finset X)) (g : Perm X) := D.image (map g.toEmbedding) ∩ T

def touching (S : Finset X) (E : Finset (Finset X)) := E.filter fun H => ¬Disjoint H S

omit [DecidableEq X] in
private theorem fixed_disjoint {H S : Finset X} {u : Perm X} (away : Disjoint H S)
    (fix : ∀ x∉S,u x=x) : H.map u.toEmbedding = H := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
  simpa only [Equiv.toEmbedding_apply,fix y (disjoint_left.mp away hy)] using hy

theorem untouched_winners (D T : Finset (Finset X)) (A B : Finset X) (g : Perm X)
    (same : A.card=B.card) :
    let S := (A.map g.toEmbedding)∪B
    ((winners D T g).filter (Disjoint · S)) = ((winners D T (forceBlock A B g)).filter (Disjoint · S)) := by
  let C := A.map g.toEmbedding
  let u := mover C B
  let S := C∪B
  have prop := mover_spec (show C.card=B.card by simpa [C] using same)
  change ((winners D T g).filter (Disjoint · S))=((winners D T (forceBlock A B g)).filter (Disjoint · S))
  ext H
  by_cases far : Disjoint H S
  · have fixed : H.map u.toEmbedding=H := fixed_disjoint far prop.1
    simp only [winners,mem_filter,mem_inter,far,and_true]
    apply and_congr_left'
    constructor
    · rintro h
      obtain ⟨P,hP,im⟩ := mem_image.mp h
      refine mem_image.mpr ⟨P,hP,?_⟩
      change P.map (u*g).toEmbedding=H
      rw [show P.map (u*g).toEmbedding=(P.map g.toEmbedding).map u.toEmbedding by rw [map_map];rfl,im,fixed]
    · rintro h
      obtain ⟨P,hP,im⟩ := mem_image.mp h
      refine mem_image.mpr ⟨P,hP,map_injective u.toEmbedding ?_⟩
      rw [fixed,map_map]
      exact im
  · simp only [mem_filter,far,and_false]

theorem exposed_error (D T : Finset (Finset X)) {A B : Finset X} (a : A∈D) (b : B∈T)
    (same : A.card=B.card) (nz : B.Nonempty) (g : Perm X) :
    let S := A.map g.toEmbedding∪B
    |(common D T g:ℝ)+1-common D T (forceBlock A B g)| ≤
      ((touching S (winners D T g)).card:ℝ)+((touching S (winners D T (forceBlock A B g))).erase B).card := by
  let S := A.map g.toEmbedding∪B
  let E := winners D T g
  let F := winners D T (forceBlock A B g)
  have shared : (E.filter (Disjoint · S)).card=(F.filter (Disjoint · S)).card :=
    congrArg card (untouched_winners D T A B g same)
  have hit : B∈touching S F := by
    apply mem_filter.mpr
    refine ⟨mem_inter.mpr ⟨mem_image.mpr ⟨A,a,force_image same g⟩,b⟩,?_⟩
    obtain ⟨x,hx⟩ := nz
    exact fun h => disjoint_left.mp h hx (mem_union_right _ hx)
  have partsE := card_filter_add_card_filter_not (s:=E) (p:=fun H => Disjoint H S)
  have partsF := card_filter_add_card_filter_not (s:=F) (p:=fun H => Disjoint H S)
  change (E.filter (Disjoint · S)).card+(touching S E).card=E.card at partsE
  change (F.filter (Disjoint · S)).card+(touching S F).card=F.card at partsF
  have del := card_erase_add_one hit
  change |(E.card:ℝ)+1-F.card|≤((touching S E).card:ℝ)+((touching S F).erase B).card
  have eq : (E.card:ℝ)+1-F.card=(touching S E).card-(((touching S F).erase B).card:ℝ) := by
    exact_mod_cast (show (E.card:ℤ)+1-F.card=(touching S E).card-(((touching S F).erase B).card:ℤ) by omega)
  rw [eq]
  have hE : (0:ℝ) ≤ (touching S E).card := Nat.cast_nonneg _
  have hF : (0:ℝ) ≤ ((touching S F).erase B).card := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith only [hE],by linarith only [hF]⟩

#print axioms winners
#print axioms touching
#print axioms untouched_winners
#print axioms exposed_error
end
end Erdos722.PoissonOverlap
