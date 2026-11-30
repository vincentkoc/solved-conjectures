import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Tactic

/-! # The inclusive abelian corner count from triangle removal

The triangle graph uses the sum-coordinate proof of the abelian corners
theorem, as in Mathlib's `Corner.Roth`. See also Solymosi, Theorem 2.1,
and the formal BMZ counting argument in Open Math Agents PR 986. -/

namespace Green18AbelianCornerWeights

open Finset Fintype SimpleGraph TripartiteFromTriangles

variable {D : Type*} [AddCommGroup D] [Fintype D] [DecidableEq D]

def triples (B : Finset (D × D)) : Finset (D × D × D) :=
  univ.filter fun t => (t.1,t.2.1) ∈ B ∧ (t.1+t.2.2,t.2.1) ∈ B ∧ (t.1,t.2.1+t.2.2) ∈ B

def labels (B : Finset (D × D)) : Finset (D × D × D) :=
  B.map ⟨fun p => (p.1,p.2,p.1+p.2),fun ⟨_,_⟩ ⟨_,_⟩ h => congrArg (fun t : D × D × D => (t.1,t.2.1)) h⟩

omit [Fintype D] [DecidableEq D] in
theorem mem_labels {B : Finset (D × D)} {a b s : D} :
    (a,b,s) ∈ labels B ↔ (a,b) ∈ B ∧ s=a+b := by
  constructor
  · rintro h
    obtain ⟨⟨u,v⟩,hu,he⟩ := mem_map.mp h
    have ha : u=a := congrArg Prod.fst he
    have hb : v=b := congrArg (fun t => t.2.1) he
    have hs : u+v=s := congrArg (fun t => t.2.2) he
    exact ⟨ha ▸ hb ▸ hu,by rw [←ha,←hb,hs]⟩
  · rintro ⟨h,rfl⟩
    exact mem_map.mpr ⟨(a,b),h,rfl⟩

instance labelsDisjoint (B : Finset (D × D)) : ExplicitDisjoint (labels B) where
  inj₀ := by simp +contextual [mem_labels]
  inj₁ := by simp +contextual [mem_labels]
  inj₂ := by simp +contextual [mem_labels]

def triangle (t : D × D × D) : Finset (D ⊕ D ⊕ D) :=
  toTriangle (t.1,t.2.1,t.1+t.2.1+t.2.2)

theorem all_cliques (B : Finset (D × D)) :
    (graph (labels B)).cliqueFinset 3 ⊆ (triples B).image triangle := by
  intro s hs
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
  obtain ⟨a,b,c,eq,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
  obtain ⟨s,hs⟩ := Graph.in₀₁_iff.mp hab
  obtain ⟨b',hb⟩ := Graph.in₀₂_iff.mp hac
  obtain ⟨a',ha⟩ := Graph.in₁₂_iff.mp hbc
  have hab' := (mem_labels.mp hs).1
  obtain ⟨h₂,e₂⟩ := mem_labels.mp hb
  obtain ⟨h₁,e₁⟩ := mem_labels.mp ha
  refine mem_image.mpr ⟨(a,b,c-a-b),mem_filter.mpr ⟨mem_univ _,hab',?_,?_⟩,?_⟩
  · have h : a+(c-a-b)=a' := by rw [e₁]; abel
    simpa only [h] using h₁
  · have h : b+(c-a-b)=b' := by rw [e₂]; abel
    simpa only [h] using h₂
  · simpa [triangle,show a+b+(c-a-b)=c by abel, toTriangle_apply] using eq

theorem lower {η : ℝ} (B : Finset (D × D)) (hh : η*(card D:ℝ)^2 ≤ B.card) :
    27 * triangleRemovalBound (η/9) * (card D:ℝ)^3 ≤ (triples B).card := by
  have hf : (graph (labels B)).FarFromTriangleFree (η/9) := by
    apply farFromTriangleFree
    simp only [labels,Finset.card_map,Nat.cast_add,Nat.cast_pow]
    nlinarith
  have h := hf.le_card_cliqueFinset
  have u := (card_le_card (all_cliques B)).trans card_image_le
  calc
    _ = triangleRemovalBound (η/9) * (card (D ⊕ D ⊕ D):ℝ)^3 := by simp [card_sum]; ring
    _ ≤ _ := h.trans (Nat.cast_le.mpr u)

end Green18AbelianCornerWeights

#print axioms Green18AbelianCornerWeights.lower
