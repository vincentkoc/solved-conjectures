import Green51QuotientMapRankLayers

/-! # Intersections of two graphs of binary linear maps -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Green53BasisHoles
open scoped Classical

noncomputable def graph {n r : ℕ} (f : Hom n r) : Finset (Cube n × Cube r) :=
  univ.image (fun x => (x,f x))

theorem graph_nodes {n r : ℕ} (f : Hom n r) (x : Cube n × Cube r) :
    x∈graph f ↔ x.2=f x.1 := by
  rcases x with ⟨u,v⟩
  simp [graph,eq_comm]

theorem graph_size {n r : ℕ} (f : Hom n r) : (graph f).card=2^n := by
  rw [graph,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_univ]
  simp [Cube,Fintype.card_fun,ZMod.card]

theorem graph_common_size {n r : ℕ} (f g : Hom n r) :
    (graph f∩graph g).card=2^(n-finrank (ZMod 2) (f-g).range) := by
  let e : (graph f∩graph g : Finset _) ≃ (f-g).ker := {
    toFun := fun p => ⟨p.val.1,by
      have h := mem_inter.mp p.property
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((graph_nodes f _).mp h.1 |>.symm.trans ((graph_nodes g _).mp h.2)))⟩
    invFun := fun u => ⟨(u.val,f u.val),mem_inter.mpr ⟨(graph_nodes f _).mpr rfl,
      (graph_nodes g _).mpr (sub_eq_zero.mp (LinearMap.mem_ker.mp u.property))⟩⟩
    left_inv := fun p => Subtype.ext (Prod.ext rfl (((graph_nodes f _).mp (mem_inter.mp p.property).1).symm))
    right_inv := fun u => Subtype.ext rfl }
  rw [←kernel_count (f-g),←Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]

theorem pair_allowed {n r : ℕ} (f g : Hom n r) :
    (((graph f∪graph g)ᶜ.card:ℕ):ℝ)=(2:ℝ)^(n+r)-2*(2:ℝ)^n+(2:ℝ)^(n-finrank (ZMod 2) (f-g).range) := by
  have pop : Fintype.card (Cube n × Cube r)=2^(n+r) := by simp [Cube,Fintype.card_fun,ZMod.card,pow_add]
  have both := card_union_add_card_inter (graph f) (graph g)
  have comp := card_add_card_compl (graph f∪graph g)
  rw [graph_size,graph_size,graph_common_size] at both
  rw [pop] at comp
  have a := congrArg (Nat.cast : ℕ → ℝ) both
  have b := congrArg (Nat.cast : ℕ → ℝ) comp
  push_cast at a b
  linarith

theorem nodes_allowed {n r : ℕ} (f : Hom n r) :
    (((graph f)ᶜ.card:ℕ):ℝ)=(2:ℝ)^(n+r)-(2:ℝ)^n := by
  have pop : Fintype.card (Cube n × Cube r)=2^(n+r) := by simp [Cube,Fintype.card_fun,ZMod.card,pow_add]
  have h := card_add_card_compl (graph f)
  rw [graph_size,pop] at h
  have eq := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at eq
  linarith

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.graph_nodes
#print axioms Green51FixedCodimensionFlats.graph_size
#print axioms Green51FixedCodimensionFlats.graph_common_size
#print axioms Green51FixedCodimensionFlats.pair_allowed
#print axioms Green51FixedCodimensionFlats.nodes_allowed
