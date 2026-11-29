import Green51SubdivisionSpan

/-! # Odd girth and rank in the subdivided Fano family -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51RetractionBoundary Green51GirthFrame
open scoped Classical
abbrev J := ↥seven
abbrev G (s:ℕ) := Group V J (2*s)
noncomputable def edge (s:ℕ) : Slot J (2*s) ↪ G s :=
  ⟨direction (fun j:J => (j:V)) (2*s),direction_injective _ Subtype.val_injective (fun j => (mem_erase.mp j.property).1) _⟩
noncomputable def D (s:ℕ) : Finset (G s) := univ.map (edge s)
def triangle : Finset J := univ.filter (fun j => (j:V)∈three)
noncomputable def C (s:ℕ) : Finset (G s) := (triangle ×ˢ univ).map (edge s)

theorem triangle_image : triangle.map (Function.Embedding.subtype _) = three := by
  ext x
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hj).2
  · intro h
    exact mem_map.mpr ⟨⟨x,fano_circuit.1 h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem metrics (s:ℕ) :
    (D s).card=7*(2*s+1) ∧ (C s).card=3*(2*s+1) ∧
      Module.finrank F (Submodule.span F (D s:Set (G s))) = 14*s+3 := by
  have jc : Fintype.card J=7 := (Fintype.card_coe _).trans fano_counts.1
  have tc : triangle.card=3 := (card_map (Function.Embedding.subtype _) |>.symm).trans
    (congrArg Finset.card triangle_image |>.trans fano_counts.2.1)
  have top : Submodule.span F (D s:Set (G s))=⊤ := by
    have e : (D s:Set (G s))=Set.range (edge s) := by ext x; simp [D]
    rw [e]
    apply spans
    intro x
    by_cases h:x=0
    · exact Or.inl h
    · exact Or.inr ⟨⟨x,mem_erase.mpr ⟨h,mem_univ _⟩⟩,rfl⟩
  constructor
  · simp [D,Slot,Fintype.card_prod,Fintype.card_option,jc]
  constructor
  · simp [C,card_product,tc,Fintype.card_option]
  · rw [top,finrank_top]
    simp [G,Group,V,Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_self,jc,fano_counts.1]
    omega

theorem shortest (s:ℕ) : ShortestOddCircuit (D s) (C s) := by
  have sub : C s ⊆ D s := map_subset_map.mpr (subset_univ _)
  have sumC : (∑ c∈C s,c)=0 := by
    rw [C,sum_map]
    change (∑ q∈triangle ×ˢ univ,direction (fun j:J => (j:V)) _ q)=0
    rw [block_sum]
    have val := fano_circuit.2.2.1
    rw [←triangle_image,sum_map] at val
    exact Prod.ext val rfl
  have cs := (metrics s).2.1
  refine ⟨sub,by rw [cs]; exact ⟨3*s+1,by omega⟩,sumC,?_⟩
  intro R rd odd z
  let S := univ.filter (fun q => edge s q ∈ R)
  have sm : S.map (edge s)=R := by
    ext x
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hq).2
    · intro h
      obtain ⟨q,_,rfl⟩ := mem_map.mp (rd h)
      exact mem_map.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  rw [←sm,sum_map] at z
  obtain ⟨sp,zr⟩ := (relation (fun j:J => (j:V)) _ S).mp z
  have len : R.card=(row S).card*(2*s+1) := by
    calc
      _ = S.card := (congrArg Finset.card sm).symm.trans (card_map _)
      _ = _ := by conv_lhs => rw [sp]; rw [card_product,card_univ,Fintype.card_option,Fintype.card_fin]
  have od : Odd (row S).card := (Nat.odd_mul.mp (len ▸ odd)).1
  let proj : J ↪ V := Function.Embedding.subtype _
  have threele := fano_circuit.2.2.2 ((row S).map proj)
    (fun x hx => by obtain ⟨j,_,rfl⟩ := mem_map.mp hx;exact j.property)
    (by simpa using od) (by simpa [proj] using zr)
  rw [fano_counts.2.1,card_map] at threele
  rw [cs,len]
  exact Nat.mul_le_mul_right _ threele
end Green51OddSubdivision

#print axioms Green51OddSubdivision.J
#print axioms Green51OddSubdivision.G
#print axioms Green51OddSubdivision.edge
#print axioms Green51OddSubdivision.D
#print axioms Green51OddSubdivision.triangle
#print axioms Green51OddSubdivision.C
#print axioms Green51OddSubdivision.triangle_image
#print axioms Green51OddSubdivision.metrics
#print axioms Green51OddSubdivision.shortest
