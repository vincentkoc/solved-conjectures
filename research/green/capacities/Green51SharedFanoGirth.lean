import Green51SharedFanoRelations
import Green51DirectionNullity

/-! # Exact nullity and shortest odd relations -/

namespace Green51SharedRow
open Finset Green53ParityThreshold Green51RetractionBoundary Green51OddSubdivision Green51GirthFrame
open scoped Classical

def embed (m a:ℕ) : Labels m a ↪ Space m a := ⟨value m a,injective m a⟩
def directions (m a:ℕ) : Finset (Space m a) := univ.map (embed m a)
def witness (m a:ℕ) : Finset (Space m a) := (lifted m a triangle).map (embed m a)

theorem triangle_size : triangle.card=3 := (card_map (Function.Embedding.subtype _) |>.symm).trans
    (congrArg Finset.card triangle_image |>.trans fano_counts.2.1)

theorem triangle_zero : (∑ j∈triangle,(j:V))=0 := by
  have eq := fano_circuit.2.2.1
  rw [←triangle_image,sum_map] at eq
  exact eq

theorem witness_size (m a:ℕ) : (witness m a).card=3*(m+1)+a := by
  simp [witness,lift_card,triangle_size,show Odd 3 by decide]

theorem shortest_witness (m a:ℕ) (po:Odd (m+1+a)) : ShortestOddCircuit (directions m a) (witness m a) := by
  refine ⟨map_subset_map.mpr (subset_univ _),?_,?_,?_⟩
  · rw [witness_size,Nat.odd_iff]
    rw [Nat.odd_iff] at po
    omega
  · rw [witness,sum_map]
    change (∑ e∈lifted m a triangle,value m a e)=0
    rw [lift_sum,triangle_zero];rfl
  · intro R sub odd zero
    let S := univ.filter (fun i => embed m a i ∈ R)
    have eq : S.map (embed m a)=R := by
      ext z
      constructor
      · intro h
        obtain ⟨i,hi,rfl⟩ := mem_map.mp h
        exact (mem_filter.mp hi).2
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_map.mp (sub h)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    rw [←eq,sum_map] at zero
    rw [←eq,card_map] at odd ⊢
    rw [witness_size]
    exact odd_minimum m a odd zero

theorem spans_space (m a:ℕ) : Submodule.span F (Set.range (value m a))=⊤ := by
  let W := Submodule.span F (Set.range (value m a))
  have generator (j:Labels m a) : value m a j∈W := Submodule.subset_span ⟨j,rfl⟩
  have common (y:Fin a → F) : ((0,y):Space m a)∈W := by
    have eq : (∑ i:Fin a,y i • value m a (.inr i))=(0,y) := by
      apply Prod.ext
      · simp [Prod.fst_sum,value]
      · funext j
        simp [Prod.snd_sum,Finset.sum_apply,value,Pi.single_apply,mul_ite]
    exact eq ▸ W.sum_mem (fun i _ => W.smul_mem _ (generator (.inr i)))
  let inc : Group V J m →ₗ[F] Space m a := LinearMap.inl _ _ _
  have inclusion : Submodule.span F (Set.range (base m))≤W.comap inc := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    have h := W.sub_mem (generator (.inl q)) (common (if q.2=none then shared a else 0))
    change (base m q,0)∈W
    simpa [value,Prod.mk_sub_mk] using h
  have full : Submodule.span F (Set.range (base m))=⊤ := by
    apply Green51OddSubdivision.spans
    intro x
    by_cases z:x=0
    · exact Or.inl z
    · exact Or.inr ⟨⟨x,mem_erase.mpr ⟨z,mem_univ _⟩⟩,rfl⟩
  rw [full] at inclusion
  apply top_le_iff.mp
  rintro ⟨x,y⟩ _
  have inW : ((x,0):Space m a)∈W := inclusion (Submodule.mem_top (x:=x))
  simpa using W.add_mem inW (common y)

theorem exact_nullity (m a:ℕ) : (directions m a).card=Green51Nullity.rank (directions m a)+4 := by
  have rows : Fintype.card J=7 := (Fintype.card_coe _).trans fano_counts.1
  have range : (directions m a:Set (Space m a))=Set.range (value m a) := by ext x;simp [directions,embed]
  rw [Green51Nullity.rank,range,spans_space,finrank_top]
  simp [directions,Labels,Space,Green51OddSubdivision.Group,Slot,V,Module.finrank_prod,Module.finrank_pi_fintype,
    Module.finrank_self,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,rows,fano_counts.1]
  omega

end Green51SharedRow

#print axioms Green51SharedRow.embed
#print axioms Green51SharedRow.directions
#print axioms Green51SharedRow.witness
#print axioms Green51SharedRow.triangle_size
#print axioms Green51SharedRow.triangle_zero
#print axioms Green51SharedRow.witness_size
#print axioms Green51SharedRow.shortest_witness
#print axioms Green51SharedRow.spans_space
#print axioms Green51SharedRow.exact_nullity
