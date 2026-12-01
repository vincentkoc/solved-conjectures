import Green51CubicOmissionCoordinates

/-! # Allowing lower-degree polynomials in a family of graph sumsets -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical

namespace Green51CubicOmissions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {I : Type*} [Fintype I]

theorem affine_derivative (b a z x h : K) :
    cubic 0 b a z x+cubic 0 b a z (x+h)=b*h^2+a*h := by
  unfold cubic;ring_nf <;> reduce_mod_char!

noncomputable def affine_image (b a : K) : Finset (K×K) := by
  classical
  exact (univ.erase (0:K)).image (fun h => (h,b*h^2+a*h))

theorem split_affine (u b a z : I → K) :
    let P := {i : I // u i ≠ 0}
    let genuine := missed (fun i : P => cubic (u i.val) (b i.val) (a i.val) (z i.val))
    let all := missed (fun i : I => cubic (u i) (b i) (a i) (z i))
    genuine.card ≤ all.card+(Fintype.card I-Fintype.card P)*(Fintype.card K-1) := by
  classical
  let P := {i : I // u i ≠ 0}
  let Z := univ.filter (fun i : I => u i=0)
  let g (i : I) := cubic (u i) (b i) (a i) (z i)
  let M := missed (fun i : P => g i.val)
  let A := missed g
  let extra := Z.biUnion (fun i => affine_image (b i) (a i))
  have cover : M ⊆ A ∪ extra := by
    rintro ⟨h,v⟩ hv
    have cond := (mem_missed (fun i : P => g i.val) h v).mp hv
    by_cases m : (h,v) ∈ A
    · exact mem_union_left _ m
    · have rep : ∃ i x,g i x+g i (x+h)=v := by
        by_contra! none
        exact m ((mem_missed g h v).mpr ⟨cond.1,fun i ⟨x,k⟩ => none i x k⟩)
      obtain ⟨i,x,hx⟩ := rep
      have zero : u i=0 := by
        by_contra nz
        exact cond.2 (⟨i,nz⟩ : P) ⟨x,hx⟩
      change cubic (u i) (b i) (a i) (z i) x+cubic (u i) (b i) (a i) (z i) (x+h)=v at hx
      rw [zero,affine_derivative] at hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,zero⟩,
        mem_image.mpr ⟨h,mem_erase.mpr ⟨cond.1,mem_univ _⟩,Prod.ext rfl hx⟩⟩)
  have count (i : I) : (affine_image (b i) (a i)).card ≤ Fintype.card K-1 :=
    card_image_le.trans (by simp)
  have aff : extra.card ≤ Z.card*(Fintype.card K-1) := by
    calc _ ≤ ∑ i ∈ Z,(affine_image (b i) (a i)).card := card_biUnion_le
         _ ≤ ∑ _i ∈ Z,(Fintype.card K-1) := sum_le_sum (fun i _ => count i)
         _ = _ := by simp
  have pcard : (univ.filter (fun i : I => u i ≠ 0)).card=Fintype.card P := by
    rw [Fintype.card_subtype]
  have eq := card_filter_add_card_filter_not (s := (univ : Finset I)) (fun i => u i=0)
  change Z.card+(univ.filter (fun i : I => u i ≠ 0)).card=_ at eq
  rw [pcard,card_univ] at eq
  change M.card ≤ A.card+_
  apply ((card_le_card cover).trans (card_union_le ..)).trans
  exact Nat.add_le_add_left (aff.trans (by rw [show Z.card=Fintype.card I-Fintype.card P by omega])) _

theorem empty_genuine (f : I → K → K) [IsEmpty I] :
    (missed f).card=(Fintype.card K-1)*Fintype.card K := by
  classical
  have eq : missed f=(univ.erase (0:K)) ×ˢ univ := by
    ext p; simp [missed]
  rw [eq,card_product];simp

end Green51CubicOmissions

#print axioms Green51CubicOmissions.affine_derivative
#print axioms Green51CubicOmissions.split_affine
#print axioms Green51CubicOmissions.empty_genuine
