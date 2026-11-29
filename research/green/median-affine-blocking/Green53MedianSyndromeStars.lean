import Green53TypicalStarBlockers
import Green53BinaryBlockingLower
import Green53DisjointAntipodalCaps

/-! # Every translate of a basis star and the actual missing differences -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical
local notation "F" => ZMod 2

theorem unit_zeros {n : ℕ} (j : Fin n) : zeros (1+unit_word j)=({j}:Finset (Fin n)) := by
  ext i
  by_cases e : i=j
  · subst i; simp [zeros,unit_word,Pi.single_apply,ZModModule.add_self]
  · have ne := Ne.symm e
    simp [zeros,unit_word,Pi.single_apply,e,ne]

theorem translated_blocks {K n d : ℕ} {b : Fin K → Frame n} (full : all_columns b d)
    (v : Fin K → Cube n) (B : Finset (Cube n))
    (inc : ∀ i j,v i+column (b i) j∈B) : blocks d B := by
  intro Q onto w
  obtain ⟨i,hi⟩ := full Q onto
  obtain ⟨j,hj⟩ := hi (w-Q (v i))
  change Q (column (b i) j)=w-Q (v i) at hj
  exact ⟨_,inc i j,by rw [map_add,hj]; abel⟩

theorem star_omission {K n R : ℕ} (b : Fin K → Frame n) (rad : n≤2*R)
    (c : Fin K → Cube n) (T : Finset (Cube n)) (i : Fin K) (j : Fin n) :
    (b i).symm 1+column (b i) j∈omitted b c R T := by
  classical
  let y := (b i).symm 1+column (b i) j
  have word : b i y=1+unit_word j := by simp [y,column]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨x,hx,z,hz,eqn⟩
  change x+z=y at eqn
  have ident : x+y=z := by rw [←eqn,←add_assoc,ZModModule.add_self,zero_add]
  have hit : (witnesses b (fun l => b l (c l)) y R).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,fun l => ⟨hx.1 l,ident ▸ hz.1 l⟩⟩⟩
  have cap := necessary_capacity b (fun l => b l (c l)) y hit i
  rw [word,unit_zeros,card_singleton] at cap
  omega

theorem omitted_blocks {K n d R : ℕ} {b : Fin K → Frame n} (full : all_columns b d)
    (rad : n≤2*R) (c : Fin K → Cube n) (T : Finset (Cube n)) :
    blocks d (omitted b c R T) :=
  translated_blocks full (fun i => (b i).symm 1) _ (star_omission b rad c T)

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.unit_zeros
#print axioms Green53MedianAffineBlocking.translated_blocks
#print axioms Green53MedianAffineBlocking.star_omission
#print axioms Green53MedianAffineBlocking.omitted_blocks
