import Green53TwoStepStarOmissions

/-! # Missing differences with an arbitrary number of coordinate flips -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps Green53MedianAffineBlocking
namespace Green53GrowingRadiusCodimension
open scoped Classical
local notation "F" => ZMod 2

def flip_word {n : ℕ} : Option (Fin n)→Cube n
  | none => 0
  | some j => unit_word j

def flip_sites {n : ℕ} : Option (Fin n)→Finset (Fin n)
  | none => ∅
  | some j => {j}

theorem flip_outside {n : ℕ} (u : Option (Fin n)) (j : Fin n) (h : j∉flip_sites u) :
    flip_word u j=0 := by
  cases u with
  | none => rfl
  | some i => simpa [flip_sites,flip_word,unit_word,Pi.single_apply] using h

theorem flip_zeros {n r : ℕ} (u : Fin r→Option (Fin n)) :
    (zeros (1+∑ i,flip_word (u i))).card≤r := by
  classical
  let B := univ.biUnion fun i => flip_sites (u i)
  have sub : zeros (1+∑ i,flip_word (u i))⊆B := by
    intro j hj
    by_contra absent
    have outside (i : Fin r) : j∉flip_sites (u i) :=
      fun hit => absent (mem_biUnion.mpr ⟨i,mem_univ _,hit⟩)
    have val := (mem_filter.mp hj).2
    change (1+∑ i,flip_word (u i)) j=0 at val
    simpa [Finset.sum_apply,flip_outside _ _ (outside _)] using val
  have each (i : Fin r) : (flip_sites (u i)).card≤1 := by cases u i <;> simp [flip_sites]
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum fun i _ => each i).trans_eq (by simp)))

theorem flip_omission {K n R r : ℕ} (b : Fin K→Frame n) (rad : n+r<2*(R+1))
    (c : Fin K→Cube n) (T : Finset (Cube n)) (i : Fin K) (u : Fin r→Option (Fin n)) :
    (b i).symm (1+∑ j,flip_word (u j))∈omitted b c R T := by
  classical
  let y := (b i).symm (1+∑ j,flip_word (u j))
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨x,hx,z,hz,eqn⟩
  change x+z=y at eqn
  have ident : x+y=z := by rw [←eqn,←add_assoc,ZModModule.add_self,zero_add]
  have hit : (witnesses b (fun l => b l (c l)) y R).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,fun l => ⟨hx.1 l,ident ▸ hz.1 l⟩⟩⟩
  have cap := necessary_capacity b (fun l => b l (c l)) y hit i
  rw [show b i y=1+∑ j,flip_word (u j) from (b i).apply_symm_apply _] at cap
  have bound := flip_zeros u
  omega

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.flip_word
#print axioms Green53GrowingRadiusCodimension.flip_sites
#print axioms Green53GrowingRadiusCodimension.flip_outside
#print axioms Green53GrowingRadiusCodimension.flip_zeros
#print axioms Green53GrowingRadiusCodimension.flip_omission
