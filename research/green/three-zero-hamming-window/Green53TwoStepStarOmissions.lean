import Green53MedianSyndromeStars

/-! # Omitted differences with two flipped coordinates -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53ExactMedianCaps Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

theorem pair_zeros {n : ℕ} (j k : Fin n) :
    (zeros (1+unit_word j+unit_word k)).card≤2 := by
  classical
  have sub : zeros (1+unit_word j+unit_word k) ⊆ {j,k} := by
    intro i hi
    by_contra absent
    have hj : i≠j := by aesop
    have hk : i≠k := by aesop
    simpa [zeros,unit_word,Pi.single_apply,hj,hk,hj.symm,hk.symm] using hi
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

theorem pair_omission {K n R : ℕ} (b : Fin K → Frame n) (rad : n<2*R)
    (c : Fin K → Cube n) (T : Finset (Cube n)) (i : Fin K) (j k : Fin n) :
    (b i).symm 1+column (b i) j+column (b i) k∈omitted b c R T := by
  classical
  let y := (b i).symm 1+column (b i) j+column (b i) k
  have word : b i y=1+unit_word j+unit_word k := by simp [y,column]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨x,hx,z,hz,eqn⟩
  change x+z=y at eqn
  have ident : x+y=z := by rw [←eqn,←add_assoc,ZModModule.add_self,zero_add]
  have hit : (witnesses b (fun l => b l (c l)) y R).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,fun l => ⟨hx.1 l,ident ▸ hz.1 l⟩⟩⟩
  have cap := necessary_capacity b (fun l => b l (c l)) y hit i
  rw [word] at cap
  have two := pair_zeros j k
  omega

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.pair_zeros
#print axioms Green53ThreeZeroHammingWindow.pair_omission
