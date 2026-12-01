import Green51BinaryFirstColumnLaw
import Green51BinaryMissedTargetLimit

/-! # the missed-target recurrence for arbitrary finite binary spaces -/

open scoped Pointwise

open Finset Green51FibreBalance Module
open scoped Classical

namespace Green51CubicMatrixProfile
universe u

theorem column_law (d : ℕ) : ∀ (W : Type u) [AddCommGroup W] [Module F W] [Fintype W],
    ∀ y : W, y≠0 → columnRate d y=missed d (finrank F W) := by
  induction d with
  | zero => intro W _ _ _ y hy;exact empty_columns y hy
  | succ d ih =>
    intro W _ _ _ y hy
    let n := finrank F W
    let D := ((univ : Finset W).erase 0).erase y
    have hyD : y∈(univ : Finset W).erase 0 := mem_erase.mpr ⟨hy,mem_univ _⟩
    have dc : D.card=Fintype.card W-2 := by
      dsimp [D]
      rw [card_erase_of_mem hyD,card_erase_of_mem (mem_univ _),card_univ]
      omega
    have rem (b : W) (hb : b∈D) : sliceRate d y b=missed d (n-1) := by
      obtain ⟨by',hb'⟩ := mem_erase.mp hb
      have bn := (mem_erase.mp hb').1
      let V := Submodule.span F ({b} : Set W)
      letI : Fintype (W ⧸ V) := Fintype.ofFinite _
      have yc : V.mkQ y≠0 := column_target_ne_zero b y hy (Ne.symm by')
      have rank : finrank F (W ⧸ V)=n-1 := by
        have h := Submodule.finrank_quotient_add_finrank V
        have one : finrank F V=1 := finrank_span_singleton bn
        dsimp only [n]
        omega
      rw [slice_quotient d y b V rfl,ih (W ⧸ V) _ yc,rank]
    have rest : ∑ b∈D,sliceRate d y b=D.card*(missed d (n-1)) := by
      calc _ = ∑ _∈D,missed d (n-1) := sum_congr rfl rem
           _ = _ := by simp
    have sum1 := sum_erase_add (univ : Finset W) (sliceRate d y) (mem_univ 0)
    have sum2 := sum_erase_add (univ.erase (0:W)) (sliceRate d y) hyD
    change (∑ b∈D,sliceRate d y b)+sliceRate d y y=_ at sum2
    have card : Fintype.card W=2^n := by rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    have cardR : (Fintype.card W:ℝ)=2^n := by exact_mod_cast card
    calc
      columnRate (d+1) y = (∑ b : W,sliceRate d y b)/(Fintype.card W:ℝ) :=
        (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)).mpr (split_first d y)
      _ = missed (d+1) n := by
        rw [←sum1,←sum2,rest,slice_target,slice_zero,ih W y hy,dc,cardR,card,missed]
        ring

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.column_law
