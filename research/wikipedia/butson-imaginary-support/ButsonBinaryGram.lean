import ButsonCenteredGram

/-! Binary Gram identities for the imaginary-entry indicators of arbitrary reference rows. -/

set_option pp.fullNames true

open Finset Complex Matrix
namespace ButsonHadamardMatrix.ImaginarySupport

noncomputable def mask (z : ℂ) : ZMod 2 := if z.im=0 then 0 else 1

theorem mask_based {z w : ℂ} (hz : z^4=1) (hw : w^4=1) :
    mask (z*star w)=mask z+mask w := by
  rcases fourth_values hz with rfl|rfl|rfl|rfl <;>
    rcases fourth_values hw with rfl|rfl|rfl|rfl <;>
    norm_num [mask,Complex.star_def,Complex.mul_im] <;> decide

private theorem split_coordinates {a b t : ℤ}
    (h : 2*(a:ℂ)+2*(b:ℂ)*I=2*(t:ℂ)) : a=t ∧ b=0 := by
  have re := congrArg Complex.re h
  have im := congrArg Complex.im h
  norm_num [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] at re im
  exact ⟨re,im⟩

/-- At order 2 modulo 4, the binary differences of any two nonreference row masks have
even self-pairing and odd mutual pairing relative to the chosen row. -/
theorem binary_gram {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsButsonHadamard 4 M) (hn : n=4*b+2) (r i k : Fin n) (hi : i≠r) (hk : k≠r) :
    ∑ j, (mask (M i j)+mask (M r j))*(mask (M k j)+mask (M r j)) =
      (if i=k then (0:ZMod 2) else 1) := by
  let L (a j : Fin n) := leftBit (based M r a j)
  let R (a j : Fin n) := rightBit (based M r a j)
  let U (j : Fin n) := L i j*L k j+R i j*R k j
  let V (j : Fin n) := R i j*L k j-L i j*R k j
  let T : ℤ := if i=k then n else 2*b+1
  have e := centered_gram hm r i k hi hk
  have coord : 2*((∑ j, U j:ℤ):ℂ)+2*((∑ j, V j:ℤ):ℂ)*I=2*(T:ℂ) := by
    have a (j) := centered_product (based_root hm r i j) (based_root hm r k j)
    change ∀ j, _ = 2*(U j:ℂ)+2*(V j:ℂ)*I at a
    simp_rw [a] at e
    rw [sum_add_distrib,←sum_mul,←mul_sum,←mul_sum] at e
    push_cast
    rw [e]
    dsimp [T]
    split_ifs <;> rw [hn] <;> push_cast <;> ring
  obtain ⟨u,v⟩ := split_coordinates coord
  have mask_id (a j : Fin n) : mask (M a j)+mask (M r j) = ((L a j+R a j:ℤ):ZMod 2) := by
    rw [←mask_based (hm.2.1 a j) (hm.2.1 r j)]
    exact (bit_support (based_root hm r a j)).symm
  have pair (j) : ((L i j+R i j:ℤ):ZMod 2)*((L k j+R k j:ℤ):ZMod 2) =
      (U j:ZMod 2)+(V j:ZMod 2) := by
    dsimp [U,V]
    push_cast
    rw [sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
    ring
  simp_rw [mask_id,pair]
  rw [sum_add_distrib,←Int.cast_sum,←Int.cast_sum,u,v,Int.cast_zero,add_zero]
  dsimp [T]
  split_ifs <;> simp [hn,show (2:ZMod 2)=0 by decide,show (4:ZMod 2)=0 by decide]

end ButsonHadamardMatrix.ImaginarySupport

#print axioms ButsonHadamardMatrix.ImaginarySupport.binary_gram
