import Green39BernoulliTranslateBound
import Green39BernoulliSliceComparison
import Green39TypicalDifferenceSet

/-! # Uniform-slice form of the fixed-centre Newman bound -/

open Real Finset Green39BernoulliTranslateBound Green39BernoulliSliceComparison
open Green39TypicalDifferenceSet Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39NewmanSliceTail

variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def exponent (N k m : ℕ) : ℝ := (N:ℝ)*(1-(k:ℝ)/N)^m/m

theorem tail (T : Finset G) {k m : ℕ} (kp : 0<k) (kn : k<Fintype.card G)
    (mp : 0 < m) (mn : m≤Fintype.card G) (cap : T.card ≤ m) :
    chance (fun A => A+T=univ) k ≤ ((Fintype.card G:ℝ)+1)*exp (-exponent (Fintype.card G) k m) := by
  let N := Fintype.card G
  let p := (k:ℝ)/N
  let q := 1-p
  have nn : (0:ℝ)<N := by exact_mod_cast Fintype.card_pos (α:=G)
  have pp : 0<p := div_pos (by exact_mod_cast kp) nn
  have po : p<1 := (div_lt_one nn).mpr (by exact_mod_cast kn)
  have qq : 0<q := sub_pos.mpr po
  have norm : p+q=1 := by dsimp [q];ring
  have mean : (N:ℝ)*p=k := by dsimp [p];field_simp
  obtain ⟨W,sub,_,eq⟩ := exists_subsuperset_card_eq (subset_univ T) cap (by simpa only [card_univ] using mn)
  have lift := chance_mono k (P:=fun A : Finset G => A+T=univ) (Q:=fun A => A+W=univ) (by
    intro A cover
    apply univ_subset_iff.mp
    rw [←cover]
    exact add_subset_add_left sub)
  have fixed := covering W (card_pos.mp (mp.trans_eq eq.symm)) pp qq norm
  have h := (compare (fun A : Finset G => A+W=univ) pp qq norm mean kn.le).trans (mul_le_mul_of_nonneg_left fixed (by positivity))
  rw [eq] at h
  apply lift.trans (h.trans_eq ?_)
  unfold exponent
  congr 2
  dsimp [q,p,N]
  ring

#print axioms tail

end Green39NewmanSliceTail
