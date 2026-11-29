import Erdos478RationalRisingWindows

/-! # Three increasing common matches determine an identical anchor and alignment -/
namespace Erdos478.RisingOverlaps.RationalWindow
open AnchorQuotients
variable {p ℓ v : ℕ} {a b : Anchor ℓ v p}

/-- A pair of positions in each window has the same rational quotient. -/
def Agree (a b : Anchor ℓ v p) (i I j J : ℕ) :=
  entry a I/entry a i=entry b J/entry b j

theorem increasing_agree {i I j J : ℕ} (hi : i<I) (hj : j<J) (h : Agree a b i I j J) :
    rise (phase a+i) (I-i)=rise (phase b+j) (J-j) := by
  rw [←prefix_increment,←prefix_increment,Nat.add_sub_of_le hi.le,Nat.add_sub_of_le hj.le]
  exact h

theorem equal_length_alignment [Fact p.Prime] {i j h : ℕ} (hh : 0<h)
    (eq : rise (phase a+i) h=rise (phase b+j) h) : a=b ∧ i=j := by
  have bottom := forward_denominators hh hh eq
  have base := Nat.pow_left_injective hh.ne' bottom
  let A := a.coord i h hh
  let B := b.coord j h hh
  have rat : (Label.forward A).rational=(Label.forward B).rational :=
    (rational_forward ..).trans (eq.trans (rational_forward ..).symm)
  have cross : A.top*B.bottom=B.top*A.bottom := by
    exact_mod_cast (sub_eq_zero.mp (Label.rational_iff_det.mp rat) : (A.top:ℤ)*B.bottom=(B.top:ℤ)*A.bottom)
  have top : A.top=B.top := Nat.eq_of_mul_eq_mul_right (show 0<B.bottom from Nat.pow_pos B.base_pos)
    (by simpa only [show A.bottom=B.bottom from bottom] using cross)
  have words : word b.q (a.t+a.q*i) h=word b.q (b.t+b.q*j) h := by
    change word a.q (a.t+a.q*i) h=word b.q (b.t+b.q*j) h at top
    simpa only [base] using top
  have xx := (word_strict b.q hh).injective words
  have coords : A=B := Forward.ext base xx rfl
  have out := Anchor.coord_injective hh hh coords
  exact ⟨out.1,out.2.1⟩

theorem increasing_triple [Fact p.Prime] {i I U j J V : ℕ}
    (iI : i<I) (IU : I<U) (jJ : j<J) (JV : J<V)
    (one : Agree a b i I j J) (two : Agree a b i U j V) : a=b ∧ i=j := by
  have e := increasing_agree iI jJ one
  have E := increasing_agree (iI.trans IU) (jJ.trans JV) two
  by_cases len : I-i=J-j
  · rw [←len] at e
    exact equal_length_alignment (by omega) e
  · have hq : 1<a.q := by have := a.proper;have := a.fraction_pos;omega
    exact (no_second_forward_balance (x:=phase a+i) (y:=phase b+j)
      (by have := phase_pos a; positivity) (by have := phase_pos b; positivity)
      hq (by omega) (by omega) (by omega : I-i<U-i) len (forward_denominators (by omega) (by omega) e)
      (forward_denominators (by omega) (by omega) E) e E).elim

theorem tail_increasing {i I : ℕ} (hi : 0 < i) (hiI : i < I) : 1<entry a I/entry a i := by
  have ev := prefix_increment a i (I-i)
  rw [Nat.add_sub_of_le hiI.le] at ev
  rw [ev]
  apply rise_gt_one _ (by omega)
  have h : (1:ℚ) ≤ i := by exact_mod_cast hi
  linarith [phase_pos a]

#print axioms increasing_triple
#print axioms equal_length_alignment
#print axioms tail_increasing
end Erdos478.RisingOverlaps.RationalWindow
