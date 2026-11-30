import Green51UniformSliceTests
import Green51UniformMomentSum

/-! # Exact first and second moments for the representation histogram -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51UniformSliceSpectrum
open scoped Classical Pointwise

noncomputable def weighted_spectrum {n : ℕ} (w : ℕ→ℝ) (A : Finset (Cube n)) : ℝ :=
  ∑ a ∈ (univ : Finset (Cube n)).erase 0, w (representatives A a).card

theorem first_moment {n : ℕ} (large : 3≤Fintype.card (Cube n)) (s : ℕ) (w : ℕ→ℝ) :
    (∑ A∈slice n s, weighted_spectrum w A)=
      ((Fintype.card (Cube n)-1:ℕ):ℝ)*pair_tests (Fintype.card (Cube n)) s (fun r _ => w r) := by
  classical
  unfold weighted_spectrum
  rw [sum_comm]
  have row (a : Cube n) (ha : a∈(univ : Finset (Cube n)).erase 0) :
      (∑ A∈slice n s, w (representatives A a).card)=
        pair_tests (Fintype.card (Cube n)) s (fun r _ => w r) := by
    have h := (mem_erase.mp ha).1
    obtain ⟨b,hb,ne⟩ := other_direction large h
    exact test_sum h hb ne s (fun r _ => w r)
  rw [sum_congr rfl row]
  simp [card_erase_of_mem]

theorem second_moment {n : ℕ} (large : 3≤Fintype.card (Cube n)) (s : ℕ) (w : ℕ→ℝ) :
    (∑ A∈slice n s, (weighted_spectrum w A)^2)=
      ((Fintype.card (Cube n)-1:ℕ):ℝ)*(pair_tests (Fintype.card (Cube n)) s (fun r _ => (w r)^2)+
        ((Fintype.card (Cube n)-2:ℕ):ℝ)*pair_tests (Fintype.card (Cube n)) s (fun r t => w r*w t)) := by
  classical
  let S := (univ : Finset (Cube n)).erase 0
  let f (A : ↥(slice n s)) (a : Cube n) := w (representatives A.val a).card
  have diag (a : Cube n) (ha : a∈S) : (∑ A, (f A a)^2)=
      pair_tests (Fintype.card (Cube n)) s (fun r _ => (w r)^2) := by
    have h := (mem_erase.mp ha).1
    obtain ⟨b,hb,ne⟩ := other_direction large h
    exact (sum_coe_sort (slice n s) (fun A => (w (representatives A a).card)^2)).trans
      (test_sum h hb ne s (fun r _ => (w r)^2))
  have off (a : Cube n) (ha : a∈S) (b : Cube n) (hb : b∈S) (ne : a≠b) :
      (∑ A, f A a * f A b)=pair_tests (Fintype.card (Cube n)) s (fun r t => w r*w t) :=
    (sum_coe_sort (slice n s) (fun A => w (representatives A a).card*w (representatives A b).card)).trans
      (test_sum (mem_erase.mp ha).1 (mem_erase.mp hb).1 ne s (fun r t => w r*w t))
  have all := Green51GraphDoubleCovariance.uniform_square_sum S f _ _ diag off
  have cardS : S.card=Fintype.card (Cube n)-1 := by simp [S,card_erase_of_mem]
  rw [cardS,Nat.sub_sub] at all
  rw [←sum_coe_sort (slice n s) (fun A => (weighted_spectrum w A)^2)]
  exact all

noncomputable def slice_variance {n : ℕ} (s : ℕ) (g : Finset (Cube n)→ℝ) : ℝ :=
  let m := (∑ A∈slice n s, g A)/(slice n s).card
  (∑ A∈slice n s, (g A-m)^2)/(slice n s).card

theorem variance_formula {n : ℕ} (large : 3≤Fintype.card (Cube n)) (s : ℕ)
    (possible : s≤Fintype.card (Cube n)) (w : ℕ→ℝ) :
    let N := Fintype.card (Cube n)
    let B : ℝ := N.choose s
    let m := ((N-1:ℕ):ℝ)*pair_tests N s (fun r _ => w r)/B
    slice_variance (n:=n) s (weighted_spectrum w)=
      ((N-1:ℕ):ℝ)*(pair_tests N s (fun r _ => (w r)^2)+
        ((N-2:ℕ):ℝ)*pair_tests N s (fun r t => w r*w t))/B-m^2 := by
  classical
  dsimp only
  let g := weighted_spectrum (n:=n) w
  let m := (∑ A∈slice n s,g A)/(slice n s).card
  have pos : (0:ℝ)<(slice n s).card := by rw [slice_card];exact_mod_cast Nat.choose_pos possible
  have eq : ∑ A∈slice n s, (g A-m)^2 =
      (∑ A∈slice n s, (g A)^2)-2*(∑ A∈slice n s,g A)*m+(slice n s).card*m^2 := by
    simp_rw [sub_sq]
    simp [sum_add_distrib,sum_sub_distrib,sum_mul,mul_sum,mul_assoc,mul_comm,mul_left_comm]
  change (∑ A∈slice n s,(g A-m)^2)/(slice n s).card=_
  rw [eq]
  dsimp only [m,g]
  rw [second_moment large,first_moment large,slice_card]
  rw [slice_card] at pos
  field_simp [ne_of_gt pos]
  ring

end Green51UniformSliceSpectrum

#print axioms Green51UniformSliceSpectrum.weighted_spectrum
#print axioms Green51UniformSliceSpectrum.first_moment
#print axioms Green51UniformSliceSpectrum.second_moment
#print axioms Green51UniformSliceSpectrum.slice_variance
#print axioms Green51UniformSliceSpectrum.variance_formula
