import Erdos478ShiftedFactorialSignMeans

/-! Fourier inversion on finitely many signs converts word means to
an error bound uniform in the requested square/nonsquare labels. -/
namespace Erdos478.FactorialSignWords
open Finset
open scoped BigOperators Classical
variable (p : ℕ) [Fact p.Prime]

def matchesWord (S : Finset ℕ) (e : ℕ → ℤ) (x : ZMod p) := ∀ i∈S,facSign p ((x+(i:ZMod p)).val)=e i

noncomputable def signCount (S : Finset ℕ) (e : ℕ → ℤ) := (univ.filter (matchesWord p S e)).card

theorem pattern_indicator (S : Finset ℕ) (e : ℕ → ℤ) (signs : ∀ i∈S,e i=1 ∨ e i= -1) (x : ZMod p) :
    (∏ i∈S,(1+e i*facSign p ((x+(i:ZMod p)).val)))=if matchesWord p S e x then (2:ℤ)^S.card else 0 := by
  classical
  split_ifs with hit
  · have one (i : ℕ) (hi : i∈S) : 1+e i*facSign p ((x+(i:ZMod p)).val)=2 := by
      rw [hit i hi]
      rcases signs i hi with q|q <;> norm_num [q]
    rw [prod_congr rfl one,prod_const]
  · have bad : ∃ i∈S,facSign p ((x+(i:ZMod p)).val)≠e i := by
      by_contra no
      exact hit (fun i hi ↦ Classical.byContradiction (fun ne ↦ no ⟨i,hi,ne⟩))
    obtain ⟨i,hi,ne⟩ := bad
    apply prod_eq_zero hi
    have dich := quadraticChar_dichotomy (factorial_unit p (ZMod.val_lt (x+(i:ZMod p))))
    change facSign p _=1 ∨ facSign p _= -1 at dich
    rcases signs i hi with ep|en <;> rcases dich with sp|sn <;> simp_all

def fourierTerm (e : ℕ → ℤ) (U : Finset ℕ) := (∏ i∈U,e i)*(∑ x : ZMod p,word p U x)

theorem sign_expansion (S : Finset ℕ) (e : ℕ → ℤ) (signs : ∀ i∈S,e i=1 ∨ e i= -1) :
    (2:ℤ)^S.card*signCount p S e-p=∑ U∈S.powerset.erase ∅,fourierTerm p e U := by
  classical
  let w := fun (x : ZMod p) ↦ ∏ i∈S,(1+e i*facSign p ((x+(i:ZMod p)).val))
  have indicator : (∑ x,w x)=(2:ℤ)^S.card*signCount p S e := by
    simp only [w,pattern_indicator p S e signs,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,signCount]
    ring
  have expand : (∑ x,w x)=∑ U∈S.powerset,fourierTerm p e U := by
    simp only [w,prod_one_add,fourierTerm,word,mul_sum,prod_mul_distrib]
    exact sum_comm
  have split := sum_erase_add S.powerset (fourierTerm p e) (show ∅∈S.powerset by simp)
  have empty : fourierTerm p e ∅=p := by simp [fourierTerm,word,ZMod.card]
  rw [empty,←expand,indicator] at split
  omega

theorem fourier_error (S : Finset ℕ) (e : ℕ → ℤ) (signs : ∀ i∈S,e i=1 ∨ e i= -1) (H : ℕ)
    (all : ∀ U⊆S,U.Nonempty → ((2:ℤ)^S.card*H)*|∑ x : ZMod p,word p U x|≤p) :
    (H:ℤ)*|(2:ℤ)^S.card*signCount p S e-p|≤p := by
  classical
  let B := S.powerset.erase ∅
  let L := (2:ℤ)^S.card
  have lp : 0<L := by dsimp [L];positivity
  have one (U : Finset ℕ) (hu : U∈B) : (L*H)*|fourierTerm p e U|≤p := by
    have sub := mem_powerset.mp (mem_of_mem_erase hu)
    have co : |∏ i∈U,e i|=1 := by
      rw [abs_prod]
      apply prod_eq_one
      intro i hi
      rcases signs i (sub hi) with q|q <;> simp [q]
    rw [fourierTerm,abs_mul,co,one_mul]
    exact all U sub (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hu))
  have total := sum_le_sum one
  simp only [←mul_sum,sum_const,nsmul_eq_mul] at total
  have card : (B.card:ℤ)≤L := by
    dsimp [L]
    exact_mod_cast (card_le_card (erase_subset ∅ S.powerset)).trans_eq (card_powerset S)
  rw [sign_expansion p S e signs]
  apply (mul_le_mul_iff_right₀ lp).mp
  calc
    _ = (L*H)*|∑ U∈B,fourierTerm p e U| := by ring
    _ ≤ (L*H)*∑ U∈B,|fourierTerm p e U| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ _ := total
    _ ≤ _ := mul_le_mul_of_nonneg_right card (by positivity)

end Erdos478.FactorialSignWords

#print axioms Erdos478.FactorialSignWords.matchesWord
#print axioms Erdos478.FactorialSignWords.signCount
#print axioms Erdos478.FactorialSignWords.pattern_indicator
#print axioms Erdos478.FactorialSignWords.fourierTerm
#print axioms Erdos478.FactorialSignWords.sign_expansion
#print axioms Erdos478.FactorialSignWords.fourier_error
