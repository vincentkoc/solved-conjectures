import Green39CyclicGapLaw
import Green39PuncturePointProbabilities
import Green39SharpAffineHoles

/-! # The literal uniform cyclic cover proportion for a singly punctured interval -/

open Finset Green39CyclicGapLaw Green39TrimmedTupleBounds Green39PuncturePointProbabilities
open Green39HoleGapMarginal Green39IndependentSliceProbability Green39DirectedGapMarks
open Green39SliceExtensions
open scoped Pointwise Classical

namespace Green39CyclicPunctureFrequency

theorem population {p k : ℕ} (kp : 0<k) (fit : k≤p) :
    p.choose k*k = p*(samples (Fin k) (p-k)).card := by
  have id := Nat.add_one_mul_choose_eq (p-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1≤p),Nat.sub_add_cancel kp] at id
  rw [size,tail,Nat.sub_zero,Nat.add_sub_of_le fit]
  rw [Nat.choose_symm_of_eq_add (show p-1=(p-k)+(k-1) by omega)]
  exact id.symm

private theorem ratio {a b d e k p : ℕ} (h : a*k=p*b) (pop : d*k=p*e)
    (kp : 0<k) (dp : 0<d) (ep : 0<e) : (a:ℝ)/d=(b:ℝ)/e := by
  rw [div_eq_div_iff (by exact_mod_cast dp.ne') (by exact_mod_cast ep.ne')]
  suffices eqn : a*e=b*d by exact_mod_cast eqn
  apply Nat.eq_of_mul_eq_mul_right kp
  calc
    _ = (a*k)*e := by ring
    _ = b*(p*e) := by rw [h]; ring
    _ = _ := by rw [←pop]; ring

theorem cover {p k m t : ℕ} [NeZero p] (kp : 0<k) (fit : k≤p) (inside : t < m) (small : m < p) :
    chance (fun A : Finset (ZMod p) => A+(progression 1 m).erase (t:ZMod p)=univ) k =
      frequency (samples (Fin k) (p-k)) (fun f => (keys (finRotate k) m t f).card=0) := by
  let W := samples (Fin k) (p-k)
  let S := (progression (1:ZMod p) m).erase (t:ZMod p)
  let R := keys (finRotate k) m t
  have active (f : Fin k →₀ ℕ) : (∃ i, obstruction m t (f i) (f (finRotate k i))) ↔ ¬(R f).card=0 := by
    change _ ↔ (R f).card≠0
    rw [←Nat.pos_iff_ne_zero,Finset.card_pos]
    exact ⟨fun ⟨i,h⟩ => ⟨i,mem_keys.mpr h⟩,fun ⟨i,h⟩ => ⟨i,mem_keys.mp h⟩⟩
  have cnt := count_fail fit inside small
  simp only [active] at cnt
  change (good (fun A => A+S ≠ univ) k).card*k=p*(W.filter (fun f => ¬(R f).card=0)).card at cnt
  have pop := population kp fit
  change p.choose k*k = p*W.card at pop
  have den₂ : 0<W.card := by
    by_contra! z
    have : W.card=0 := by omega
    rw [this,Nat.mul_zero] at pop
    exact (Nat.mul_pos (Nat.choose_pos fit) kp).ne' pop
  have fail : chance (fun A => A+S≠univ) k=frequency W (fun f => ¬(R f).card=0) := by
    unfold chance frequency
    rw [ZMod.card]
    convert! ratio cnt pop kp (Nat.choose_pos fit) den₂ using 2
    simp only [Nat.cast_inj]
    apply congrArg Finset.card
    ext f
    simp
  have total := Green39SharpAffineHoles.complement_chance
    (G:=ZMod p) (k:=k) (by simpa only [ZMod.card] using fit) (fun A => A+S=univ)
  rw [fail] at total
  have comp : frequency W (fun f => (R f).card=0)+frequency W (fun f => ¬(R f).card=0)=1 := by
    unfold frequency
    rw [←add_div,←Nat.cast_add,card_filter_add_card_filter_not,div_self (by exact_mod_cast den₂.ne')]
  linarith only [total,comp]

#print axioms population
#print axioms cover

end Green39CyclicPunctureFrequency
