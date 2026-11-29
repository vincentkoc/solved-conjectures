import Green33UniversalOneDeletion
import Green33OneLabelCoreDefect

/-! The order of a sufficiently large asymmetric cyclic basis is at most
ten above the preceding square after doubling the modulus. -/
namespace Green33Coset
open Finset Filter Green33OddResidual Green33LongShift Green33AsymmetricGap
open Green33ReflectionRigidity Green33CoreDefect
open scoped Pointwise Topology

/-- One deletion suffices at all sufficiently large basis sizes throughout
this fixed additive window, for every cyclic modulus. -/
theorem size_window {q : ℕ+} (A : Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card)
    (close:(A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤1+margin/2) :
    ∃ c,unpaired A c≤1 ∧ reflectedPart (reflectedPart A c) c=reflectedPart A c := by
  let k:ℝ:=A.card
  let s:=Real.sqrt (2*(q:ℝ))
  have sq:s^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  have kn:0≤k := Nat.cast_nonneg _
  change k-s≤_ at close
  have cost:=mul_le_mul_of_nonneg_left close kn
  have g:gap A≤(2+margin)*A.card := by
    rw [gap,ZMod.card]
    change k^2-2*(q:ℝ)≤(2+margin)*k
    calc
      k^2-2*(q:ℝ) = 2*(k*(k-s))-(k-s)^2 := by rw [←sq];ring
      _ ≤ 2*(k*(k-s)) := sub_le_self _ (sq_nonneg _)
      _ ≤ 2*(k*(1+margin/2)) := by linarith only [cost]
      _ = (2+margin)*k := by ring
  obtain ⟨c,one⟩:=gap_rigidity A full large g
  refine ⟨c,one,?_⟩
  ext z
  exact mem_filter.trans (and_iff_left_of_imp (reflect_mem_iff A c z).mpr)

private theorem exactly_one {q : ℕ+} (A : Finset (ZMod q)) (c:ZMod q)
    (atmost:unpaired A c≤1) (ne:reflectedPart A c≠A) : unpaired A c=1 := by
  by_contra! h
  have zero:unpaired A c=0 := by omega
  have eq:=card_sdiff_add_card_eq_card (show reflectedPart A c⊆A from filter_subset ..)
  change unpaired A c+(reflectedPart A c).card=A.card at eq
  exact ne (eq_of_subset_of_card_le (filter_subset ..) (by omega))

/-- Every sufficiently large asymmetric full basis obeys the same constant-ten
order bound as a basis with a single unmatched label. -/
theorem square_gap {q : ℕ+} (A : Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card) (asym:∀ c,reflectedPart A c≠A) :
    2*q.val≤(A.card-1)^2+10 := by
  by_cases far:2*q.val≤(A.card-1)^2
  · omega
  have pos:1≤A.card := by
    have p:(1:ℝ)≤A.card := by linarith only [large]
    exact_mod_cast p
  have sq:((A.card-1:ℕ):ℝ)^2≤2*(q:ℝ) := by exact_mod_cast le_of_lt (lt_of_not_ge far)
  have small:((A.card-1:ℕ):ℝ)≤Real.sqrt (2*(q:ℝ)) := Real.le_sqrt_of_sq_le sq
  rw [Nat.cast_sub pos,Nat.cast_one] at small
  have close:(A.card:ℝ)-Real.sqrt (2*(q:ℝ))≤1+margin/2 := by dsimp [margin];linarith
  obtain ⟨c,h,_⟩:=size_window A full large close
  simpa only [ZMod.card] using ten_bound A full c (exactly_one A c h (asym c))

/-- At the rounded scale, deleting the single unmatched label from an
asymmetric basis leaves at most nine residues without a sum. -/
theorem rounded_core {q : ℕ+} (A : Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card) (rounded:A.card≤⌈Real.sqrt (2*(q:ℝ))⌉₊)
    (asym:∀ c,reflectedPart A c≠A) :
    ∃ c,unpaired A c=1 ∧ reflectedPart (reflectedPart A c) c=reflectedPart A c ∧
      (univ\(reflectedPart A c+reflectedPart A c)).card≤9 := by
  let s:=Real.sqrt (2*(q:ℝ))
  have sp:0≤s := Real.sqrt_nonneg _
  have sq:s^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  have size : (A.card:ℝ)<s+1 := (Nat.cast_le.mpr rounded).trans_lt (Nat.ceil_lt_add_one sp)
  have close:(A.card:ℝ)-s≤1+margin/2 := by dsimp [margin];linarith
  obtain ⟨c,h,stable⟩:=size_window A full large close
  have one:=exactly_one A c h (asym c)
  refine ⟨c,one,stable,nine_holes A full c one ?_⟩
  have eq:=card_sdiff_add_card_eq_card (show reflectedPart A c⊆A from filter_subset ..)
  change unpaired A c+(reflectedPart A c).card=A.card at eq
  rw [one] at eq
  have rr : (1:ℝ)+(reflectedPart A c).card=A.card := by exact_mod_cast eq
  have sc:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (reflectedPart A c).card)
    (show ((reflectedPart A c).card:ℝ)≤s by linarith only [size,rr]) 2
  rw [sq] at sc
  rw [ZMod.card]
  exact_mod_cast sc

/-- Explicit inverse-linear error in the additive cost of asymmetry. -/
theorem additive_cost {q : ℕ+} (A : Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card) (asym:∀ c,reflectedPart A c≠A) :
    1-5/((A.card:ℝ)-1)≤(A.card:ℝ)-Real.sqrt (2*(q:ℝ)) := by
  let m:ℝ:=(A.card:ℝ)-1
  let s:=Real.sqrt (2*(q:ℝ))
  have mp:0<m := by dsimp [m];linarith only [large]
  have pos:1≤A.card := by exact_mod_cast (show (1:ℝ)≤A.card by linarith only [large])
  have sq:s^2=2*(q:ℝ) := Real.sq_sqrt (by positivity)
  have raw : 2*(q:ℝ)≤((A.card-1:ℕ):ℝ)^2+10 := by exact_mod_cast square_gap A full large asym
  rw [Nat.cast_sub pos,Nat.cast_one] at raw
  change 2*(q:ℝ)≤m^2+10 at raw
  suffices h:s-m≤5/m by dsimp only [m,s] at h;linarith
  apply (le_div_iff₀ mp).mpr
  nlinarith only [raw,sq,sq_nonneg (s-m)]

#print axioms size_window
#print axioms square_gap
#print axioms rounded_core
#print axioms additive_cost
end Green33Coset
