import Green33CoreSquareCenters
import Green33SquareGapOrders

/-! Recover a possible modulus from its quotient sign data and a bounded
integer offset around the predicted core size. -/
namespace Green33CoreSpectrum
open Finset Green33ReflectionRigidity Green33AsymmetricGap Green33Coset
open scoped Pointwise Classical

/-- Rounding the predicted real center costs at most one extra integer. -/
theorem encode_integer (m B:ℕ) (v:ℝ) (close:|(m:ℝ)-v|≤B) :
    ∃ e∈Icc (-(B:ℤ)) ((B:ℤ)+1),(⌊v⌋+e).toNat=m := by
  let e:ℤ:=(m:ℤ)-⌊v⌋
  refine ⟨e,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
  · have le:=Int.floor_le v
    have lo:=(abs_le.mp close).1
    have z:-(B:ℝ)≤(m:ℝ)-(⌊v⌋:ℤ) := by linarith
    exact_mod_cast z
  · have lt:=Int.lt_floor_add_one v
    have hi:=(abs_le.mp close).2
    have z:(m:ℝ)-(⌊v⌋:ℤ)≤B+1 := by linarith
    exact_mod_cast z
  · dsimp [e];simp

theorem cyclic_half (p:ℕ+) (odd:Odd p.val) (z:ZMod p) : ∃ u,u+u=z := by
  obtain ⟨k,eq⟩:=odd
  refine ⟨(k+1)•z,?_⟩
  rw [←add_nsmul,show k+1+(k+1)=p.val+1 by omega,add_nsmul,one_nsmul]
  simp


/-- A rounded exceptional modulus in a fixed odd quotient is recovered
from a sign pattern, a quotient element, one integer of size O(√k), and
two bounded offsets. -/
theorem encode_modulus {p q:ℕ+} (odd:Odd p.val) (np:1<p.val) (div:p.val∣q.val)
    (A:Finset (ZMod q)) (full:A+A=univ) (large:(10:ℝ)^216≤A.card)
    (rounded:A.card≤⌈Real.sqrt (2*(q:ℝ))⌉₊) (asym:∀ c,reflectedPart A c≠A)
    (long:(42+21*Fintype.card (Freq (ZMod p)))^2≤A.card-1) :
    let J:=Fintype.card (Freq (ZMod p))
    let half:=cyclic_half p odd
    ∃ (S:Finset (Freq (ZMod p))) (a:ZMod p) (z e:ℤ) (r:ℕ),
      |(z:ℝ)|≤3*((J:ℝ)+1)*Real.sqrt (A.card-1:ℕ) ∧
      e∈Icc (-(63*J:ℕ):ℤ) ((63*J:ℕ)+1:ℤ) ∧ r<5 ∧
      q.val-1=(⌊squareCenter half S a z⌋+e).toNat^2/2+r := by
  classical
  let J:=Fintype.card (Freq (ZMod p))
  let m:=A.card-1
  let s:=Real.sqrt m
  have one:1≤A.card := by exact_mod_cast (show (1:ℝ)≤A.card by linarith only [large])
  have sn:0≤s:=Real.sqrt_nonneg _
  have sq:s^2=m:=Real.sq_sqrt (Nat.cast_nonneg _)
  have big:42+21*(J:ℝ)≤s:=Real.le_sqrt_of_sq_le (by exact_mod_cast long)
  have non:1<Fintype.card (ZMod p) := by rwa [ZMod.card]
  obtain ⟨c,u,stable,holes⟩:=rounded_core A full large rounded asym
  let C:=reflectedPart A c
  have total:=card_sdiff_add_card_eq_card (show C⊆A from filter_subset ..)
  change unpaired A c+C.card=A.card at total
  have cm:C.card=m := by dsimp only [m];omega
  have root:s^2=C.card:=sq.trans (by exact_mod_cast cm.symm)
  have ce:(A.card:ℝ)<Real.sqrt (2*(q:ℝ))+1:=
    (Nat.cast_le.mpr rounded).trans_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
  have lb:(m:ℝ)<Real.sqrt (2*(q:ℝ)) := by dsimp only [m];rw [Nat.cast_sub one,Nat.cast_one];linarith
  have ll:=pow_lt_pow_left₀ lb (Nat.cast_nonneg _) (by decide : (2:ℕ)≠0)
  rw [Real.sq_sqrt (by positivity)] at ll
  have lower:m^2<2*q.val := by exact_mod_cast ll
  have small:C.card^2≤2*Fintype.card (ZMod q) := by rw [cm,ZMod.card];exact lower.le
  let π:ZMod q→+ZMod p:=(ZMod.castHom div (ZMod p)).toAddMonoidHom
  let half:=cyclic_half p odd
  obtain ⟨S,a,z,window,bound⟩:=square_windows C c stable holes small π
    (ZMod.castHom_surjective div) half non s (by linarith only [big,Nat.cast_nonneg (α:=ℝ) J])
    root (by change 21*(J:ℝ)≤s;linarith only [big])
  rw [cm] at window
  obtain ⟨e,em,id⟩:=encode_integer m (63*J) (squareCenter half S a z) (by exact_mod_cast window)
  let r:=q.val-1-m^2/2
  have high:2*q.val≤m^2+10:=square_gap A full large asym
  refine ⟨S,a,z,e,r,bound,em,?_,?_⟩
  · dsimp only [r];omega
  · rw [id];dsimp only [r];omega

#print axioms encode_modulus

#print axioms encode_integer
#print axioms cyclic_half
end Green33CoreSpectrum
