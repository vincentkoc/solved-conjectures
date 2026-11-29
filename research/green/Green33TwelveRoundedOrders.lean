import Green33TwelveOrderLoss
import Green33QuotientExceptionalCount

/-! A signed error bound of forty in the one-deletion core excludes every
sufficiently large rounded asymmetric basis at a multiple of twelve. -/
namespace Green33TwelveGap
open Finset Green33CoreSpectrum Green33ReflectionRigidity Green33LongShift
open scoped Pointwise Classical

/-- A reflected set with signed error at most 40 and both quotient maps
has at most 7,522 labels, independently of its ambient group. -/
theorem core_ceiling {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (C:Finset G) (c:G) (stable:reflectedPart C c=C) (f:G→+ZMod 3) (s3:Function.Surjective f)
    (h:G→+ZMod 4) (s4:Function.Surjective h) (bound:(∑ s:G,|signedError C c s|)≤40) :
    C.card≤7522 := by
  rcases simultaneous C c stable f s3 h s4 bound with big|⟨w,ws,fit⟩
  · exact_mod_cast (show (C.card:ℝ)≤7522 by linarith only [big])
  have sr:Real.sqrt 40<7 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have small:(w:ℝ)<87:=by linarith
  have cap:w≤86 := by
    have : w<87 := by exact_mod_cast small
    omega
  have sq:(w:ℝ)^2≤86^2 := by exact_mod_cast Nat.pow_le_pow_left cap 2
  have wr:(w:ℝ)≤86:=by exact_mod_cast cap
  exact_mod_cast (show (C.card:ℝ)≤7522 by nlinarith only [sq,wr,(abs_le.mp fit).1])

/-- At every sufficiently large full cyclic basis of rounded size on a
multiple of twelve, reflection is exact. -/
theorem rounded_reflection {q:ℕ+} (div:12∣q.val) (A:Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card) (rounded:A.card≤⌈Real.sqrt (2*(q:ℝ))⌉₊) :
    ∃ c,reflectedPart A c=A := by
  by_contra! asym
  obtain ⟨c,one,stable,holes⟩:=Green33Coset.rounded_core A full large rounded asym
  let C:=reflectedPart A c
  have card:=card_sdiff_add_card_eq_card (show C⊆A from filter_subset ..)
  change Green33AsymmetricGap.unpaired A c+C.card=A.card at card
  rw [one] at card
  have rc:1+(C.card:ℝ)=A.card := by exact_mod_cast card
  have size:(A.card:ℝ)<Real.sqrt (2*(q:ℝ))+1 :=
    (Nat.cast_le.mpr rounded).trans_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
  have sq:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) C.card)
    (show (C.card:ℝ)≤Real.sqrt (2*(q:ℝ)) by linarith only [rc,size]) 2
  rw [Real.sq_sqrt (by positivity)] at sq
  have hh:((univ\(C+C)).card:ℝ)≤9 := by exact_mod_cast holes
  have norm:=error_norm C c stable
  rw [ZMod.card] at norm
  have bd:(∑ s,|signedError C c s|)≤40 := by linarith only [sq,hh,norm]
  let d₃:3∣q.val:=(by decide : 3∣12).trans div
  let d₄:4∣q.val:=(by decide : 4∣12).trans div
  have cut:=core_ceiling C c stable (ZMod.castHom d₃ (ZMod 3)).toAddMonoidHom (ZMod.castHom_surjective d₃)
    (ZMod.castHom d₄ (ZMod 4)).toAddMonoidHom (ZMod.castHom_surjective d₄) bd
  have hi:(10:ℕ)^216≤A.card := by exact_mod_cast large
  omega

/-- Only finitely many multiples of twelve can be rounded asymmetric
exceptions. The index n denotes the positive modulus n+1. -/
theorem finite_rounded_orders :
    Set.Finite {n:ℕ | roundedException n ∧ 12∣n+1} := by
  apply (range ((10^216)^2+2)).finite_toSet.subset
  intro n hn
  obtain ⟨⟨A,full,rounded,asym⟩,div⟩:=hn
  have low:A.card<10^216 := by
    by_contra! big
    obtain ⟨c,eq⟩:=rounded_reflection (q:=Nat.succPNat n) div A full (by exact_mod_cast big) rounded
    exact asym c eq
  have ord:=order_bound A full
  rw [ZMod.card] at ord
  change 2*(n+1)≤A.card^2+2 at ord
  have small:=Nat.pow_lt_pow_left low (by decide : (2:ℕ)≠0)
  exact mem_range.mpr (by omega)

#print axioms core_ceiling
#print axioms rounded_reflection
#print axioms finite_rounded_orders
end Green33TwelveGap
