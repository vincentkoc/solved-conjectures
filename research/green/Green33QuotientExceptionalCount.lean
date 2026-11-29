import Green33QuotientSquareEncoding

/-! Count rounded asymmetric cyclic orders divisible by a fixed odd
modulus using the bounded-width windows for the core size. -/
namespace Green33CoreSpectrum
open Finset Green33LongShift Green33ReflectionRigidity
open scoped Classical Pointwise

noncomputable def divisibleCount (p N:ℕ) : ℕ :=
  ((range N).filter fun n=>roundedException n ∧ p∣n+1).card

/-- Explicit finite count. Only the interval for z grows with N, at the
fourth-root scale. -/
theorem quotient_rectangle (p:ℕ+) (odd:Odd p.val) (np:1<p.val) (N:ℕ) :
    let J:=Fintype.card (Freq (ZMod p))
    let M:ℕ:=10^216+(42+21*J)^2+2
    let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
    let Z:=⌈3*((J:ℝ)+1)*Real.sqrt K⌉₊
    divisibleCount p.val N≤M^2+2+2^J*(p.val*((2*Z+1)*((126*J+2)*5))) := by
  classical
  let J:=Fintype.card (Freq (ZMod p))
  let M:ℕ:=10^216+(42+21*J)^2+2
  let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
  let Z:=⌈3*((J:ℝ)+1)*Real.sqrt K⌉₊
  let B:=63*J
  let T:=Finset (Freq (ZMod p)) × ZMod p × ℤ × ℤ × ℕ
  let R:Finset T:=univ ×ˢ (univ ×ˢ (Icc (-(Z:ℤ)) (Z:ℤ) ×ˢ (Icc (-(B:ℤ)) ((B:ℤ)+1) ×ˢ range 5)))
  let read (v:T):= (⌊squareCenter (cyclic_half p odd) v.1 v.2.1 v.2.2.1⌋+v.2.2.2.1).toNat^2/2+v.2.2.2.2
  have sub:((range N).filter fun n=>roundedException n ∧ p.val∣n+1)⊆
      range (M^2+2)∪R.image read := by
    intro n hn
    obtain ⟨idx,⟨A,full,rounded,asym⟩,div⟩:=mem_filter.mp hn
    let q:=Nat.succPNat n
    by_cases big:M≤A.card
    · apply mem_union_right
      have gm:10^216≤A.card := by dsimp only [M] at big;omega
      have lg:(42+21*J)^2≤A.card-1 := by dsimp only [M] at big;omega
      obtain ⟨S,a,z,e,r,zcap,em,rmax,eq⟩:=encode_modulus (q:=q) odd np div A full
        (by exact_mod_cast gm) rounded asym lg
      have qle:q.val≤N:=mem_range.mp idx
      have bound:A.card≤K:=rounded.trans (Nat.ceil_le_ceil (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (show (q:ℝ)≤N by exact_mod_cast qle) (by norm_num))))
      have mr:((A.card-1:ℕ):ℝ)≤K := by exact_mod_cast (Nat.sub_le A.card 1).trans bound
      have zn:0≤(3:ℝ)*((J:ℝ)+1) := by positivity
      have rz:|(z:ℝ)|≤(Z:ℝ) := zcap.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mr) zn).trans (Nat.le_ceil _))
      have zi:z∈Icc (-(Z:ℤ)) (Z:ℤ) := by
        apply mem_Icc.mpr
        exact_mod_cast abs_le.mp rz
      apply mem_image.mpr
      refine ⟨(S,a,z,e,r),?_,?_⟩
      · exact mem_product.mpr ⟨mem_univ S,mem_product.mpr ⟨mem_univ a,
          mem_product.mpr ⟨zi,mem_product.mpr ⟨em,mem_range.mpr rmax⟩⟩⟩⟩
      · exact eq.symm
    · apply mem_union_left
      have order:=order_bound A full
      rw [ZMod.card] at order
      change 2*(n+1)≤A.card^2+2 at order
      have sm:=Nat.pow_lt_pow_left (lt_of_not_ge big) (by decide : (2:ℕ)≠0)
      exact mem_range.mpr (by omega)
  have left:(Icc (-(Z:ℤ)) (Z:ℤ)).card=2*Z+1 := by rw [Int.card_Icc];omega
  have right:(Icc (-(B:ℤ)) ((B:ℤ)+1)).card=126*J+2 := by rw [Int.card_Icc];dsimp only [B];omega
  have box:R.card=2^J*(p.val*((2*Z+1)*((126*J+2)*5))) := by
    dsimp only [R,T]
    simp only [card_product,card_univ,left,right,card_range,Fintype.card_finset,ZMod.card,J]
  have cap:=(card_le_card sub).trans (card_union_le ..)
  rw [card_range] at cap
  have img:=(card_image_le (s:=R) (f:=read)).trans_eq box
  exact cap.trans (Nat.add_le_add_left img (M^2+2))


/-- For each fixed odd divisor p>1 the exceptional count through N is at
most a constant depending on p times the fourth root of N. -/
theorem fourth_root (p:ℕ+) (odd:Odd p.val) (np:1<p.val) :
    ∃ D:ℝ,0<D ∧ ∀ N:ℕ,0<N → (divisibleCount p.val N:ℝ)≤D*Real.sqrt (Real.sqrt N) := by
  let J:=Fintype.card (Freq (ZMod p))
  let M:ℕ:=10^216+(42+21*J)^2+2
  let L:ℕ:=2^J*(p.val*((126*J+2)*5))
  let D:ℝ:=(M:ℝ)^2+2+L*(12*((J:ℝ)+1)+3)
  refine ⟨D,by dsimp only [D];positivity,?_⟩
  intro N npN
  let R:=Real.sqrt (Real.sqrt N)
  let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
  let Z:=⌈3*((J:ℝ)+1)*Real.sqrt K⌉₊
  have nn:(1:ℝ)≤N := by exact_mod_cast npN
  have sr:1≤Real.sqrt N:=Real.one_le_sqrt.mpr nn
  have ro:1≤R:=Real.one_le_sqrt.mpr sr
  have rs:R^2=Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
  have small:Real.sqrt (2*(N:ℝ))≤2*Real.sqrt N := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ceilK:=Nat.ceil_lt_add_one (Real.sqrt_nonneg (2*(N:ℝ)))
  change (K:ℝ)<_ at ceilK
  have rootK:Real.sqrt K≤2*R := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith only [ro],by nlinarith only [ceilK,small,rs,sr]⟩
  have fac:0≤3*((J:ℝ)+1) := by positivity
  have ceiling:=Nat.ceil_lt_add_one (mul_nonneg fac (Real.sqrt_nonneg (K:ℝ)))
  change (Z:ℝ)<_ at ceiling
  have boundZ:(2*(Z:ℝ)+1)≤(12*((J:ℝ)+1)+3)*R := by
    have h:=mul_le_mul_of_nonneg_left rootK fac
    nlinarith only [ceiling,h,ro]
  have cnt:=quotient_rectangle p odd np N
  change divisibleCount p.val N≤M^2+2+2^J*(p.val*((2*Z+1)*((126*J+2)*5))) at cnt
  have cl:divisibleCount p.val N≤M^2+2+L*(2*Z+1) := by
    convert cnt using 1
    dsimp only [L]
    ring
  have cr:(divisibleCount p.val N:ℝ)≤(M:ℝ)^2+2+L*(2*(Z:ℝ)+1) := by exact_mod_cast cl
  have tz:=mul_le_mul_of_nonneg_left boundZ (Nat.cast_nonneg (α:=ℝ) L)
  have init:=mul_le_mul_of_nonneg_left ro (show 0≤(M:ℝ)^2+2 by positivity)
  change (divisibleCount p.val N:ℝ)≤D*R
  dsimp only [D]
  nlinarith only [cr,tz,init]


noncomputable def factorCount (P:Finset ℕ+) (N:ℕ) : ℕ :=
  ((range N).filter fun n=>roundedException n ∧ ∃ p∈P,p.val∣n+1).card

/-- The same fourth-root rate holds for the union of any fixed finite
collection of odd divisibility classes. -/
theorem finite_factors (P:Finset ℕ+) (eligible:∀ p∈P,Odd p.val ∧ 1<p.val) :
    ∃ D:ℝ,0<D ∧ ∀ N:ℕ,0<N → (factorCount P N:ℝ)≤D*Real.sqrt (Real.sqrt N) := by
  induction P using Finset.induction_on with
  | empty =>
      exact ⟨1,by norm_num,fun N _=>by simp [factorCount,Real.sqrt_nonneg]⟩
  | @insert p P hp ih =>
      have ep:=eligible p (mem_insert_self p P)
      obtain ⟨A,apos,ac⟩:=fourth_root p ep.1 ep.2
      obtain ⟨B,bpos,bc⟩:=ih (fun q h=>eligible q (mem_insert_of_mem h))
      refine ⟨A+B,add_pos apos bpos,fun N pn=>?_⟩
      let S:=fun n:ℕ=>roundedException n
      let U:Finset ℕ:=(range N).filter fun n=>S n ∧ p.val∣n+1
      let V:Finset ℕ:=(range N).filter fun n=>S n ∧ ∃ q∈P,q.val∣n+1
      have sub:((range N).filter fun n=>S n ∧ ∃ q∈insert p P,q.val∣n+1)⊆U∪V := by
        intro n hn
        obtain ⟨idx,ex,q,hq,dv⟩:=mem_filter.mp hn
        rcases mem_insert.mp hq with eq|inP
        · subst q;exact mem_union_left _ (mem_filter.mpr ⟨idx,ex,dv⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨idx,ex,q,inP,dv⟩)
      have raw:factorCount (insert p P) N≤divisibleCount p.val N+factorCount P N :=
        (card_le_card sub).trans (card_union_le ..)
      have realCount:(factorCount (insert p P) N:ℝ)≤(divisibleCount p.val N:ℝ)+factorCount P N := by exact_mod_cast raw
      rw [add_mul]
      exact realCount.trans (add_le_add (ac N pn) (bc N pn))

#print axioms finite_factors

#print axioms fourth_root

#print axioms quotient_rectangle
end Green33CoreSpectrum
