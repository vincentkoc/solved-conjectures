import Green33AbelianBoundedDefect

/-! Count exact cardinalities that occur in bounded-defect full bases in
finite abelian groups whose orders have a specified odd prime divisor. -/
namespace Green33AbelianDefect
open Finset Green33CoreSpectrum
open scoped Classical

def occursAt (H p k:ℕ):Prop:=∃ q,witness H k q ∧ p∣q

noncomputable def atPrimeCount (H p K:ℕ):ℕ:=((range K).filter (occursAt H p)).card

/-- For a fixed prime the number of eligible exact sizes below K is O(√K).
The groups and their orders are free to vary with the size. -/
theorem prime_count (H:ℕ) {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    ∃ D:ℝ,0<D ∧ ∀ K:ℕ,0<K → (atPrimeCount H p K:ℝ)≤D*Real.sqrt K := by
  classical
  let pn:ℕ+:=⟨p,prime.pos⟩
  let J:=Fintype.card (Freq (ZMod pn))
  let W:=(H+6)*J
  let B:=63*W
  let U:=3*(W+1)
  obtain ⟨L,encode⟩:=encode_size (H:=H) prime odd
  let C:=2^J*(p*(2*B+2))
  let D:ℝ:=L+C*(4*(U:ℝ)+1)+1
  refine ⟨D,by dsimp only [D];positivity,fun K pos=>?_⟩
  let Z:=U*⌈Real.sqrt K⌉₊
  let T:=Finset (Freq (ZMod pn)) × ZMod pn × ℤ × ℤ
  let R:Finset T:=univ ×ˢ (univ ×ˢ (Icc (-(Z:ℤ)) (Z:ℤ) ×ˢ Icc (-(B:ℤ)) ((B:ℤ)+1)))
  let read (v:T):=(⌊squareCenter (cyclic_half pn odd) v.1 v.2.1 v.2.2.1⌋+v.2.2.2).toNat
  have sub:(range K).filter (occursAt H p)⊆range L∪R.image read := by
    intro k hk
    obtain ⟨idx,q,ex,dv⟩:=mem_filter.mp hk
    by_cases small:k<L
    · exact mem_union_left _ (mem_range.mpr small)
    · obtain ⟨S,a,z,e,cap,em,rec⟩:=encode (le_of_not_gt small) ex dv
      change |(z:ℝ)|≤3*((W:ℝ)+1)*Real.sqrt k at cap
      have zr:|(z:ℝ)|≤(Z:ℝ) := by
        have sk:Real.sqrt (k:ℝ)≤⌈Real.sqrt K⌉₊ :=
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr (mem_range.mp idx).le)).trans (Nat.le_ceil _)
        have scale:=mul_le_mul_of_nonneg_left sk (Nat.cast_nonneg (α:=ℝ) U)
        change |(z:ℝ)|≤((U*⌈Real.sqrt K⌉₊:ℕ):ℝ)
        rw [Nat.cast_mul]
        apply cap.trans
        simpa only [U,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using scale
      have zi:z∈Icc (-(Z:ℤ)) (Z:ℤ) := by apply mem_Icc.mpr;exact_mod_cast abs_le.mp zr
      exact mem_union_right _ (mem_image.mpr ⟨(S,a,z,e),mem_product.mpr
        ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨zi,em⟩⟩⟩,rec⟩)
  have wc:(Icc (-(B:ℤ)) ((B:ℤ)+1)).card=2*B+2 := by rw [Int.card_Icc];omega
  have zc:(Icc (-(Z:ℤ)) (Z:ℤ)).card=2*Z+1 := by rw [Int.card_Icc];omega
  have card:R.card=C*(2*Z+1) := by
    dsimp only [R,T,C]
    simp only [card_product,card_univ,Fintype.card_finset,ZMod.card,wc,zc]
    change 2^J*(p*((2*Z+1)*(2*B+2)))=_
    ring
  have raw:atPrimeCount H p K≤L+C*(2*Z+1) :=
    (card_le_card sub).trans ((card_union_le ..).trans
      (add_le_add (le_of_eq (card_range _)) (card_image_le.trans_eq card)))
  have lifted:(atPrimeCount H p K:ℝ)≤(L:ℝ)+C*(2*(Z:ℝ)+1) := by exact_mod_cast raw
  have one:1≤Real.sqrt K:=Real.one_le_sqrt.mpr (by exact_mod_cast pos)
  have ceil:=Nat.ceil_lt_add_one (Real.sqrt_nonneg (K:ℝ))
  have upper:2*(Z:ℝ)+1≤(4*(U:ℝ)+1)*Real.sqrt K := by
    dsimp only [Z];push_cast
    have cc:((⌈Real.sqrt K⌉₊:ℕ):ℝ)≤2*Real.sqrt K := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left cc (Nat.cast_nonneg (α:=ℝ) U),one]
  have scaled:=mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℝ) C)
  dsimp only [D]
  nlinarith only [lifted,scaled,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) L),one]

#print axioms prime_count
end Green33AbelianDefect
