import Green33SquareGap
import Green33OneLabelExceptionalOrders
import Green33AsymmetricAlternatives

/-! Five candidate orders per preceding square at the rounded size bound. -/
namespace Green33Coset
open Finset Filter Green33LongShift Green33AsymmetricGap Green33ReflectionRigidity
open scoped Pointwise Topology

/-- The number of exceptional moduli through N is O(√N). The additive
constant allows the finite range below the one-deletion theorem. -/
theorem five_orders (N:ℕ) :
    exceptionCount N≤(10^216)^2+2+5*⌈Real.sqrt (2*(N:ℝ))⌉₊ := by
  classical
  let M:ℕ:=10^216
  let K:=⌈Real.sqrt (2*(N:ℝ))⌉₊
  let R:=range K ×ˢ range 5
  let read (p:ℕ×ℕ):=p.1^2/2+p.2
  have sub : (range N).filter roundedException⊆range (M^2+2)∪R.image read := by
    intro n hn
    obtain ⟨idx,A,full,rounded,asym⟩:=mem_filter.mp hn
    let q:=Nat.succPNat n
    change A.card≤⌈Real.sqrt (2*(q:ℝ))⌉₊ at rounded
    by_cases big:M≤A.card
    · apply mem_union_right
      have bound:=square_gap (q:=q) A full (by exact_mod_cast big) asym
      have qle:q.val≤N:=mem_range.mp idx
      have size:A.card≤K := rounded.trans (Nat.ceil_le_ceil (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (show (q:ℝ)≤N by exact_mod_cast qle) (by norm_num))))
      have one:1≤A.card:=(show 1≤M by decide).trans big
      have less:(A.card:ℝ)<Real.sqrt (2*(q:ℝ))+1 :=
        (Nat.cast_le.mpr rounded).trans_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
      have left:((A.card-1:ℕ):ℝ)<Real.sqrt (2*(q:ℝ)) := by
        rw [Nat.cast_sub one,Nat.cast_one];linarith
      have sq:=pow_lt_pow_left₀ left (Nat.cast_nonneg _) (by decide : (2:ℕ)≠0)
      rw [Real.sq_sqrt (by positivity)] at sq
      have strict:(A.card-1)^2<2*q.val := by exact_mod_cast sq
      let m:=A.card-1
      change 2*(n+1)≤m^2+10 at bound
      change m^2<2*(n+1) at strict
      have lower:m^2/2≤n := by omega
      have upper:n-m^2/2<5 := by omega
      refine mem_image.mpr ⟨(m,n-m^2/2),mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr upper⟩,?_⟩
      · change A.card-1<K
        exact lt_of_lt_of_le (show A.card-1<A.card by omega) size
      · change m^2/2+(n-m^2/2)=n;omega
    · apply mem_union_left
      have order:=order_bound A full
      rw [ZMod.card] at order
      change 2*(n+1)≤A.card^2+2 at order
      have small:=Nat.pow_lt_pow_left (lt_of_not_ge big) (by decide : (2:ℕ)≠0)
      exact mem_range.mpr (by omega)
  have cnt:=(card_le_card sub).trans (card_union_le ..)
  have box:(R.image read).card≤K*5 := by simpa [R] using (card_image_le (s:=R) (f:=read))
  change ((range N).filter roundedException).card≤M^2+2+5*K
  rw [card_range] at cnt
  omega

/-- The left side is the pinned Green 33 type. Its witnesses may be
symmetric, or asymmetric and subject to the constant-ten bound. -/
theorem ordinary_iff :
    (∀ ε:ℝ,0<ε → ∃ᶠ q:ℕ+ in atTop,∃ A:Finset (ZMod q),
      A+A=univ ∧ |(A.card:ℝ)/Real.sqrt q-Real.sqrt 2|<ε) ↔
    endpointWith (fun _ A=>∃ c,reflectedPart A c=A) ∨
    endpointWith (fun q A=>(∀ c,reflectedPart A c≠A) ∧ 2*q.val≤(A.card-1)^2+10) := by
  constructor
  · intro green
    rcases Green33AsymmetricGap.ordinary_iff.mp green with sym|asym
    · exact Or.inl sym
    right
    intro ε ep
    let M:ℕ:=10^216
    apply ((asym (threshold/2-1) (by linarith) ε ep).and_eventually
      (eventually_ge_atTop (Nat.succPNat (M^2+2)))).mono
    rintro q ⟨⟨A,full,near,ns,_⟩,high⟩
    have big:M≤A.card := by
      by_contra! low
      have order:=order_bound A full
      rw [ZMod.card] at order
      change M^2+2+1≤q.val at high
      have small:=Nat.pow_lt_pow_left low (by decide : (2:ℕ)≠0)
      omega
    exact ⟨A,full,near,ns,square_gap A full (by exact_mod_cast big) ns⟩
  · rintro (sym|asym) ε ep
    · exact (sym ε ep).mono fun _ ⟨A,full,near,_⟩=>⟨A,full,near⟩
    · exact (asym ε ep).mono fun _ ⟨A,full,near,_⟩=>⟨A,full,near⟩

#print axioms five_orders
#print axioms ordinary_iff
end Green33Coset
