import Green33AsymmetricOrderGap
import Green33CoreSquareCenters
import Green33AbelianPrimeFactors
import Green33QuotientSquareEncoding

/-! Bounded square deficit forces reflection uniformly in the group, and
every odd prime divisor of its order confines the size to a square window. -/
namespace Green33AbelianDefect
open Finset Green33CoreSpectrum Green33ReflectionRigidity
open scoped Pointwise Classical

/-- A size k and an order q can be realized by an ordinary full two-basis
whose squared size exceeds twice the order by at most H. -/
def witness (H k q:ℕ) : Prop :=
  ∃ (G:Type) (_:AddCommGroup G) (_:Fintype G) (_:DecidableEq G),∃ A:Finset G,
    A+A=univ ∧ A.card=k ∧ Fintype.card G=q ∧ k^2≤2*q+H

theorem reflection_uniform :
    ∃ K:ℕ,∀ H:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      max K (4*H+1)≤A.card → A+A=univ → A.card^2≤2*Fintype.card G+H → ∃ c,reflectedPart A c=A := by
  have lt:(1:ℝ)/4<Green33AsymmetricGap.threshold := by
    unfold Green33AsymmetricGap.threshold
    linarith only [Real.sqrt_nonneg 41]
  obtain ⟨K,cut⟩:=Green33AsymmetricGap.asymmetric_order.{0} lt
  refine ⟨K,fun H G _ _ _ A large full gap=>?_⟩
  by_contra! asym
  have raw:=cut G A ((le_max_left ..).trans large) full asym
  change 1/4*(A.card:ℝ)<(A.card:ℝ)^2-2*Fintype.card G at raw
  have defect:(A.card:ℝ)^2≤2*Fintype.card G+H := by exact_mod_cast gap
  have big:4*H+1≤A.card := (le_max_right ..).trans large
  have more:4*(H:ℝ)+1≤A.card := by exact_mod_cast big
  linarith

theorem reflection_cutoff (H:ℕ) :
    ∃ L:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      L≤A.card → A+A=univ → A.card^2≤2*Fintype.card G+H → ∃ c,reflectedPart A c=A := by
  obtain ⟨K,cut⟩:=reflection_uniform
  exact ⟨max K (4*H+1),cut H⟩

/-- The sign mask, output fiber, integral readout and bounded offset
that encode a squared-size budget. -/
def sizeEncoding (pn:ℕ+) (odd:Odd pn.val) (H k:ℕ) : Prop :=
  let J:=Fintype.card (Freq (ZMod pn))
  let W:=(H+6)*J
  ∃ (S:Finset (Freq (ZMod pn))) (a:ZMod pn) (z e:ℤ),
    |(z:ℝ)|≤3*((W:ℝ)+1)*Real.sqrt k ∧
    e∈Icc (-(63*W:ℕ):ℤ) ((63*W:ℕ)+1:ℤ) ∧
    (⌊squareCenter (cyclic_half pn odd) S a z⌋+e).toNat=k

/-- The cutoff is at most a fixed multiple of (H+1)², uniformly as the
allowed absolute deficit H grows. -/
theorem encode_size_uniform {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    ∃ L:ℕ,∀ H:ℕ,∀ {k q:ℕ},L*(H+1)^2≤k → witness H k q → p∣q →
      sizeEncoding ⟨p,prime.pos⟩ odd H k := by
  let pn:ℕ+:=⟨p,prime.pos⟩
  let J:=Fintype.card (Freq (ZMod pn))
  obtain ⟨K,cut⟩:=reflection_uniform
  let L:=max (K+5) ((6*(1+21*J))^2)
  refine ⟨L,fun H k q high ex dv=>?_⟩
  let W:=(H+6)*J
  have one:1≤(H+1)^2:=pow_pos (Nat.succ_pos _) _
  have hK:K+5≤L:=le_max_left ..
  have hJ:(6*(1+21*J))^2≤L:=le_max_right ..
  have rc : max K (4*H+1)≤k := by
    have small:=Nat.mul_le_mul hK one
    have five:=Nat.mul_le_mul_right ((H+1)^2) (show 5≤L by omega)
    apply max_le <;> nlinarith only [small,five,high]
  have ls:(H+6+21*W)^2≤k := by
    have scale:H+6+21*W≤(6*(1+21*J))*(H+1) := by
      dsimp [W];nlinarith
    calc
      _ ≤ ((6*(1+21*J))*(H+1))^2 := Nat.pow_le_pow_left scale 2
      _ = _ := mul_pow ..
      _ ≤ _ := (Nat.mul_le_mul_right ((H+1)^2) hJ).trans high
  obtain ⟨G,g,f,d,A,full,hk,order,budget⟩:=ex
  obtain ⟨c,stable⟩:=cut H G A (hk ▸ rc) full (by rwa [hk,order])
  obtain ⟨π,sur⟩:=prime_quotient G prime (order ▸ dv)
  have mass:(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4≤(H+4:ℕ) := by
    simp only [full,sdiff_self,bot_eq_empty,card_empty,hk,order]
    have raw:(k:ℝ)^2≤2*q+H := by exact_mod_cast budget
    push_cast;linarith
  have size:(H:ℝ)+6+21*W≤Real.sqrt k:=Real.le_sqrt_of_sq_le (by exact_mod_cast ls)
  have wn:0≤(W:ℝ):=Nat.cast_nonneg _
  have hn:0≤(H:ℝ):=Nat.cast_nonneg _
  have wr:(W:ℝ)=((H:ℝ)+6)*J := by simp only [W,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  have non:1<Fintype.card (ZMod pn) := by rw [ZMod.card];exact prime.one_lt
  obtain ⟨S,a,z,close,cap⟩:=square_windows_budget (K:=ZMod pn) A c stable (H+4) mass π sur
    (cyclic_half pn odd) non (Real.sqrt k) (by push_cast;linarith only [size,wn])
    (by rw [Real.sq_sqrt (Nat.cast_nonneg _),hk])
    (by change 21*(((H+4:ℕ):ℝ)+2)*J≤_;push_cast;rw [wr] at size;nlinarith only [size,hn])
  change |(z:ℝ)|≤3*((((H+4:ℕ):ℝ)+2)*(J:ℝ)+1)*Real.sqrt k at cap
  rw [hk] at close
  have cb:|(k:ℝ)-squareCenter (cyclic_half pn odd) S a z|≤((63*W:ℕ):ℝ) := by
    push_cast at close ⊢;rw [wr];convert close using 1 <;> dsimp only [J] <;> ring
  obtain ⟨e,em,rec⟩:=encode_integer k (63*W) _ cb
  refine ⟨S,a,z,e,?_,em,rec⟩
  rw [wr];push_cast at cap;convert cap using 1 <;> dsimp only [J] <;> ring

/-- At a fixed odd prime divisor, encode every sufficiently large eligible
size by a sign pattern, a fiber, an integer imbalance, and a bounded offset. -/
theorem encode_size {H p:ℕ} (prime:p.Prime) (odd:Odd p) :
    let pn:ℕ+:=⟨p,prime.pos⟩
    let J:=Fintype.card (Freq (ZMod pn))
    let W:=(H+6)*J
    ∃ L:ℕ,∀ {k q:ℕ},L≤k → witness H k q → p∣q →
      ∃ (S:Finset (Freq (ZMod pn))) (a:ZMod pn) (z e:ℤ),
        |(z:ℝ)|≤3*((W:ℝ)+1)*Real.sqrt k ∧
        e∈Icc (-(63*W:ℕ):ℤ) ((63*W:ℕ)+1:ℤ) ∧
        (⌊squareCenter (cyclic_half pn odd) S a z⌋+e).toNat=k := by
  obtain ⟨L,enc⟩:=encode_size_uniform prime odd
  exact ⟨L*(H+1)^2,enc H⟩

#print axioms reflection_uniform
#print axioms reflection_cutoff
#print axioms encode_size
#print axioms encode_size_uniform
end Green33AbelianDefect
