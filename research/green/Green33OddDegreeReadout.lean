import Green33SquareFiberReadout

/-! Quotient Fourier readout at a prescribed positive real scale. -/
namespace Green33PolynomialCurvature
open Finset Green33SquareRootSieve Green33AbelianDefect Green33CoreSpectrum
open scoped Classical Pointwise

/-- If k is within D of s², a fixed prime quotient reads s to precision
Oₚ((H+D+1)/s) at a prescribed nonzero fiber. -/
theorem real_tube {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    let pn:ℕ+:=⟨p,prime.pos⟩
    let J:=Fintype.card (Freq (ZMod pn))
    ∃ C:ℕ,∀ (H D k:ℕ) (s:ℝ), (C:ℝ)*((H:ℝ)+D+1) ≤ s → (|(k:ℝ)-s^2| ≤ (D:ℝ)) → occursAt H p k →
      ∃ S:Finset (Freq (ZMod pn)),∃ z:ℤ,
        ‖(z:ℂ)-(s:ℂ)*mask (pattern S) 1-mask (offset (cyclic_half pn odd) S) 1‖≤
          (J:ℝ)*(((H:ℝ)+D+6)/2)/s := by
  let pn:ℕ+:=⟨p,prime.pos⟩
  obtain ⟨R,cut⟩:=reflection_uniform
  refine ⟨R+6,fun H D k s large close ⟨q,ex,dv⟩=>?_⟩
  obtain ⟨G,g,f,d,A,full,size,order,budget⟩:=ex
  have hs:(R:ℝ)+6≤ s ∧ 4*(H:ℝ)+1≤ s ∧ (H:ℝ)+D+6≤ s:=by
    push_cast at large
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (Nat.cast_nonneg (α:=ℝ) H),mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (Nat.cast_nonneg (α:=ℝ) D)]
    constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (Nat.cast_nonneg (α:=ℝ) H),mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) (Nat.cast_nonneg (α:=ℝ) D)]
  have sl:s≤k:=by
    have two:2≤ s:=by linarith [hs.1,Nat.cast_nonneg (α:=ℝ) R]
    nlinarith only [(abs_le.mp close).1,hs.2.2,mul_nonneg (show 0≤ s by linarith only [two]) (sub_nonneg.mpr two),Nat.cast_nonneg (α:=ℝ) H]
  have high:max R (4*H+1)≤k:=by
    apply max_le
    · exact_mod_cast ((show (R:ℝ)≤ s by linarith [hs.1]).trans sl)
    · exact_mod_cast hs.2.1.trans sl
  obtain ⟨c,stable⟩:=cut H G A (size ▸ high) full (by rwa [size,order])
  obtain ⟨π,onto⟩:=prime_quotient G prime (order ▸ dv)
  have mass:(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4+|(A.card:ℝ)-s^2|≤(H:ℝ)+D+4:=by
    rw [full,sdiff_self,bot_eq_empty,card_empty,size,order]
    have bg:(k:ℝ)^2≤2*q+H:=by exact_mod_cast budget
    push_cast;linarith
  have non:1<Fintype.card (ZMod pn):=by rw [ZMod.card];exact prime.one_lt
  obtain ⟨S,all⟩:=real_readout (K:=ZMod pn) A c stable π onto (cyclic_half pn odd) non s (H+D+4)
    (by positivity) (by linarith only [hs.2.2]) mass
  obtain ⟨z,approx⟩:=all 1
  exact ⟨S,z,by convert approx using 1;ring⟩

#print axioms real_tube
end Green33PolynomialCurvature
