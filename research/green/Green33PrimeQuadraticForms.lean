import Green33ParityRationalTrace
import Green33IntegralQuadraticReadout
import Green33PrimeSquareDistance
import Green33AbelianDefectCounts

/-! Integral quadratic forms forced by a prime quotient of order three modulo four. -/
namespace Green33RationalTrace
open Finset Green33CoreSpectrum Green33ReflectionRigidity Green33AbelianDefect Green33TraceParity
open scoped Pointwise
/-- For each fixed 3 mod 4 prime and bounded deficit, every large eligible size
lies on one of finitely many integral quadratic equations. The denominator
is even and nonzero, the numerator odd, and the error equals one modulo four. -/
theorem prime_quadratics (H p:ℕ) (prime:p.Prime) (cls:p%4=3) :
    ∃ L C:ℕ,∀ k:ℕ,L ≤ k → occursAt H p k →
      ∃ u z e:ℤ,u≠0 ∧ Even u ∧ |u| ≤ (p:ℤ)-1 ∧ Odd z ∧
        z^2=(k:ℤ)*u^2+e ∧ (∃ l:ℤ,e=4*l+1) ∧ |e| ≤ (C:ℤ) := by
  classical
  letI:NeZero p:=⟨prime.ne_zero⟩
  let J:=4*(p/4)+2
  let W:=J*(H+6)
  let pn:ℕ+:=⟨p,prime.pos⟩
  have odd:Odd p:=⟨2*(p/4)+1,by omega⟩
  let half:=cyclic_half pn odd
  obtain ⟨R,cut⟩:=reflection_cutoff H
  refine ⟨max R ((W+H+7)^2),W*(1+2*J),?_⟩
  intro k big ⟨q,⟨G,g,f,de,A,full,sz,ord,cap⟩,dv⟩
  obtain ⟨c,stable⟩:=cut G A (sz ▸ (le_max_left ..).trans big) full (by rwa [sz,ord])
  obtain ⟨π,onto⟩:=prime_quotient G prime (ord ▸ dv)
  obtain ⟨w,center⟩:=half (π c)
  have size:Fintype.card (ZMod pn)=4*(p/4)+3:=by rw [ZMod.card];change p=_;omega
  obtain ⟨t,tr⟩:=trace_even A c stable π w center half size
  let F:=doublePerm half
  let x (j:Freq (ZMod pn)):ℝ:=(coeff A π w j.val).re
  let s:=Real.sqrt (k:ℝ)
  have root:s^2=(k:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
  have high:(W:ℝ)+H+7 ≤ s:=by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast ((le_max_right ..).trans big : (W+H+7)^2 ≤ k)
  have law (i:Freq (ZMod pn)):|x i^2+x (F i)-s^2| ≤ (H:ℝ)+4 := by
    have b:=centered_law A c stable π onto w center i.val i.property
    simp only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] at b
    rw [sz,ord] at b
    rw [root]
    have mass:(k:ℝ)^2 ≤ 2*q+H:=by exact_mod_cast cap
    exact b.trans (by linarith only [mass])
  have cards:Fintype.card (Freq (ZMod pn))=J := by
    change Fintype.card {χ:AddChar (ZMod pn) ℂ // χ≠0}=_
    rw [Fintype.card_subtype_compl,AddChar.card_eq,size]
    have one:Fintype.card {χ:AddChar (ZMod pn) ℂ // χ=0}=1:=by simp
    dsimp [J];omega
  have : Nonempty (Freq (ZMod pn)):=Fintype.card_pos_iff.mp (by rw [cards];dsimp [J];omega)
  obtain ⟨u,z,ue,zo,mag,err⟩:=parity_readout F x s ((H:ℝ)+4) (by positivity) cards t tr
    (by linarith only [high,Nat.cast_nonneg (α:=ℝ) W]) law
  rw [cards] at mag err
  have wp:0 ≤ (W:ℝ):=Nat.cast_nonneg _
  have sp:0<s:=by linarith only [high,wp,Nat.cast_nonneg (α:=ℝ) H]
  have err':|(z:ℝ)-s*u| ≤ W/s := by
    apply err.trans
    dsimp [W];push_cast;apply (le_div_iff₀ sp).mpr;field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (show 0 ≤ (H:ℝ)+6 by positivity)]
  obtain ⟨non,e,eq,mod4,le⟩:=quadratic_readout root wp (show (W:ℝ)+1 ≤ s by linarith only [high,Nat.cast_nonneg (α:=ℝ) H])
    zo ue (show |(u:ℝ)| ≤ (J:ℝ) by exact_mod_cast mag) err'
  have idx:(J:ℤ)=(p:ℤ)-1:=by dsimp [J];push_cast;omega
  exact ⟨u,z,e,non,ue,mag.trans_eq idx,zo,eq,mod4,by exact_mod_cast le⟩
#print axioms prime_quadratics
end Green33RationalTrace
