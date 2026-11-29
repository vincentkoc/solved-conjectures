import Green33GapPrimeUnits
import Green33PrimeWitnessMasks
import Green33ExceptionalQuotientSigns

/-! Sign exceptions for one prime or two distinct primes dividing the
same finite abelian witness order. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum Green33AbelianDefect
open scoped Classical Topology

def badWitness (k:ℕ→ℕ) (H j N d:ℕ) (P:ℤ[X]) (n:ℕ):Prop:=
  ∃ q,witness H (k n) q ∧ (k n)^2+2=2*q+j ∧ N∣q ∧ ¬signHit N (k n) d (P.eval (n:ℤ))

theorem prime_sign_exceptions (H j:ℕ) (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (F:ℚ[X]) (fd:0<F.natDegree)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (d:ℕ) (dp:0<d) (P:ℤ[X]) (grid:∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*F.eval (n:ℚ))
    {p:ℕ} (pp:p.Prime) (high:primeCutoff d j<p) : Sparse (badWitness k H j p d P) := by
  have largeP:2<p:=(le_max_left ..).trans_lt high
  let pn:ℕ+:=⟨p,pp.pos⟩
  have odd:=pp.odd_of_ne_two largeP.ne'
  let K:=ZMod pn
  have card:Fintype.card K=p:=ZMod.card pn
  have rare:=exceptional_quotient_signs K (cyclic_half pn odd) (card ▸ odd) (card ▸ pp.one_lt)
    H k large F fd model (d:ℤ) P (by simpa only [Int.cast_natCast] using grid)
  obtain ⟨L,law⟩:=prime_masks pp odd H
  apply rare.eventually_mono
  filter_upwards [large.eventually_ge_atTop L] with n late hit
  obtain ⟨q,w,gap,div,bad⟩:=hit
  refine ⟨law (k n) late ⟨q,w,div⟩,?_,card ▸ bad⟩
  rw [card,Int.cast_natCast]
  have unit:=(ZMod.isUnit_iff_coprime (d*(2*k n+1)) p).mpr (gap_coprime dp high pp gap div)
  push_cast at unit;exact unit

theorem pair_sign_exceptions (H j:ℕ) (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (F:ℚ[X]) (fd:0<F.natDegree)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (d:ℕ) (dp:0<d) (P:ℤ[X]) (grid:∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*F.eval (n:ℚ))
    {p l:ℕ} (pp:p.Prime) (lp:l.Prime) (ph:primeCutoff d j<p) (lh:primeCutoff d j<l) (distinct:p≠l) :
    Sparse (badWitness k H j (p*l) d P) := by
  let pn:ℕ+:=⟨p,pp.pos⟩;let ln:ℕ+:=⟨l,lp.pos⟩
  have po:=pp.odd_of_ne_two ((le_max_left ..).trans_lt ph).ne'
  have lo:=lp.odd_of_ne_two ((le_max_left ..).trans_lt lh).ne'
  let K:=ZMod pn × ZMod ln
  have card:Fintype.card K=p*l:=by dsimp [K];rw [Fintype.card_prod,ZMod.card,ZMod.card];rfl
  have non:1<p*l:=pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ lp.pos)
  have rare:=exceptional_quotient_signs K (pair_half (cyclic_half pn po) (cyclic_half ln lo))
    (card ▸ po.mul lo) (card ▸ non) H k large F fd model (d:ℤ) P (by simpa only [Int.cast_natCast] using grid)
  obtain ⟨L,law⟩:=paired_masks pp lp po lo distinct H
  apply rare.eventually_mono
  filter_upwards [large.eventually_ge_atTop L] with n late hit
  obtain ⟨q,w,gap,div,bad⟩:=hit
  have pd:p∣q:=(dvd_mul_right p l).trans div
  have ld:l∣q:=(dvd_mul_left l p).trans div
  refine ⟨law (k n) q late w pd ld,?_,card ▸ bad⟩
  rw [card,Int.cast_natCast]
  have unit:=(ZMod.isUnit_iff_coprime (d*(2*k n+1)) (p*l)).mpr
    ((gap_coprime dp ph pp gap pd).mul_right (gap_coprime dp lh lp gap ld))
  push_cast at unit;exact unit

#print axioms prime_sign_exceptions
#print axioms pair_sign_exceptions
end Green33PolynomialRigidity
