import Green33ApproximatePronic
import Green33ApproximateSquare

/-! Integer squares avoid every large pronic number by a distance of
order its square root. Apply this to the two quotient tests. -/
namespace Green33TwelveGap
open Finset Green33ReflectionRigidity Green33CoreSpectrum
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem natural_pronic (u:ℤ):∃ w:ℕ,(u:ℝ)^2+u=(w:ℝ)^2+w := by
  by_cases non:0≤u
  · refine ⟨u.toNat,?_⟩
    have eq:((u.toNat:ℕ):ℝ)=u := by exact_mod_cast Int.toNat_of_nonneg non
    rw [eq]
  · refine ⟨(-u-1).toNat,?_⟩
    have eq:(((-u-1).toNat:ℕ):ℝ)= -(u:ℝ)-1 := by exact_mod_cast Int.toNat_of_nonneg (show 0≤ -u-1 by omega)
    rw [eq];ring

/-- The distance from w(w+1) to any integral square is at least w. -/
theorem square_distance (w:ℕ) (v:ℤ) : (w:ℝ)≤|(v:ℝ)^2-((w:ℝ)^2+w)| := by
  have sq:((v.natAbs:ℕ):ℝ)^2=(v:ℝ)^2 := by
    simpa using congrArg (Int.cast:ℤ→ℝ) (Int.natAbs_pow_two v)
  by_cases le:v.natAbs≤w
  · have small:((v.natAbs:ℕ):ℝ)^2≤(w:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
    linarith only [sq,small,neg_abs_le ((v:ℝ)^2-((w:ℝ)^2+w))]
  · have large:(w+1:ℝ)^2≤((v.natAbs:ℕ):ℝ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left (show w+1≤v.natAbs by omega) 2
    linarith only [sq,large,le_abs_self ((v:ℝ)^2-((w:ℝ)^2+w))]

/-- The two quotients force either a large parity error or a small pronic
index w. The hypotheses allow A+A to have holes. -/
theorem simultaneous (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (f:G→+ZMod 3) (sur3:Function.Surjective f) (h:G→+ZMod 4) (sur4:Function.Surjective h)
    {B:ℝ} (bound:(∑ s:G,|signedError A c s|)≤B) :
    2*(A.card:ℝ)≤B ∨ ∃ w:ℕ,(w:ℝ)≤2*B+Real.sqrt B ∧ |(w:ℝ)^2+w-A.card|≤B := by
  obtain (large|⟨v,sq⟩):=square_window A c stable h sur4 bound
  · exact Or.inl large
  obtain ⟨u,close⟩:=pronic_window A c stable f sur3
  obtain ⟨w,rel⟩:=natural_pronic u
  rw [rel] at close
  have fit:=close.trans bound
  have sep:=square_distance w v
  refine Or.inr ⟨w,?_,fit⟩
  have cmp:=abs_sub_le ((v:ℝ)^2) (A.card:ℝ) ((w:ℝ)^2+w)
  rw [abs_sub_comm (A.card:ℝ) ((w:ℝ)^2+w)] at cmp
  linarith only [sep,cmp,sq,fit]

/-- A size k passing both quotient tests incurs signed error at least
(√k−√√k−1)/2. -/
theorem trace_lower (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (f:G→+ZMod 3) (sur3:Function.Surjective f) (h:G→+ZMod 4) (sur4:Function.Surjective h)
    {B:ℝ} (bound:(∑ s:G,|signedError A c s|)≤B) :
    Real.sqrt A.card-Real.sqrt (Real.sqrt A.card)-1≤2*B := by
  let k:ℝ:=A.card
  let s:=Real.sqrt k
  have kn:0≤k:=Nat.cast_nonneg _
  have sn:0≤s:=Real.sqrt_nonneg _
  have ss:s^2=k:=Real.sq_sqrt kn
  have rn:0≤Real.sqrt s:=Real.sqrt_nonneg _
  change s-Real.sqrt s-1≤2*B
  rcases simultaneous A c stable f sur3 h sur4 bound with large|⟨w,ws,fit⟩
  · change 2*k≤B at large
    nlinarith only [large,kn,ss,sq_nonneg (s-1),rn]
  by_cases high:s≤B
  · linarith only [high,sn,rn]
  have small:B<s:=lt_of_not_ge high
  have bw:Real.sqrt B≤Real.sqrt s:=Real.sqrt_le_sqrt small.le
  have plus:s≤w+1 := by
    by_contra! far
    have wn:0≤(w:ℝ):=Nat.cast_nonneg _
    have pos:0<s+(w:ℝ) := by linarith only [far,wn]
    have diff:=mul_pos (show 0<s-((w:ℝ)+1) by linarith only [far]) pos
    change |(w:ℝ)^2+w-k|≤B at fit
    nlinarith only [diff,ss,small,(abs_le.mp fit).1]
  linarith only [plus,ws,bw]

#print axioms square_distance
#print axioms simultaneous
#print axioms trace_lower
end Green33TwelveGap
