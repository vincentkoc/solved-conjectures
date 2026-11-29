import Green33TraceSquareObstruction

/-! A growing deficit for a simultaneous order-four quotient and an
odd quotient of order three modulo four. -/
namespace Green33TraceParity
open Finset Green33CoreSpectrum Green33ReflectionRigidity Green33TwelveGap
open scoped Pointwise
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

private theorem scale_floor (s v B:ℝ) (sn:0 ≤ s) (vn:0 ≤ v) (bn:0 ≤ B) (small:B < s)
    (close:|v^2-s^2| ≤ B+Real.sqrt B) : s-2 ≤ v := by
  by_contra! less
  have low:= (abs_le.mp close).1
  have sr:=Real.sq_sqrt bn
  have rt:2*Real.sqrt B ≤ B+1 := by nlinarith only [sq_nonneg (Real.sqrt B-1),sr]
  have prod:=mul_pos (show 0 < s-2-v by linarith only [less])
    (show 0 < s-2+v by linarith only [less,vn])
  nlinarith only [prod,low,small,rt,less,vn]

/-- The leading coefficient is the reciprocal of the number of nontrivial
characters in the odd quotient. A missing sum contributes four to the cost. -/
theorem mixed_quotients (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z)
    {d:ℕ} (size:Fintype.card K=4*d+3) (h:G→+ZMod 4) (four:Function.Surjective h) :
    Real.sqrt A.card/(4*(d:ℝ)+2)-Real.sqrt (Real.sqrt A.card)/2-6 ≤
      (A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card := by
  let B:ℝ:=(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4
  let D:ℝ:=4*d+2
  let s:=Real.sqrt A.card
  have dn:2 ≤ D:=by dsimp [D];linarith only [Nat.cast_nonneg (α:=ℝ) d]
  have pos:0 < D:=by linarith
  have sn:0 ≤ s:=Real.sqrt_nonneg _
  have sq:s^2=A.card:=Real.sq_sqrt (Nat.cast_nonneg _)
  have mass:=error_norm A c stable
  have bn:0 ≤ B:=(sum_nonneg (fun _ _=>abs_nonneg _)).trans mass
  have div:s/D ≤ s := (div_le_iff₀ pos).mpr (by nlinarith only [mul_nonneg sn (by linarith only [dn] : 0 ≤ D-1)])
  change s/D-Real.sqrt s/2-6 ≤ (A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card
  suffices core:s/D ≤ B+Real.sqrt s/2+2 by dsimp only [B] at core;linarith
  rcases square_window A c stable h four (B:=B) mass with odd|⟨z,window⟩
  · nlinarith only [sq,sq_nonneg (s-1),odd,bn,div,Real.sqrt_nonneg s]
  by_cases sm:B < s
  · let v:=z.natAbs
    have vs:(v:ℝ)^2=(z:ℝ)^2 := by simp [v,Nat.cast_natAbs,Int.cast_abs,sq_abs]
    have close:|(v:ℝ)^2-s^2| ≤ B+Real.sqrt B := by rwa [vs,sq]
    have floor:=scale_floor s v B sn (Nat.cast_nonneg _) bn sm close
    have cut:=distance_to_size A c stable π onto half size v
    change 2*(v:ℝ) ≤ D*(B+|(A.card:ℝ)-(v:ℝ)^2|+2) at cut
    rw [abs_sub_comm,vs] at cut
    have up:=mul_le_mul_of_nonneg_left (show B+|(z:ℝ)^2-A.card|+2 ≤ 2*B+Real.sqrt s+2 by
      linarith only [window,Real.sqrt_le_sqrt sm.le]) pos.le
    apply (div_le_iff₀ pos).mpr
    nlinarith only [dn,floor,cut.trans up]
  · linarith only [le_of_not_gt sm,div,Real.sqrt_nonneg s]

#print axioms mixed_quotients
end Green33TraceParity
