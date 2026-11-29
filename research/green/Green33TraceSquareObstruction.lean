import Green33OddTraceParity
import Green33EvenCenteredTrace
import Green33ApproximateSquare

/-! Test a reflected two-basis against every integer square using a
quotient whose order equals three modulo four. -/
namespace Green33TraceParity
open Finset Green33CoreSpectrum Green33ReflectionRigidity Green33TwelveGap
open scoped Pointwise
variable {G K:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- For every integer scale v the signed error, plus the distance from
the actual size to v², pays for the parity of the odd-quotient trace. -/
theorem distance_to_size (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (π:G→+K) (onto:Function.Surjective π) (half:∀ z:K,∃ u,u+u=z)
    {d:ℕ} (size:Fintype.card K=4*d+3) (v:ℕ) :
    2*(v:ℝ)≤(4*(d:ℝ)+2)*((A.card:ℝ)^2-2*Fintype.card G+
      4*(univ\(A+A)).card+4+|(A.card:ℝ)-(v:ℝ)^2|+2) := by
  classical
  obtain ⟨w,center⟩:=half (π c)
  obtain ⟨t,tr⟩:=trace_even A c stable π w center half size
  let F:=doublePerm half
  let x (j:Freq K):ℝ:=(coeff A π w j.val).re
  let B:ℝ:=(A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card+4
  have bn:0≤B:=(sum_nonneg (fun _ _=>abs_nonneg _)).trans (error_norm A c stable)
  have err (j:Freq K):|x j^2+x (F j)-(v:ℝ)^2|≤B+|(A.card:ℝ)-(v:ℝ)^2| := by
    have law:=centered_law A c stable π onto w center j.val j.property
    change |x j^2+x (F j)-A.card|≤B at law
    rw [show x j^2+x (F j)-(v:ℝ)^2=(x j^2+x (F j)-A.card)+((A.card:ℝ)-(v:ℝ)^2) by ring]
    exact (abs_add_le ..).trans (add_le_add law le_rfl)
  have cards:Fintype.card (Freq K)=4*d+2 := by
    change Fintype.card {χ:AddChar K ℂ // χ≠0}=_
    rw [Fintype.card_subtype_compl,AddChar.card_eq,size]
    have one:Fintype.card {χ:AddChar K ℂ // χ=0}=1 := by simp
    rw [one]
    omega
  have : Nonempty (Freq K):=Fintype.card_pos_iff.mp (by omega)
  have cut:=integral_scale F x v _ (add_nonneg bn (abs_nonneg _)) cards t tr err
  rw [cards] at cut
  push_cast at cut
  exact cut

#print axioms distance_to_size
end Green33TraceParity
