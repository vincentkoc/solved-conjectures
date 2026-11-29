import Green33AsymmetricMoments
import Green33BipartiteTailCharge

/-! At every size, the centered moment applied at a maximum representation
fiber upgrades a small additive deficit to an exact reflection. -/
namespace Green33SquareOrder
open Finset Green33ReflectionRigidity Green33Multiplicity Green33TailEnergy
open Green33AsymmetricGap Green33BipartiteEnergy
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem finite_reflection (D:Finset G) (full:D+D=univ) (H:ℕ)
    (budget:D.card^2≤2*Fintype.card G+H) (large:5*H+10<2*D.card):
    ∃ c:G,reflectedPart D c=D:=by
  obtain ⟨c,hole⟩:=exists_reflection D full
  refine ⟨c,?_⟩
  by_contra bad
  let u:ℝ:=unpaired D c
  let k:ℝ:=D.card
  have un:1≤unpaired D c:=by
    apply card_pos.mpr
    exact sdiff_nonempty.mpr (fun sub=>bad (Subset.antisymm (filter_subset ..) sub))
  have pos:1≤u:=by dsimp only [u];exact_mod_cast un
  have bound:u≤(H:ℝ)+1:=by
    have h:unpaired D c≤H+1:=by change (D\reflectedPart D c).card≤H+1;omega
    dsimp only [u];exact_mod_cast h
  have bal:unpaired D c+reps D c=D.card:=missing_balance D c
  have br:u+(reps D c:ℝ)=k:=by dsimp only [u,k];exact_mod_cast bal
  have cap (t:G) (_:t≠0):diffReps D t≤D.card:=(finish_card D t).symm.le.trans (card_filter_le ..)
  have cost:=centered_cost D full c D.card cap
  have tailBound:=tail_charge D
  rw [full,card_univ] at tailBound
  have tailNat:tail D≤H+unpaired D c+2+(reps D c-2):=by omega
  have tailReal:(tail D:ℝ)≤(H:ℝ)+u+2+((reps D c-2:ℕ):ℝ):=by dsimp only [u];exact_mod_cast tailNat
  have fac:moment k-moment (reps D c)=u*(2*k-u-3):=by dsimp only [moment];rw [←br];ring
  change (u+k)*(moment k-moment (reps D c))≤u*(u+2*k+1)*((tail D:ℝ)-((reps D c-2:ℕ):ℝ)) at cost
  rw [fac] at cost
  have kn:0≤k:=Nat.cast_nonneg _
  have pay:=mul_le_mul_of_nonneg_left (show (tail D:ℝ)-((reps D c-2:ℕ):ℝ)≤(H:ℝ)+u+2 by linarith only [tailReal])
    (show 0≤u*(u+2*k+1) by positivity)
  have changeBound:=mul_le_mul_of_nonneg_right (show u+2*k+1≤2*(u+k) by linarith only [pos]) (show 0≤(H:ℝ)+u+2 by positivity)
  have once:(u+k)*(2*k-u-3)≤(u+2*k+1)*((H:ℝ)+u+2):=by
    apply le_of_mul_le_mul_left (a:=u) _ (by linarith only [pos])
    nlinarith only [cost,pay]
  have twice:2*k-u-3≤2*((H:ℝ)+u+2):=by
    apply le_of_mul_le_mul_left (a:=u+k) _ (by linarith only [pos,kn])
    nlinarith only [once,changeBound]
  have high:5*(H:ℝ)+10<2*k:=by dsimp only [k];exact_mod_cast large
  linarith only [twice,bound,high]

#print axioms finite_reflection
end Green33SquareOrder
