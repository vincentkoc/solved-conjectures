import Green33FifthAtomEstimates
import Green33FifthWeightedMoments
import Green33ShiftedPatternExceptions

/-! A two-surplus profile is impossible in every residue class with a
positive fifth-power certificate once the number of labels is sufficiently large. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile Green33FifthDeficit Green33BipartiteEnergy
open Green33Multiplicity Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem certified_class_excluded (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (bij:Function.Bijective (twice:G→G)) (big:10^30≤D.card)
    (size:D.card^2=2*Fintype.card G+2+D.card%2)
    (use:eligible (D.card%2) (D.card%15)=true) : False := by
  let k:=D.card
  let e:Fin 2:=⟨k%2,Nat.mod_lt _ (by decide)⟩
  let j:Fin 15:=⟨k%15,Nat.mod_lt _ (by decide)⟩
  let r:=2*j.val%3
  have phase:2*D.card%3=r:=by dsimp [r,j,k];omega
  have low:r≤1:=by
    have h:=use
    simp only [eligible,decide_eq_true_eq] at h
    exact h.1
  have lo:2*Fintype.card G+2≤D.card^2:=by omega
  have hi:D.card^2≤2*Fintype.card G+3:=by omega
  obtain ⟨s,nz,_,prof⟩:=paired_surplus_of_two_extras D st full bij.1 size
  have twice_ne:s+s≠0:=fun h=>nz (bij.1 (show twice s=twice 0 by simpa only [twice,add_zero] using h))
  let f:=dilated D
  let g:=mixed D (doubled (doubled D))
  let Q:ℝ:=Fintype.card G
  obtain ⟨maxF,err,off,mean,pairs⟩:=atom_estimates D st full bij.1 r low phase big lo hi
  obtain ⟨mass,energy,weighted⟩:=fifth_weighted_moments D s e r low st full bij prof big lo hi maxF err
  have bad:=exception_union f g e k r phase s
  have pred:=six_translate_budget D s e bij size prof
  change (univ.filter (fun z=>g z%5≠prediction k e (f (z-s)) (f z) (f (z+s))%5)).card≤6*k at pred
  have bnd:=bad.trans (Nat.add_le_add_right pred _)
  have real: (exceptionCount f g r e j s:ℝ)≤6*(k:ℝ)+3*((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ):=by exact_mod_cast bnd
  have hk:(10:ℝ)^30≤k:=by dsimp only [k];exact_mod_cast big
  have kp:0≤(k:ℝ):=by positivity
  have grow:=mul_nonneg kp (sub_nonneg.mpr hk)
  have roof:(k:ℝ)^2≤2*Q+3:=by dsimp only [k,Q];exact_mod_cast hi
  change ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤70*(k:ℝ) at off
  have sparse:(exceptionCount f g r e j s:ℝ)≤Q/1000000:=by linarith only [off,real,grow,roof,hk]
  have pos:0<Q:=by dsimp [Q];exact_mod_cast Fintype.card_pos
  exact certificate_impossible e j use Q _ _ _ _ _ _ _ _ _ pos mean (pairs s nz) (pairs (s+s) twice_ne)
    mass energy (weighted (-s)) (weighted 0) (weighted s) sparse (sum_certificate f g r e j s use)

#print axioms certified_class_excluded
end Green33CrossDilation
