import Green33ShiftedDilationResidues
import Green33PairedSurplusEnergy
import Green33FifthCostCutoff
import Green33DilatedShiftBudget

/-! Finite fifth-power obstruction for a centered reflected basis. -/
namespace Green33FifthDeficit
open Finset Green33Multiplicity Green33ReflectionRigidity Green33DilatedProfile Green33BipartiteEnergy
open scoped Classical Pointwise
variable {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem regular_fifth_bound (D : Finset G) (stable : reflectedPart D 0=D) (full : D+D=univ)
    (even : 2∣D.card) (bij : Function.Bijective (fun y:G=>y+y))
    (size : D.card^2=2*Fintype.card G+2)
    (phase : (D.card:ZMod 5)=2) (order : (Fintype.card G:ZMod 5)=1)
    (reg : D.card%3≠1) : D.card≤1000000 := by
  obtain ⟨s,ne,_,prof⟩ := paired_surplus D stable full even bij.1 size
  let r:=2*D.card%3
  have low:r≤1:=by dsimp [r];omega
  have nz:s+s≠0:=fun h=>ne (bij.1 (h.trans (zero_add (0:G)).symm))
  have fiber (z:G):(univ.filter (fun y:G=>y+y=z)).card≤1:=
    card_le_one.mpr (fun _ ha _ hb=>bij.1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  let f:=dilated D
  let B:=doubled (doubled D)
  let g:=mixed D B
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  let N:ℝ:=(univ.filter (fun z=>f z=r+3)).card
  let P:ℝ:=upperPairs f r (s+s)
  let O:ℝ:=(univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card
  let E:ℝ:=(univ.filter (fun z=>g z%5≠(3+f (z-s)+f (z+s))%5)).card
  have k0:0≤k:=Nat.cast_nonneg _
  have bc:B.card=D.card:=by simp only [B,doubled,card_image_of_injective _ bij.1]
  have massN:(∑ z,g z)=D.card^2:=by simpa only [g,bc,pow_two] using mixed_mass D B
  have mass:(∑ z,(g z:ℝ))=k^2:=by dsimp only [k];exact_mod_cast massN
  have energyN: (∑ z,(g z)^2)≤2*D.card^2+(D.card+4)*D.card:=by
    simpa only [g,bc] using test_energy D B s stable prof
  have energy:(∑ z,(g z:ℝ)^2)≤2*k^2+(k+4)*k:=by dsimp only [k];exact_mod_cast energyN
  have c:=regular_certificate D 0 stable full 2 1 size.le fiber r low rfl
  have H0:O≤55*k+4:=by dsimp only at c;convert c.1 using 1 <;> norm_num <;> ring
  have H1:|k^2-r*Q-3*N|≤55*k+4:=by dsimp only at c;convert c.2.1 using 1 <;> norm_num <;> ring
  have p:=upper_difference_budget D 0 (s+s) stable full 2 1 size.le fiber r low rfl
  dsimp only at p
  rw [if_neg nz,sub_zero] at p
  have H2:|9*P-(2-(r:ℝ))^2*Q|≤39*(55*k+4)+8:=by convert p using 1 <;> norm_num <;> ring
  have H3:E≤4*k:=by
    dsimp only [E,k,g,B,f]
    have h:=two_shift_residues D s bij phase order prof
    dsimp only at h
    exact_mod_cast h
  have H4:(∑ z,charge r (g z)) ≤ if r=0 then k^2 else -2*k^2+4*k:=by
    by_cases zero:r=0
    · simp only [charge,if_pos zero,mass,le_refl]
    · simp only [charge,if_neg zero,sum_sub_distrib,←mul_sum,mass]
      linarith only [energy]
  have result:=fifth_cutoff r low k Q N P O E _ k0 (by dsimp only [k,Q];exact_mod_cast size)
    (by linarith only [H1,k0]) (by linarith only [H2,k0]) (by linarith only [H0,k0])
    (by linarith only [H3,k0]) (aggregate_cost f g s r low) H4
  dsimp only [k] at result
  exact_mod_cast result

#print axioms regular_fifth_bound
end Green33FifthDeficit
