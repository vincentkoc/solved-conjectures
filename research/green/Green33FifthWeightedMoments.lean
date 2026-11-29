import Green33FifthWeightedTransfer
import Green33OppositeTestEnergy

/-! The output histogram and all its upper-level correlations have
the accuracy required by the finite certificates. -/
namespace Green33CrossDilation
open Finset Green33DilatedProfile Green33FifthDeficit Green33BipartiteEnergy
open Green33Multiplicity Green33ReflectionRigidity
open scoped Pointwise Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem fifth_weighted_moments (D:Finset G) (s:G) (e r:ℕ) (low:r≤1)
    (st:reflectedPart D 0=D) (full:D+D=univ) (bij:Function.Bijective (twice:G→G))
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+e else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0))
    (big:10^30≤D.card) (lo:2*Fintype.card G+2≤D.card^2) (hi:D.card^2≤2*Fintype.card G+3)
    (cap:∀ z,10^10*(dilated D z:ℝ)≤D.card)
    (err:(∑ z:G,((dilated D z:ℝ)-r-3*indicator (dilated D) r z)^2)≤280*(D.card:ℝ)):
    let g:=mixed D (doubled (doubled D))
    let Q:ℝ:=Fintype.card G
    |(∑ z:G,(g z:ℝ))-2*Q|≤Q/1000000 ∧
      (∑ z:G,(g z:ℝ)^2)≤6*Q+Q/1000000 ∧
      (∀ v:G,|weightedBit (dilated D) g r v-2*density r*Q|≤Q/1000000) := by
  let g:=mixed D (doubled (doubled D))
  let f:=dilated D
  let k:ℝ:=D.card
  let Q:ℝ:=Fintype.card G
  have hk:10^30≤k:=by dsimp only [k];exact_mod_cast big
  have kp:0≤k:=by linarith
  have large:=mul_nonneg kp (sub_nonneg.mpr hk)
  have roof:k^2≤2*Q+3:=by dsimp only [k,Q];exact_mod_cast hi
  have floor:2*Q+2≤k^2:=by dsimp only [k,Q];exact_mod_cast lo
  have dc (A:Finset G):(doubled A).card=A.card:=card_image_of_injective _ bij.1
  have m:=mixed_mass D (doubled (doubled D))
  rw [dc,dc,←pow_two] at m
  have mass:(∑ z:G,(g z:ℝ))=k^2:=by dsimp only [g,k];exact_mod_cast m
  have t:=opposite_test_energy D (doubled (doubled D)) s e st prof
  rw [dc,dc] at t
  have er:(∑ z:G,(g z:ℝ)^2)≤2*k^2+(k+4)*k:=by dsimp only [g,k];exact_mod_cast t
  have energy:(∑ z:G,(g z:ℝ)^2)≤3*k^2+4*k:=by linarith only [er]
  change |(∑ z:G,(g z:ℝ))-2*Q|≤Q/1000000 ∧ (∑ z:G,(g z:ℝ)^2)≤6*Q+Q/1000000 ∧ _
  rw [mass]
  refine ⟨abs_le.mpr ⟨by linarith only [floor,roof,large,hk],by linarith only [floor,roof,large,hk]⟩,
    by linarith only [energy,large,roof,hk],?_⟩
  intro v
  obtain ⟨u,_,top⟩:=exists_max_image univ f univ_nonempty
  have b:=second_fourth_cross D (-v) st full bij 3 (f u) hi (fun z=>top z (mem_univ _))
  let Z:ℝ:=∑ z:G,(g z:ℝ)*f (z+v)
  have re:Z=(∑ z:G,(g (z+ -v):ℝ)*f z):=by
    simpa only [Z,add_neg_cancel_right] using translated (fun z=>(g (z+ -v):ℝ)*f z) v
  have corr:|Z-2*k^2|≤(f u:ℝ)*(2*k+7):=by
    rw [re];convert b using 1 <;> push_cast <;> dsimp only [k] <;> ring
  have y:=weighted_transfer f g r v (10^10) (by norm_num)
  rw [mass] at y
  have young:2*10^10*|Z-r*k^2-3*weightedBit f g r v|≤3*k^2+4*k+(10^10)^2*(280*k):=
    y.trans (add_le_add energy (mul_le_mul_of_nonneg_left err (by positivity)))
  exact weighted_accuracy k Q _ Z _ r low hk floor roof (cap u) corr young

#print axioms fifth_weighted_moments
end Green33CrossDilation
