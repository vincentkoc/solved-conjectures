import Green33MooreBitCounting
import Green33MooreRegularStatistics

/-! Contradiction in the eight dimension classes where the third- and
fifth-power coefficients are both regular. -/
namespace Green33TopOrders
open Finset Green33Multiplicity Green33ReflectionRigidity Green33DilatedProfile Green33CrossDilation
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem regular_fifth_excluded (D:Finset G) (st:reflectedPart D 0=D) (full:D+D=univ)
    (big:10^30≤D.card) (size:2*Fintype.card G=D.card^2+1) (three:D.card%3≠1) (five:D.card%5≠1)
    (two:Function.Bijective (twice:G→G))
    (prof:∀ z:G,reps D z+diagonalReps D z=if z=0 then D.card+1 else 2) : False := by
  let j:Fin 15:=⟨D.card%15,Nat.mod_lt _ (by decide)⟩
  let r:=2*j.val%3
  let f:=dilated D
  let g:=slopeCount D fourfold
  let Q:ℝ:=Fintype.card G
  let k:ℝ:=D.card
  let B:=badBits f g j r
  have use:regularTest j=true:=by simp only [regularTest,decide_eq_true_eq,j];omega
  have low:r≤1:=by dsimp only [r,j];omega
  have ph:2*D.card%3=r:=by dsimp only [r,j];omega
  have off (z:G) (nz:z≠0):reps D z≤2:=by have e:=prof z;rw [if_neg nz] at e;omega
  obtain ⟨away,N,S,V,M⟩:=exact_regular_statistics D st full two r low ph big size off
  have bd:B.card≤2*D.card+(univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:=few_bad_bits D two size prof
  have bad:(B.card:ℝ)≤72*k:=by
    have real: (B.card:ℝ)≤2*k+((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ):=by dsimp only [k];exact_mod_cast bd
    change ((univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card:ℝ)≤70*k at away
    linarith only [real,away]
  have hk:10^30≤k:=by dsimp only [k];exact_mod_cast big
  have vol:2*Q=k^2+1:=by dsimp only [Q,k];exact_mod_cast size
  have grow:=mul_nonneg (show 0≤k by linarith) (sub_nonneg.mpr hk)
  have qp:0<Q:=by dsimp only [Q];exact_mod_cast Fintype.card_pos
  apply test_contradiction j use Q _ _ _ _ _ qp N _ M V _ (summed_test j use r f g)
  · change (∑ z:G,(g z:ℝ))=k^2 at S
    rw [S,show k^2-2*Q= -1 by linarith only [vol]];norm_num;linarith only [grow,vol,hk]
  · change (B.card:ℝ)≤Q/1000000
    linarith only [grow,vol,bad,hk]

#print axioms regular_fifth_excluded
end Green33TopOrders
