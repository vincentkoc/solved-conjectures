import Green33ActualDilationWeights
import Green33DistinctAffineChains
import Green33ArbitraryDoublingVariance
import Green33SquareBudgetSeparation

/-! The singular residue class costs at least a square-root deficit in
all finite abelian groups, uniformly in the two- and three-torsion. -/
namespace Green33QuadraticDeficit
open Finset Green33DilatedProfile Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TernaryDeficit Green33TorsionDeficit
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem reflected_quadratic_deficit (D:Finset G) (c:G) (st:reflectedPart D c=D) (full:D+D=univ)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) (phase:D.card%3=1):
    D.card≤10^10*(H+6)^2 :=by
  by_contra! more
  by_cases ternary:∀ x:G,x+x+x=0
  · have onto:Function.Surjective (fun x:G=>x+x):=by
      intro x;exact ⟨-x,by simpa only [neg_neg] using eq_neg_of_add_eq_zero_left (ternary (-x))⟩
    obtain ⟨A,card,center,af⟩:=centered_translate D c st full onto
    have small:=reflected_ternary_gap A center af ternary H (card ▸ bd)
    rw [card] at small;omega
  push Not at ternary
  obtain ⟨u,nonzero⟩:=ternary
  let k:ℝ:=D.card
  let d:ℝ:=(H:ℝ)+6
  let T:ℝ:=(twoTorsion G).card
  let f (z:G):ℝ:=dilated D z
  let a (z:G):=|f z-2|
  let A:=∑ z:G,a z
  let E:=∑ z:G,(a z)^2
  let W:=∑ z:G,a z*f z
  have dn:1≤d:=by dsimp [d];linarith only [Nat.cast_nonneg (α:=ℝ) H]
  have large:10^10*d^2≤k:=by dsimp only [k,d];exact_mod_cast more.le
  have sq:d≤d^2:=by nlinarith only [dn,sq_nonneg (d-1)]
  have kp:2≤k:=by linarith only [large,sq,dn]
  have kval:0<k:=by linarith
  have ht:T≤d^2:=by
    have b:=reflected_budget D c st full H bd
    dsimp only [T,d];exact_mod_cast (show (twoTorsion G).card≤(H+6)^2 by nlinarith only [b,Nat.zero_le H,Nat.zero_le (H^2)])
  have en:0≤E:=sum_nonneg (fun z _=>sq_nonneg _)
  have an:0≤A:=sum_nonneg (fun z _=>abs_nonneg _)
  have d0:0≤d:=by linarith
  have mass:A≤5*k*d:=by
    have m:=spike_variation D c st full H (by simpa using bd) phase
    change A≤H+4*k*d at m
    have hd:(H:ℝ)≤d:=by dsimp only [d];linarith
    nlinarith only [m,hd,mul_le_mul_of_nonneg_right kp d0,d0]
  have early:64*(H+6)≤D.card:=by
    have r:64*d≤k:=by linarith only [dn,sq,large]
    dsimp only [k,d] at r;exact_mod_cast r
  have peak (z:G):(distinctInputs D (doubled D) z:ℝ)≤(31/32)*k:=by
    have h:=unique_peak_gap D c z u nonzero st full H bd early
    dsimp only [k];linarith only [h]
  have cap (z:G):a z≤k:=by
    have h:f z≤k:=by dsimp only [f,k];exact_mod_cast dilated_le_card D z
    have nn:0≤f z:=Nat.cast_nonneg _
    exact abs_le.mpr ⟨by linarith only [kp,nn],by linarith only [h]⟩
  have vv:=variance_floor D c st full H bd
  change (k-2)^2-2*((T+1)*(H+4)+T*k)≤∑ z:G,(f z-2)^2 at vv
  have energy:k^2-10*k*d^2≤E:=by
    change _≤∑ z:G,|f z-2|^2
    simp only [sq_abs]
    have tk:=mul_le_mul_of_nonneg_right ht kval.le
    have h0:0≤(H:ℝ)+4:=by positivity
    have hc:(H:ℝ)+4≤k:=by dsimp only [d] at large sq dn;linarith only [large,sq,dn]
    have th:=mul_le_mul (show T+1≤2*d^2 by linarith only [ht,sq,dn]) hc h0 (by positivity)
    have kd:=mul_le_mul_of_nonneg_left (show 1≤d^2 by linarith only [sq,dn]) kval.le
    nlinarith only [vv,tk,th,kd]
  have charge:E-2*A≤W:=by
    have each (z:G):(a z)^2-2*a z≤a z*f z:=by
      have nn:0≤f z:=Nat.cast_nonneg _
      rcases le_total 2 (f z) with p|p
      · dsimp only [a];rw [abs_of_nonneg (sub_nonneg.mpr p)];nlinarith only [p]
      · dsimp only [a];rw [abs_of_nonpos (sub_nonpos.mpr p)]
        nlinarith only [mul_nonneg nn (sub_nonneg.mpr p)]
    simpa only [E,A,W,sum_sub_distrib,←mul_sum] using sum_le_sum (s:=univ) (fun z _=>each z)
  have inc:=weighted_charge D c st full H bd a (fun z=>abs_nonneg _) ((31/32)*k) k
    (by positivity) kval.le cap peak
  change W^2≤(k+2*T+H+4)*((31/32)*k*E+2*A^2+k*A*(H+4)) at inc
  have hsmall:(H:ℝ)+4≤d:=by dsimp only [d];linarith
  have better:W^2≤(k+3*d^2)*((31/32)*k*E+2*A^2+d*k*A):=by
    apply inc.trans
    apply mul_le_mul (by linarith only [ht,hsmall,sq])
    · have save:=mul_le_mul_of_nonneg_left hsmall (mul_nonneg kval.le an)
      linarith only [save]
    · positivity
    · positivity
  exact square_budget_impossible k d A E W dn kval large an mass energy charge better

/-- No rank bound or restriction on the exponent of the ambient group. -/
theorem ordinary_abelian_quadratic_deficit :
    ∃ K:ℕ,∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (D:Finset G),
      K≤D.card → D+D=univ → D.card%3=1 →
      D.card≤10^10*(D.card^2-2*Fintype.card G+6)^2 :=by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨K,?_⟩
  intro G _ _ _ D big full ph
  let H:=D.card^2-2*Fintype.card G
  have bd:D.card^2≤2*Fintype.card G+H:=by dsimp only [H];omega
  by_cases late:4*H+1≤D.card
  · obtain ⟨c,st⟩:=reflect H G D (by omega) full bd
    exact reflected_quadratic_deficit D c st full H bd ph
  · change D.card≤10^10*(H+6)^2
    nlinarith only [not_le.mp late,Nat.zero_le H,Nat.zero_le (H^2)]

#print axioms reflected_quadratic_deficit
#print axioms ordinary_abelian_quadratic_deficit
end Green33QuadraticDeficit
