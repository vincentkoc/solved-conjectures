import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! A uniform lower bound for finite systems of quadratic losses with converging coefficients. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaRefittedQuadraticRisk
variable {ι : Type*} [Fintype ι]

def loss (a : ℝ) (w b f : ι → ℝ) := a+∑ i,(w i*(f i)^2-2*b i*f i)

lemma minorant {W w B b f : ι → ℝ} {C a t : ℝ} (pos : ∀ i,0<W i-(1-t)*w i) :
    C-(1-t)*a-∑ i,(B i-(1-t)*b i)^2/(W i-(1-t)*w i) ≤
      loss C W B f-(1-t)*loss a w b f := by
  have one (i : ι) : -(B i-(1-t)*b i)^2/(W i-(1-t)*w i) ≤
      W i*(f i)^2-2*B i*f i-(1-t)*(w i*(f i)^2-2*b i*f i) := by
    apply (div_le_iff₀ (pos i)).mpr
    nlinarith only [sq_nonneg ((W i-(1-t)*w i)*f i-(B i-(1-t)*b i))]
  have bound := sum_le_sum (s:=(univ : Finset ι)) (fun i _ => one i)
  simp only [neg_div,sum_neg_distrib,sum_sub_distrib,←mul_sum] at bound
  simp only [loss,sum_sub_distrib]
  linarith only [bound]

theorem uniform {a : ℝ} {w b : ι → ℝ} (pos : ∀ i,0<w i)
    {A : ℕ → ℝ} {W B : ℕ → ι → ℝ}
    (hA : Tendsto A atTop (𝓝 a)) (hW : ∀ i,Tendsto (fun X => W X i) atTop (𝓝 (w i)))
    (hB : ∀ i,Tendsto (fun X => B X i) atTop (𝓝 (b i))) {c v : ℝ} (cv : c<v) :
    ∀ᶠ X : ℕ in atTop,∀ f : ι → ℝ,v≤loss a w b f → c<loss (A X) (W X) (B X) f := by
  let L := a-∑ i,(b i)^2/w i
  have cont : Continuous (fun t : ℝ => (1-t)*v+t*L) := by fun_prop
  have near := (cont.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have z : c<(1-(0:ℝ))*v+0*L := by simpa using cv
  have pick : ∀ᶠ t : ℝ in 𝓝[>] 0,c<(1-t)*v+t*L ∧ t<1 ∧ 0<t := by
    filter_upwards [near.eventually_const_lt z,((eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds),self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with t a b d
    exact ⟨a,b,d⟩
  obtain ⟨t,good,small,ht⟩ := pick.exists
  have weights (i : ι) : 0<w i-(1-t)*w i := by nlinarith only [mul_pos ht (pos i)]
  have wlim (i : ι) := (hW i).sub_const ((1-t)*w i)
  have blim (i : ι) := (hB i).sub_const ((1-t)*b i)
  have slim := tendsto_finsetSum univ (fun i _ => ((blim i).pow 2).div (wlim i) (weights i).ne')
  have lim := ((hA.sub_const ((1-t)*a)).sub slim).const_add ((1-t)*v)
  have ratio (i : ι) : (b i-(1-t)*b i)^2/(w i-(1-t)*w i)=t*((b i)^2/w i) := by
    field_simp [weights i |>.ne',(pos i).ne']
    ring
  have val : (1-t)*v+(a-(1-t)*a-∑ i,(b i-(1-t)*b i)^2/(w i-(1-t)*w i))=(1-t)*v+t*L := by
    simp only [ratio,←mul_sum,L];ring
  rw [val] at lim
  have positive : ∀ᶠ X : ℕ in atTop,∀ i,0<W X i-(1-t)*w i :=
    eventually_all.mpr fun i => (wlim i).eventually_const_lt (weights i)
  filter_upwards [lim.eventually_const_lt good,positive] with X bound hX
  intro f hf
  have m := minorant (B:=B X) (b:=b) (C:=A X) (a:=a) (f:=f) hX
  have h := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr small.le)
  change c<(1-t)*v+(A X-(1-t)*a-∑ i,(B X i-(1-t)*b i)^2/(W X i-(1-t)*w i)) at bound
  linarith only [h,bound,m]

end Arxiv.«2501.03234».ThetaRefittedQuadraticRisk
#print axioms Arxiv.«2501.03234».ThetaRefittedQuadraticRisk.uniform
