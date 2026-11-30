import Green39FixedOrderExpansion
import Green39RepeatedExpansionUpper
import Green39PrimeAffineThreshold

/-! # Joint probability for the unrestricted lower bound and all-order upper bound -/

open Real Filter Topology Finset Green39ManySetCoverCatalogue Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39UniformListProfile

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def regular (h k : ℕ) (d b : ℝ) (A : Finset G) : Prop :=
  ¬smallMany k h ⌊d*k*log k⌋₊ A ∧ ∃ T U : Finset G,A+T=univ ∧ k≤U.card ∧
    ∀ r : ℕ,(T+r • U).card ≤ ⌈b*k*log k⌉₊+(r+3)*k

theorem rate (h : ℕ) (hp : 0<h) {d a b : ℝ} (dp : 0<d) (du : d<1-1/((h:ℝ)+1))
    (one : 1<a) (ab : a<b) :
    ∀ᶠ k : ℕ in atTop,∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      (Fintype.card G).sqrt=k → chance (fun A : Finset G => ¬regular h k d b A) k ≤
        2/(k:ℝ)+4*exp (-(a-1)*log k) := by
  filter_upwards [Green39FixedOrderExpansion.uniform_rate h hp dp du,Green39RepeatedExpansionUpper.upper_rate one ab]
    with k lower upper
  intro G _ _ dec eq
  have same : dec = (fun x y : G => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst dec
  obtain ⟨T,U,ku,sz,miss⟩ := upper G eq
  have sub : chance (fun A : Finset G => ¬regular h k d b A) k ≤
      chance (fun A => smallMany k h ⌊d*k*log k⌋₊ A ∨ A+T≠univ) k := by
    apply Green39TypicalDifferenceSet.chance_mono
    intro A bad
    by_contra! ok
    exact bad ⟨ok.1,T,U,ok.2,ku,sz⟩
  exact sub.trans ((Green39SharpAffineHoles.chance_or ..).trans (add_le_add (lower G eq) miss))

theorem parameters {ε η : ℝ} (ep : 0<ε) (small : ε<1) (positive : 0<η) :
    ∃ h : ℕ, 0<h ∧ ∀ᶠ k : ℕ in atTop, 3≤k ∧ (h+8:ℝ)≤(ε/4)*log k ∧
      ∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G], (Fintype.card G).sqrt=k →
        chance (fun A : Finset G => ¬regular h k (1-ε/4) (1+ε/2) A) k < η := by
  obtain ⟨h,lar⟩ := exists_nat_gt (4/ε)
  have rp : 0<4/ε := by positivity
  have hp : 0<h := by exact_mod_cast rp.trans lar
  have gap : 1/((h:ℝ)+1)<ε/4 := by
    have prod := (div_lt_iff₀ ep).mp lar
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [prod,ep]
  have r := rate h hp (d:=1-ε/4) (a:=1+ε/4) (b:=1+ε/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have inv : Tendsto (fun k : ℕ => 2/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have tail : Tendsto (fun k : ℕ => exp (-((1+ε/4)-1)*log k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (top.const_mul_atTop_of_neg (by linarith))
  have total : Tendsto (fun k : ℕ => 2/(k:ℝ)+4*exp (-((1+ε/4)-1)*log k)) atTop (𝓝 0) :=
    by simpa using inv.add (tail.const_mul 4)
  refine ⟨h,hp,?_⟩
  filter_upwards [r,total.eventually_lt_const positive,top.eventually_ge_atTop ((h+8)/(ε/4)),eventually_ge_atTop (3:ℕ)]
    with k prob less logbig three
  refine ⟨three,?_,fun G _ _ _ eq => (prob G eq).trans_lt less⟩
  simpa only [Function.comp_apply,mul_comm] using (div_le_iff₀ (by positivity : 0<ε/4)).mp logbig

#print axioms rate
#print axioms parameters

end Green39UniformListProfile
