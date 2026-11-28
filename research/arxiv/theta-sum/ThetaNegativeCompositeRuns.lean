import ThetaNegativeRunScales
import ThetaCompositeFactorThreshold

/-! Long runs of consecutive odd composite denominators with uniformly negative theta sums. -/
namespace Arxiv.«2501.03234».ThetaNegativeCompositeRuns
open Filter Finset Real ThetaNegativeRunCRT ThetaNegativeRunBudget ThetaNegativeRunScales
open scoped Topology
noncomputable section

/-- Each short interval contains a block of strongly negative consecutive odd arguments. -/
theorem original {θ c : ℝ} (hθ : 0<θ) (ht : θ≤1) (hc : 0<c) (hc' : c<θ*log 2/2)
    (A : ℝ) (hA : 0≤A) : ∀ᶠ X : ℕ in atTop,
    ∃ n : ℕ,X<n ∧ Odd n ∧ (n+2*length c X:ℕ)≤(X:ℝ)+(X:ℝ)^θ ∧
    ∀ i<length c X,¬(n+2*i).Prime ∧ (S (n+2*i):ℝ)/(n+2*i:ℕ)≤ -A*(1+log (n+2*i:ℕ))^2 := by
  obtain ⟨P,hP,K,U,b,hK,hU,hb,hcost,hd⟩ := choose_parameters hc hc'
  obtain ⟨D,_,B⟩ := bounds hc hK hU hb P
  filter_upwards [B,gain hP hA hd,fit hc hcost hθ,T_top.eventually_ge_atTop (2/K),eventually_ge_atTop 2] with X hB hG hfit hKX hx
  let r := length c X
  let k := digits K X
  let Y := ceiling D X
  obtain ⟨n,hn,hupper,ho,fac⟩ := allocate hP hB.1 X
  have hw := hfit Y (r*k) hB.2.1 hB.2.2
  have hn' : n≤X+2*Y^(r*k) := hupper
  have hbound : ((n+2*r:ℕ):ℝ)≤(X:ℝ)+(X:ℝ)^θ := by
    exact (show ((n+2*r:ℕ):ℝ)≤(X:ℝ)+(2*Y^(r*k)+2*r:ℕ) by exact_mod_cast (by omega : n+2*r≤X+(2*Y^(r*k)+2*r))).trans (add_le_add_right hw _)
  refine ⟨n,hn,ho,hbound,?_⟩
  intro i hi
  obtain ⟨s,hs,hs'⟩ := fac i hi
  have hm : 1<n+2*i := by omega
  have hmo : Odd (n+2*i) := by obtain ⟨v,hv⟩ := ho;exact ⟨v+i,by omega⟩
  have hsmall : n+2*i≤2*X := by
    have hp := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤X by omega) : (1:ℝ)≤X) ht
    rw [rpow_one] at hp
    have hir : n+2*i≤n+2*r := by change i<r at hi;omega
    have H := (show ((n+2*i:ℕ):ℝ)≤((n+2*r:ℕ):ℝ) by exact_mod_cast hir).trans (hbound.trans (add_le_add_right hp _))
    exact_mod_cast (by linarith only [H] : ((n+2*i:ℕ):ℝ)≤2*(X:ℝ))
  have hk : 2≤k := by
    have h := (div_le_iff₀ hK).mp hKX
    have he : K*T X≤(k:ℝ) := Nat.le_ceil _
    exact_mod_cast (by linarith only [h,he] : (2:ℝ)≤k)
  refine ⟨?_,ThetaCompositeFactorThreshold.negative hm hmo (by omega : 2≤P) s hs' hA (hs ▸ hG _ hm hsmall)⟩
  intro hp
  have hh : s⊆{n+2*i} := by
    intro p h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq (hs' p h).1 hp).mp (hs' p h).2.1)
  have hle := card_le_card hh
  rw [card_singleton,hs] at hle;omega

#print axioms original
end
end Arxiv.«2501.03234».ThetaNegativeCompositeRuns
