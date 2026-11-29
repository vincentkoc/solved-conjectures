import Green33CriticalFactorMirrors
import Green33SparseThresholdSeven

/-! A bounded mixed surplus at prime inner order forces global reflection
and exactly the parity slides killed by two, uniformly over late indices. -/
namespace Green33SparseReflection
open Finset Filter Green33TranslateOverlap Green33TotientObstruction Green33DifferenceMixing
open Green33ReflectedLayers Green33SingerBlockingLayers Green33ParitySlides
open scoped Classical Pointwise Topology

private theorem fixed_prime_axes (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) (e:ℕ) :
    ∀ᶠ i in atTop,(v i).val.Prime → (A i).card*(C i).card=(v i).val+e →
      (∃ s,reflected (A i) s ∧ reflected (C i) (s-1) ∧ reflected (split (A i) (C i)) (doubleHom (v i) s)) ∧
      ∀ h,slide (A i) (C i) h+slide (A i) (C i) h=univ ↔ h+h=0 := by
  have rate:=budget_rate v A C grow critical
  have saving:Tendsto (fun i=>(parityBudget (A i) (C i):ℝ)*(1+(e:ℝ)*(e+1))/(v i:ℝ)) atTop (𝓝 0):=by
    simpa only [div_mul_eq_mul_div,zero_mul] using rate.mul_const (1+(e:ℝ)*(e+1))
  filter_upwards [critical_prime_mirrors v A C grow full critical e,all_long_offsets v A C grow full critical (1+e*(e+1)),
    rate.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    critical_reflected_axes v A C grow full critical (fun _=>e) saving] with i mirrors late small axes
  intro prime size
  obtain ⟨s,u,ra,rc⟩:=mirrors prime e le_rfl size
  have pos:0<(v i:ℝ):=by positivity
  rw [div_lt_iff₀ pos] at small
  have less:2*parityBudget (A i) (C i)<(v i).val:=by
    exact_mod_cast (show 2*(parityBudget (A i) (C i):ℝ)<(v i:ℝ) from by linarith only [small])
  have aligned:1+u-s=0:=by
    by_contra non
    let _ : Fact (v i).val.Prime:=⟨prime⟩
    have ord:addOrderOf (1+u-s)=(v i).val:=addOrderOf_eq_prime_iff.mpr ⟨by simp,non⟩
    have big:=late (1+u-s) (by rwa [ord])
    have cap:=reflected_overlap_cost (A i) (C i) s u ra rc (full i) e size
    omega
  have same:u=s-1:=by rw [←sub_eq_zero.mp aligned];abel
  subst u
  exact ⟨⟨s,ra,rc,split_reflection _ _ _ ra rc⟩,axes prime size s (s-1) ra rc⟩

/-- The statement applies at every late index satisfying its two local
conditions. Surplus and prime may vary along the sequence. -/
theorem bounded_prime_axes (v:ℕ→ℕ+) (A C:∀ i,Finset (ZMod (v i)))
    (grow:Tendsto (fun i=>(v i).val) atTop atTop)
    (full:∀ i,split (A i) (C i)+split (A i) (C i)=univ)
    (critical:Tendsto (fun i=>((split (A i) (C i)).card:ℝ)/Real.sqrt ((2*(v i).val:ℕ):ℝ)) atTop (𝓝 (Real.sqrt 2))) (R:ℕ) :
    ∀ᶠ i in atTop,(v i).val.Prime → (A i).card*(C i).card≤(v i).val+R →
      (∃ s,reflected (A i) s ∧ reflected (C i) (s-1) ∧ reflected (split (A i) (C i)) (doubleHom (v i) s)) ∧
      ∀ h,slide (A i) (C i) h+slide (A i) (C i) h=univ ↔ h+h=0 := by
  let P (e i:ℕ):Prop:=(v i).val.Prime → (A i).card*(C i).card=(v i).val+e →
    (∃ s,reflected (A i) s ∧ reflected (C i) (s-1) ∧ reflected (split (A i) (C i)) (doubleHom (v i) s)) ∧
    ∀ h,slide (A i) (C i) h+slide (A i) (C i) h=univ ↔ h+h=0
  have uniform:∀ᶠ i in atTop,∀ e∈Iic R,P e i:=(eventually_all_finset _).mpr (fun e _=>fixed_prime_axes v A C grow full critical e)
  filter_upwards [uniform] with i hi
  intro prime cap
  have low:(v i).val≤(A i).card*(C i).card:=by
    simpa only [(full_layers _ _ (full i)).1,card_univ,ZMod.card] using (card_add_le (s:=A i) (t:=C i))
  let e:=(A i).card*(C i).card-(v i).val
  apply hi e (mem_Iic.mpr (by dsimp [e];omega)) prime
  dsimp [e];omega

#print axioms bounded_prime_axes
end Green33SparseReflection
