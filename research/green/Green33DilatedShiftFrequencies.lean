import Green33DilatedShiftBudget
import Green33DilatedPeakFloor
import Green33DilatedPeakClasses

/-! In each regular size class the upper atom of the dilation counts
has the product density at every nonzero difference, uniformly in the shift. -/
namespace Green33DilatedProfile
open Finset Filter
open scoped Pointwise Topology Classical

/-- The two regular size classes may alternate and the nonzero shift
may be chosen separately at every order. -/
theorem uniform_upper_differences {ι:Type} {l:Filter ι} (q:ι→ℕ+)
    (D:∀ i,Finset (ZMod (q i))) (H:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0))
    (phase:∀ᶠ i in l,(D i).card%3≠1) (ε:ℝ) (positive:0<ε) :
    ∀ᶠ i in l, ∀ v:ZMod (q i), v≠0 →
      let r:=2*(D i).card%3
      |(upperPairs (dilated (D i)) r v:ℝ)/(q i:ℝ)-((2-(r:ℝ))/3)^2|<ε := by
  obtain ⟨_,w,inv,stable⟩:=ordinary_scales q D H grow full bd small
  let k (i:ι):ℝ:=(D i).card
  let Q (i:ι):ℝ:=(q i:ℝ)
  let W (i:ι):ℝ:=k i*(H i+6)
  have lim:Tendsto (fun i=>392*(W i/Q i)+160*(1/Q i)) l (𝓝 0):=by
    simpa only [W,k,Q,mul_zero,add_zero] using (w.const_mul 392).add (inv.const_mul 160)
  filter_upwards [phase,stable,lim.eventually_lt_const (show 0<9*ε by positivity)] with i ph ⟨c,ref⟩ little
  intro v ne
  let r:=2*(D i).card%3
  let P:ℝ:=upperPairs (dilated (D i)) r v
  have low:r≤1:=by dsimp [r];omega
  have pos:0<Q i:=by dsimp [Q];exact_mod_cast (q i).pos
  have kn:1≤(D i).card:=by
    have vol:=card_add_le (s:=D i) (t:=D i)
    rw [full,card_univ,ZMod.card] at vol
    have p:0<(q i).val:=(q i).pos
    by_contra! h
    have k0:(D i).card=0:=by omega
    simp [k0] at vol
  have one:1≤k i:=by dsimp [k];exact_mod_cast kn
  have h:=upper_difference_budget (D i) c v ref (full i) (H i) 2 (by simpa using bd i)
    (cyclic_fiber _) r low rfl
  dsimp only at h
  rw [if_neg ne,sub_zero,ZMod.card] at h
  have numerator:|9*P-(2-(r:ℝ))^2*Q i|≤392*W i+160 := by
    change |9*P-(2-(r:ℝ))^2*Q i|≤39*(2*k i*(3*((H i:ℝ)+4)+5)+4*k i*(H i+6)+4)+2*((H i:ℝ)+2) at h
    dsimp only [W]
    nlinarith only [h,one,mul_nonneg (sub_nonneg.mpr one) (Nat.cast_nonneg (α:=ℝ) (H i))]
  have bound:392*W i+160 < 9*ε*Q i := (div_lt_iff₀ pos).mp (by
    convert little using 1;ring)
  change |P/Q i-((2-(r:ℝ))/3)^2|<ε
  rw [show P/Q i-((2-(r:ℝ))/3)^2=(9*P-(2-(r:ℝ))^2*Q i)/(9*Q i) by field_simp [pos.ne'];ring,
    abs_div,abs_of_pos (show 0<9*Q i by positivity),div_lt_iff₀ (show 0<9*Q i by positivity)]
  linarith only [numerator,bound]

#print axioms uniform_upper_differences
end Green33DilatedProfile
