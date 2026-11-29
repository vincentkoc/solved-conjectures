import Green33DilatedScaleLimits
import Green33DilatedSpikeCertificate

/-! Applying the finite dilation estimates to the ordinary cyclic
sumset hypothesis, with a possibly growing squared deficit. -/
namespace Green33DilatedProfile
open Finset Filter Green33ReflectionRigidity
open scoped Topology Pointwise Classical
variable {ι:Type} {l:Filter ι}

theorem ordinary_scales (q:ι→ℕ+) (D:∀ i,Finset (ZMod (q i))) (H:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0)) :
    Tendsto (fun i=>((D i).card:ℝ)^2/(q i:ℝ)) l (𝓝 2) ∧
    Tendsto (fun i=>((D i).card:ℝ)*(H i+6)/(q i:ℝ)) l (𝓝 0) ∧
    Tendsto (fun i=>(1:ℝ)/(q i:ℝ)) l (𝓝 0) ∧
    ∀ᶠ i in l,∃ c,reflectedPart (D i) c=D i := by
  let k (i:ι):=(D i).card
  have volume (i:ι):(q i).val≤k i^2:=by
    have h:=card_add_le (s:=D i) (t:=D i)
    simpa only [full,card_univ,ZMod.card,pow_two,k] using h
  have big:Tendsto k l atTop:=by
    apply tendsto_atTop.mpr;intro b
    filter_upwards [tendsto_atTop.mp grow (b^2)] with i hi
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (hi.trans (volume i))
  have pos (i:ι):0<k i:=by
    apply Nat.pos_of_ne_zero
    intro zero
    have v:=volume i
    rw [zero] at v
    have p:0<(q i).val:=(q i).pos
    omega
  have ord (i:ι):2*(q i).val≤k i^2+2:=by simpa [k] using order_bound (D i) (full i)
  obtain ⟨sq,cost,inv,late⟩:=scale_limits _ k H big pos ord bd small
  refine ⟨sq,cost,inv,?_⟩
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  filter_upwards [late,tendsto_atTop.mp big K] with i hi base
  exact reflect (H i) _ (D i) (by change _≤k i;omega) (full i) (by simpa using bd i)

#print axioms ordinary_scales
end Green33DilatedProfile
