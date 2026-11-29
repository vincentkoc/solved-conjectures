import Green33DilatedPeakClasses

/-! A rate for the mandatory concentration when the cardinality
is one modulo three. -/
namespace Green33DilatedProfile
open Finset Filter
open scoped Topology Pointwise Classical

/-- A bounded squared deficit forces an affine copy under doubling
to meet a positive fraction of the basis. For growing deficits the
displayed scaling gives the same lower constant. -/
theorem spike_floor {ι:Type} {l:Filter ι} (q:ι→ℕ+) (D:∀ i,Finset (ZMod (q i))) (H:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0))
    (phase:∀ᶠ i in l,(D i).card%3=1) (a:ℝ) (below:a<1/4) :
    ∀ᶠ i in l,a*(D i).card<((H i:ℝ)+6)*dilatedPeak (D i) := by
  obtain ⟨sq,w,_,stable⟩:=ordinary_scales q D H grow full bd small
  let k (i:ι):ℝ:=(D i).card
  let Q (i:ι):ℝ:=(q i:ℝ)
  let W (i:ι):ℝ:=k i*(H i+6)
  let P (i:ι):ℝ:=dilatedPeak (D i)
  have lim:Tendsto (fun i=>18*(W i/Q i)+(4*a)*(k i^2/Q i)) l (𝓝 (8*a)):=by
    convert (w.const_mul 18).add (sq.const_mul (4*a)) using 1 <;> ring
  have lt:8*a<2:=by linarith
  filter_upwards [phase,stable,lim.eventually_lt_const lt] with i ph ⟨c,ref⟩ little
  have one:1≤k i:=by
    have ge:1≤(D i).card:=by omega
    dsimp [k];exact_mod_cast ge
  have hp:0≤P i:=Nat.cast_nonneg _
  have nonneg:0≤(H i:ℝ):=Nat.cast_nonneg _
  have pos:0<Q i:=by dsimp [Q];exact_mod_cast (q i).pos
  have cap (z:ZMod (q i)):dilated (D i) z≤dilatedPeak (D i):=le_sup (f:=dilated (D i)) (mem_univ _)
  have maxk:P i≤k i:=by
    have h:dilatedPeak (D i)≤(D i).card:=Finset.sup_le (fun z _=>dilated_le_card _ z)
    dsimp only [P,k];exact_mod_cast h
  have h:= (spike_certificate (D i) c ref (full i) (H i) 2 (dilatedPeak (D i)) (by simpa using bd i)
    (cyclic_fiber _) ph cap).2
  rw [ZMod.card] at h
  change 2*Q i≤H i+2*k i*(3*((H i:ℝ)+4)+5)+(P i+2)*((H i:ℝ)+4*k i*(H i+6)) at h
  rw [mul_assoc 4] at h
  have floor:2*Q i≤18*W i+4*P i*W i:=by
    have wh:(H i:ℝ)≤W i:=by dsimp [W];nlinarith only [mul_nonneg (sub_nonneg.mpr one) nonneg,one]
    have whp:=mul_le_mul_of_nonneg_right maxk nonneg
    dsimp only [W] at *
    nlinarith only [wh,whp,h,one]
  by_contra! smallPeak
  change ((H i:ℝ)+6)*P i≤a*k i at smallPeak
  have p:=mul_le_mul_of_nonneg_right smallPeak (show 0≤k i by linarith)
  have fb:2*Q i≤18*W i+(4*a)*k i^2:=by dsimp only [W] at floor ⊢;nlinarith only [floor,p]
  have upper : (18*W i+(4*a)*k i^2)/Q i<2:=by
    simpa only [add_div,mul_div_assoc] using little
  exact (not_lt_of_ge fb) ((div_lt_iff₀ pos).mp upper)

#print axioms spike_floor
end Green33DilatedProfile
