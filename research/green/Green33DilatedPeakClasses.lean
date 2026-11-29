import Green33OrdinaryDilatedSpikes

/-! Uniform affine dilation overlap in the three size classes. The
peak counts original labels mapping into a translate under doubling. -/
namespace Green33DilatedProfile
open Finset Filter
open scoped Topology Pointwise Classical

private theorem witness {q:ℕ+} (D:Finset (ZMod q)):∃ z,dilatedPeak D=dilated D z:=by
  obtain ⟨z,_,eq⟩:=exists_mem_eq_sup univ univ_nonempty (dilated D)
  exact ⟨z,eq⟩

/-- Every affine dilation overlap is sublinear in size outside the
one-modulo-three size class. The two regular classes may alternate. -/
theorem regular_peak {ι:Type} {l:Filter ι} (q:ι→ℕ+) (D:∀ i,Finset (ZMod (q i))) (H:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0))
    (phase:∀ᶠ i in l,(D i).card%3≠1) :
    Tendsto (fun i=>(dilatedPeak (D i):ℝ)/(D i).card) l (𝓝 0):=by
  obtain ⟨sq,w,inv,stable⟩:=ordinary_scales q D H grow full bd small
  let k (i:ι):ℝ:=(D i).card
  let Q (i:ι):ℝ:=(q i:ℝ)
  let W (i:ι):ℝ:=k i*(H i+6)
  let P (i:ι):ℝ:=dilatedPeak (D i)
  have qpos (i:ι):0<Q i:=by dsimp [Q];exact_mod_cast (q i).pos
  have lim:Tendsto (fun i=>20*(W i/Q i)+40*(1/Q i)) l (𝓝 0):=by
    simpa [W,k,Q] using (w.const_mul 20).add (inv.const_mul 40)
  have p0:Tendsto (fun i=>P i^2/Q i) l (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun i=>div_nonneg (sq_nonneg _) (qpos i).le)) _ lim
    filter_upwards [phase,stable] with i ph ⟨c,ref⟩
    let r:=2*(D i).card%3
    have low:r≤1:=by dsimp [r];omega
    obtain ⟨z,eq⟩:=witness (D i)
    have near:= (regular_certificate (D i) c ref (full i) (H i) 2 (by simpa using bd i) (cyclic_fiber _) r low rfl).2.2.1 z
    have positive:0≤W i:=by dsimp [W,k];positivity
    have pk:0≤P i:=Nat.cast_nonneg _
    have kpos:0≤k i:=Nat.cast_nonneg _
    have rreal:(r:ℝ)≤1:=by exact_mod_cast low
    have rr:(r:ℝ)+3≤4:=by linarith only [rreal]
    have rpow:((r:ℝ)+3)^2≤4^2:=pow_le_pow_left₀ (by positivity) rr 2
    have pp:P i^2≤20*W i+40:=by
      by_cases big:r+3≤dilated (D i) z
      · have h:=near big
        rw [←eq] at h
        change (P i-r-3)^2≤2*k i*(3*((H i:ℝ)+4)+5)+4*k i*(H i+6)+4 at h
        dsimp only [W]
        nlinarith only [h,rpow,sq_nonneg (P i-2*(r+3:ℝ)),kpos]
      have pl:P i≤4:=by
        have a:dilatedPeak (D i)≤4:=by omega
        dsimp only [P];exact_mod_cast a
      nlinarith only [pow_le_pow_left₀ pk pl 2,positive]
    simpa only [add_div,mul_div_assoc,show (40:ℝ)/Q i=40*(1/Q i) by ring] using div_le_div_of_nonneg_right pp (qpos i).le
  have ratio:Tendsto (fun i=>(P i/k i)^2) l (𝓝 0):=by
    convert p0.div sq (by norm_num) using 1
    · ext i;change _=(P i^2/Q i)/(k i^2/Q i)
      rw [div_div_div_cancel_right₀ (qpos i).ne',div_pow]
    · norm_num
  have root (i:ι):Real.sqrt ((P i/k i)^2)=P i/k i:=Real.sqrt_sq (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  simpa only [root,Real.sqrt_zero] using ratio.sqrt

#print axioms regular_peak
end Green33DilatedProfile
