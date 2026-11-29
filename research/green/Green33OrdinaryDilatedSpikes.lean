import Green33DilatedFrequencies

/-! In the third size class the dilated count equals two in density,
but the maximum diverges. This holds for the ordinary cyclic basis. -/
namespace Green33DilatedProfile
open Finset Filter
open scoped Topology Pointwise Classical

def dilatedPeak {q:ℕ+} (D:Finset (ZMod q)):ℕ:=univ.sup (dilated D)

theorem ordinary_spikes {ι:Type} {l:Filter ι} (q:ι→ℕ+) (D:∀ i,Finset (ZMod (q i))) (H:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0))
    (phase:∀ᶠ i in l,(D i).card%3=1) :
    Tendsto (fun i=>(atom (D i) 2:ℝ)/(q i:ℝ)) l (𝓝 1) ∧
      Tendsto (fun i=>dilatedPeak (D i)) l atTop := by
  obtain ⟨_,w,_,stable⟩:=ordinary_scales q D H grow full bd small
  let k (i:ι):ℝ:=(D i).card
  let Q (i:ι):ℝ:=(q i:ℝ)
  let W (i:ι):ℝ:=k i*(H i+6)
  let err (i:ι):ℝ:=(univ.filter (fun z=>dilated (D i) z≠2)).card
  have pos (i:ι):0<Q i:=by dsimp [Q];exact_mod_cast (q i).pos
  have w0:Tendsto (fun i=>W i/Q i) l (𝓝 0):=w
  have cert:∀ᶠ i in l,err i≤5*W i ∧ ∀ M:ℕ,(∀ z,dilated (D i) z≤M) →
      2*Q i≤(7+5*((M:ℝ)+2))*W i:=by
    filter_upwards [stable,phase] with i ⟨c,ref⟩ cl
    have general (M:ℕ) (cap:∀ z,dilated (D i) z≤M):=
      spike_certificate (D i) c ref (full i) (H i) 2 M (by simpa using bd i) (cyclic_fiber _) cl cap
    have one:1≤k i:=by
      have ge:1≤(D i).card:=by omega
      dsimp [k];exact_mod_cast ge
    have hpos:(0:ℝ)≤H i:=Nat.cast_nonneg _
    have hw:(H i:ℝ)≤W i:=by dsimp only [W];nlinarith only [mul_nonneg (sub_nonneg.mpr one) hpos,one]
    have error:(H i:ℝ)+4*k i*(H i+6)≤5*W i:=by dsimp only [W] at *;linarith
    constructor
    · have cap (z:ZMod (q i)):dilated (D i) z≤dilatedPeak (D i):=le_sup (f:=dilated (D i)) (mem_univ z)
      exact (general _ cap).1.trans error
    intro M cap
    have h:= (general M cap).2
    rw [ZMod.card] at h
    have mul:=mul_le_mul_of_nonneg_left error (show 0≤(M:ℝ)+2 by positivity)
    have six:2*k i*(3*((H i:ℝ)+4)+5)≤6*W i:=by dsimp [W];linarith only [one]
    change 2*Q i≤H i+2*k i*(3*((H i:ℝ)+4)+5)+((M:ℝ)+2)*((H i:ℝ)+4*k i*(H i+6)) at h
    linarith only [h,hw,six,mul]
  constructor
  · have e0:Tendsto (fun i=>err i/Q i) l (𝓝 0):=by
      apply squeeze_zero' (Eventually.of_forall (fun i=>by dsimp [err,Q];positivity)) _ (by simpa using w0.const_mul 5)
      filter_upwards [cert] with i h
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h.1 (pos i).le
    have counts (i:ι): (atom (D i) 2:ℝ)+err i=Q i:=by
      have p:=card_filter_add_card_filter_not (s:=univ) (p:=fun z=>dilated (D i) z=2)
      rw [card_univ,ZMod.card] at p
      dsimp only [atom,err,Q];exact_mod_cast p
    convert (tendsto_const_nhds (x:=(1:ℝ))).sub e0 using 1
    · ext i;change _=1-err i/Q i;change _/Q i=_
      field_simp [(pos i).ne'];linarith only [counts i]
    · norm_num
  · apply tendsto_atTop.mpr;intro M
    have lim:Tendsto (fun i=>(7+5*((M:ℝ)+2))*(W i/Q i)) l (𝓝 0):=by
      simpa using w0.const_mul (7+5*((M:ℝ)+2))
    filter_upwards [cert,lim.eventually_lt_const (by norm_num : (0:ℝ)<2)] with i h little
    by_contra! fail
    have cap:=h.2 M (fun z=>(le_sup (f:=dilated (D i)) (mem_univ z)).trans fail.le)
    have upper:= (div_lt_iff₀ (pos i)).mp (show (7+5*((M:ℝ)+2))*W i/Q i<2 by simpa only [mul_div_assoc] using little)
    linarith only [cap,upper]

#print axioms ordinary_spikes
end Green33DilatedProfile
