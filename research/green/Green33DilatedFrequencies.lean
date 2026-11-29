import Green33OrdinaryDilatedWindow

/-! The two limiting atoms of the labeled dilation counts in ordinary
cyclic bases whose squared deficit is sublinear in their size. -/
namespace Green33DilatedProfile
open Finset Filter Green33ReflectionRigidity
open scoped Topology Classical Pointwise

def atom {q:ℕ+} (D:Finset (ZMod q)) (r:ℕ):ℕ :=
  (univ.filter (fun z=>dilated D z=r)).card

private def outside {q:ℕ+} (D:Finset (ZMod q)) (r:ℕ):ℕ :=
  (univ.filter (fun z=>dilated D z≠r ∧ dilated D z≠r+3)).card

private theorem partition {q:ℕ+} (D:Finset (ZMod q)) (r:ℕ) :
    atom D r+atom D (r+3)+outside D r=q.val:=by
  let A:=univ.filter (fun z=>dilated D z=r)
  let B:=univ.filter (fun z=>dilated D z=r+3)
  have dis:Disjoint A B:=by
    apply disjoint_left.mpr;intro z hz hz'
    have:= (mem_filter.mp hz).2
    have:= (mem_filter.mp hz').2
    omega
  have eq:outside D r=(A∪B)ᶜ.card:=by
    unfold outside;congr 1;ext x;simp [A,B]
  have total:=card_add_card_compl (A∪B)
  rw [card_union_of_disjoint dis,ZMod.card] at total
  simpa only [eq,atom,A,B] using total

/-- For k=0 modulo three the two frequencies are 1/3 and 2/3
at zero and three. For k=2 modulo three they are 2/3 and 1/3
at one and four. The order grows through arbitrary positive integers. -/
theorem ordinary_frequencies {ι:Type} {l:Filter ι} (q:ι→ℕ+) (D:∀ i,Finset (ZMod (q i))) (H:ι→ℕ)
    (grow:Tendsto (fun i=>(q i).val) l atTop) (full:∀ i,D i+D i=univ)
    (bd:∀ i,(D i).card^2≤2*(q i).val+H i)
    (small:Tendsto (fun i=>(H i:ℝ)/(D i).card) l (𝓝 0))
    (r:ℕ) (low:r≤1) (phase:∀ᶠ i in l,2*(D i).card%3=r) :
    Tendsto (fun i=>(atom (D i) r:ℝ)/(q i:ℝ)) l (𝓝 ((1+(r:ℝ))/3)) ∧
    Tendsto (fun i=>(atom (D i) (r+3):ℝ)/(q i:ℝ)) l (𝓝 ((2-(r:ℝ))/3)) := by
  obtain ⟨sq,w,inv,stable⟩:=ordinary_scales q D H grow full bd small
  let cost (i:ι):ℝ:=10*(D i).card*(H i+6)+4
  let hi (i:ι):ℝ:=atom (D i) (r+3)
  let off (i:ι):ℝ:=outside (D i) r
  let avg (i:ι):ℝ:=((D i).card:ℝ)^2/(q i:ℝ)
  have qpos (i:ι):0<(q i:ℝ):=by exact_mod_cast (q i).pos
  have c0:Tendsto (fun i=>cost i/(q i:ℝ)) l (𝓝 0):=by
    convert (w.const_mul 10).add (inv.const_mul 4) using 1
    · ext i;dsimp [cost];ring
    · norm_num
  have bound:∀ᶠ i in l,off i≤cost i ∧ |((D i).card:ℝ)^2-r*(q i:ℝ)-3*hi i|≤cost i:=by
    filter_upwards [phase,stable] with i p ⟨c,ref⟩
    have h:=regular_certificate (D i) c ref (full i) (H i) 2 (by simpa using bd i)
      (cyclic_fiber _) r low p
    dsimp only at h
    rw [ZMod.card] at h
    have lim: (2:ℝ)*(D i).card*(3*((H i:ℝ)+4)+5)+4*(D i).card*(H i+6)+4≤cost i:=by
      dsimp [cost];linarith only [Nat.cast_nonneg (α:=ℝ) (D i).card]
    exact ⟨h.1.trans lim,h.2.1.trans lim⟩
  have o0:Tendsto (fun i=>off i/(q i:ℝ)) l (𝓝 0):=by
    apply squeeze_zero' (Eventually.of_forall (fun i=>by dsimp [off];positivity)) _ c0
    filter_upwards [bound] with i h
    exact div_le_div_of_nonneg_right h.1 (qpos i).le
  have centered:Tendsto (fun i=>avg i-r-3*(hi i/(q i:ℝ))) l (𝓝 0):=by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ c0
    filter_upwards [bound] with i h
    have eq:avg i-r-3*(hi i/(q i:ℝ))=(((D i).card:ℝ)^2-r*(q i:ℝ)-3*hi i)/(q i:ℝ):=by
      dsimp only [avg];field_simp [(qpos i).ne']
    rw [eq,abs_div,abs_of_pos (qpos i)]
    exact div_le_div_of_nonneg_right h.2 (qpos i).le
  have upper:Tendsto (fun i=>hi i/(q i:ℝ)) l (𝓝 ((2-(r:ℝ))/3)):=by
    convert ((sq.sub (tendsto_const_nhds (x:=(r:ℝ)))).sub centered).div_const 3 using 1
    · ext i;dsimp [avg];ring
    · norm_num
  refine ⟨?_,upper⟩
  have sum:=((tendsto_const_nhds (x:=(1:ℝ))).sub upper).sub o0
  convert sum using 1
  · ext i
    have total:(atom (D i) r:ℝ)+hi i+off i=(q i:ℝ):=by
      dsimp only [hi,off];exact_mod_cast partition (D i) r
    field_simp [(qpos i).ne']
    linarith only [total]
  · norm_num;ring

#print axioms ordinary_frequencies
end Green33DilatedProfile
