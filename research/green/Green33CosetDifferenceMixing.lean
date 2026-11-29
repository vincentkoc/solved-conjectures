import Green33SmoothedDifferenceCounts
import Green33CosetPrimitiveCounts

/-! No difference translate of a positive-density test set can be
avoided by two projected coset layers with small Fourier budget. -/
namespace Green33DifferenceMixing
open Finset Green33SlideConcentration Green33Primitive
open scoped Pointwise Classical
variable {G H K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
private theorem layer_bias (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (f:H→+G) (inj:Function.Injective f) (c:G) (π:H→+K) (onto:Function.Surjective π)
    (χ:AddChar K ℂ) (ne:χ≠0) :
    ‖∑ x:cosetLayer f c D,χ (π x)‖≤Real.sqrt B := by
  have global (ξ:AddChar G ℂ) (non:ξ≠0):‖∑ a∈D,ξ a‖≤Real.sqrt B:=by
    have fit:(D.card:ℝ)^2+2*D.card≤2*Fintype.card G+B:=by exact_mod_cast budget
    have h:=Green33Fourier.character_norm_sq_bound D full ξ non
    apply Real.le_sqrt_of_sq_le
    linarith only [h,fit]
  have nz:χ.compAddMonoidHom π≠0:=by
    intro z;apply ne;ext k
    obtain ⟨x,rfl⟩:=onto k
    exact congrArg (fun ψ:AddChar H ℂ=>ψ x) z
  have h:=coset_character_bound D _ f inj c global (χ.compAddMonoidHom π) nz
  change ‖∑ x∈cosetLayer f c D,χ (π x)‖≤_ at h
  rw [←sum_coe_sort] at h
  exact h

/-- Either quotient map and either coset may be chosen independently.
Negating the second map gives the corresponding sum test. -/
theorem coset_smoothed_interval (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (f g:H→+G) (inj:Function.Injective f) (jnj:Function.Injective g) (c e:G)
    (π σ:H→+K) (onto:Function.Surjective π) (surj:Function.Surjective σ) (S:Finset K) (z:K) :
    let A:=cosetLayer f c D;let C:=cosetLayer g e D
    let T:=smoothedCount (fun x:A=>π x) (fun y:C=>σ y) S z
    |(Fintype.card K:ℝ)*T-(A.card:ℝ)*C.card*S.card^2|≤(B:ℝ)*S.card*(Fintype.card K-S.card:ℝ) := by
  have h:=smoothed_interval (fun x:cosetLayer f c D=>π x) (fun y:cosetLayer g e D=>σ y) S z
    (Real.sqrt B) (Real.sqrt B) (Real.sqrt_nonneg _) (layer_bias D full B budget f inj c π onto)
    (layer_bias D full B budget g jnj e σ surj)
  simpa only [←sq,Real.sq_sqrt (Nat.cast_nonneg B),Fintype.card_coe] using h

/-- Avoidance forces a test set to be small. This exact bound retains
the finite correction |K|-|S|. -/
theorem missing_mask (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (f g:H→+G) (inj:Function.Injective f) (jnj:Function.Injective g) (c e:G)
    (π σ:H→+K) (onto:Function.Surjective π) (surj:Function.Surjective σ) (S:Finset K) (z:K)
    (miss:∀ x∈cosetLayer f c D,∀ y∈cosetLayer g e D,∀ u∈S,∀ v∈S,π x-σ y+u-v≠z) :
    (cosetLayer f c D).card*(cosetLayer g e D).card*S.card+B*S.card≤B*Fintype.card K := by
  let A:=cosetLayer f c D
  let C:=cosetLayer g e D
  let F (x:A):K:=π x
  let L (y:C):K:=σ y
  have zero:smoothedCount F L S z=0:=by
    apply sum_eq_zero;intro x _
    apply sum_eq_zero;intro y _
    apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
    intro t h
    obtain ⟨ht,hu⟩:=mem_filter.mp h
    exact miss x x.property y y.property _ hu t ht (by dsimp only [F,L];abel)
  have h:=coset_smoothed_interval D full B budget f g inj jnj c e π σ onto surj S z
  change |(Fintype.card K:ℝ)*smoothedCount F L S z-(A.card:ℝ)*C.card*S.card^2|≤_ at h
  rw [zero,Nat.cast_zero,mul_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)] at h
  by_cases empty:S.card=0
  · simp [empty]
  have pos:0<(S.card:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero empty
  have bound:(A.card:ℝ)*C.card*S.card≤(B:ℝ)*(Fintype.card K-S.card:ℝ):=by
    apply le_of_mul_le_mul_right (a:=(S.card:ℝ)) _ pos
    nlinarith only [h]
  change A.card*C.card*S.card+B*S.card≤_
  exact_mod_cast (show (A.card:ℝ)*C.card*S.card+B*S.card≤(B:ℝ)*Fintype.card K by linarith only [bound])


/-- Every translate meets the projected differences once the exact mask
threshold is exceeded. The test set S may depend on the basis. -/
theorem all_translates (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (f g:H→+G) (inj:Function.Injective f) (jnj:Function.Injective g) (c e:G)
    (π σ:H→+K) (onto:Function.Surjective π) (surj:Function.Surjective σ) (S:Finset K)
    (size:B*Fintype.card K<(cosetLayer f c D).card*(cosetLayer g e D).card*S.card+B*S.card) :
    ((cosetLayer f c D).image π-(cosetLayer g e D).image σ)+(S-S)=univ := by
  apply eq_univ_of_forall;intro z
  by_contra missing
  apply (not_lt_of_ge (missing_mask D full B budget f g inj jnj c e π σ onto surj S z ?_)) size
  intro x hx y hy u hu v hv eq
  apply missing
  rw [←eq,show π x-σ y+u-v=(π x-σ y)+(u-v) from by abel]
  exact add_mem_add (sub_mem_sub (mem_image_of_mem π hx) (mem_image_of_mem σ hy)) (sub_mem_sub hu hv)

#print axioms all_translates
#print axioms coset_smoothed_interval
#print axioms missing_mask
end Green33DifferenceMixing
