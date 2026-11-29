import Green33CriticalCosetMass

/-! At the Green constant, every fixed-index cyclic coset with
boundedly many distinct prime divisors in its order contains the
predicted number of primitive ordered differences. -/
namespace Green33Primitive
open Finset Filter
open scoped Classical Pointwise Topology

private theorem relative_error {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N:ℕ+) (large:1<N.val) (f:ZMod N→+G) (inj:Function.Injective f) (c:G)
    (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B) :
    let A:=cosetLayer f c D
    |(primitivePairs A:ℝ)/N.val.totient-(A.card:ℝ)^2/N|≤(2:ℝ)^N.val.primeFactors.card*((B:ℝ)/N) := by
  let A:=cosetLayer f c D
  have h:=projection_error N large (AddMonoidHom.id (ZMod N)) Function.surjective_id f inj c D full B budget
  change |(N:ℝ)*primitivePairs A/N.val.totient-(A.card:ℝ)^2|≤_ at h
  have pos:0<(N:ℝ):=by positivity
  have ph:0<(N.val.totient:ℝ):=by exact_mod_cast (Nat.totient_pos.mpr N.pos)
  have exact_error: (primitivePairs A:ℝ)/N.val.totient-(A.card:ℝ)^2/N =
      ((N:ℝ)*primitivePairs A/N.val.totient-(A.card:ℝ)^2)/N := by field_simp
  change |(primitivePairs A:ℝ)/N.val.totient-(A.card:ℝ)^2/N|≤_
  rw [exact_error,abs_div,abs_of_pos pos,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h pos.le

/-- The expected primitive-pair count is governed by the squared size
of a single coset. This limit also applies when the tested quotient varies. -/
theorem critical_coset_square {ι:Type} {l:Filter ι} (q N:ι→ℕ+) (d:ℕ+) (index:∀ i,(q i).val=d.val*(N i).val)
    (D:∀ i,Finset (ZMod (q i))) (full:∀ i,D i+D i=univ)
    (f:∀ i,ZMod (N i)→+ZMod (q i)) (inj:∀ i,Function.Injective (f i)) (c:∀ i,ZMod (q i))
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>((cosetLayer (f i) (c i) (D i)).card:ℝ)^2/(N i:ℝ)) l (𝓝 (2/(d:ℝ))) := by
  let a (i:ι):ℝ:=(cosetLayer (f i) (c i) (D i)).card
  have qpos (i:ι):0<(q i:ℝ):=by positivity
  have npos (i:ι):0<(N i:ℝ):=by positivity
  have dp:0<(d:ℝ):=by positivity
  have idx (i:ι):(q i:ℝ)=(d:ℝ)*(N i:ℝ):=by exact_mod_cast index i
  have mass:=critical_coset_size q N d index D full f inj c grow crit
  change Tendsto (fun i=>a i^2/(N i:ℝ)) l (𝓝 (2/(d:ℝ)))
  have e (i:ι):a i^2/(N i:ℝ)=(a i/Real.sqrt (q i))^2*d:=by
    rw [div_pow,Real.sq_sqrt (qpos i).le,idx];field_simp [dp.ne',(npos i).ne']
  have lim:(Real.sqrt 2/(d:ℝ))^2*d=2/(d:ℝ):=by
    rw [div_pow,Real.sq_sqrt (by norm_num)];field_simp [dp.ne']
  simp_rw [e];rw [←lim];exact (mass.pow 2).mul_const _

/-- The prime count may grow provided its spectral cost times the
normalized Fourier error tends to zero. -/
theorem critical_primitive_rate {ι:Type} {l:Filter ι} (q N:ι→ℕ+) (d:ℕ+)
    (large:∀ i,1<(N i).val)
    (index:∀ i,(q i).val=d.val*(N i).val)
    (D:∀ i,Finset (ZMod (q i))) (full:∀ i,D i+D i=univ)
    (f:∀ i,ZMod (N i)→+ZMod (q i)) (inj:∀ i,Function.Injective (f i)) (c:∀ i,ZMod (q i))
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2)))
    (decay:Tendsto (fun i=>(2:ℝ)^(N i).val.primeFactors.card*((errorBudget (q i) (D i).card:ℝ)/(q i:ℝ))) l (𝓝 0)) :
    Tendsto (fun i=>(primitivePairs (cosetLayer (f i) (c i) (D i)):ℝ)/(N i).val.totient) l (𝓝 (2/(d:ℝ))) := by
  let A i:=cosetLayer (f i) (c i) (D i)
  let a (i:ι):ℝ:=(A i).card
  let val (i:ι):ℝ:=(primitivePairs (A i):ℝ)/(N i).val.totient
  let B (i:ι):ℕ:=errorBudget (q i) (D i).card
  have qpos (i:ι):0<(q i:ℝ):=by positivity
  have npos (i:ι):0<(N i:ℝ):=by positivity
  have dp:0<(d:ℝ):=by positivity
  have idx (i:ι):(q i:ℝ)=(d:ℝ)*(N i:ℝ):=by exact_mod_cast index i
  have rate:Tendsto (fun i=>(2:ℝ)^(N i).val.primeFactors.card*(B i/(N i:ℝ))) l (𝓝 0):=by
    have eq (i:ι):(2:ℝ)^(N i).val.primeFactors.card*(B i/(N i:ℝ))=
        (d:ℝ)*((2:ℝ)^(N i).val.primeFactors.card*(B i/(q i:ℝ))):=by
      rw [idx];field_simp [dp.ne',(npos i).ne']
    simp_rw [eq];simpa only [mul_zero] using decay.const_mul (d:ℝ)
  have err:Tendsto (fun i=>val i-a i^2/(N i:ℝ)) l (𝓝 0):=by
    rw [tendsto_iff_norm_sub_tendsto_zero];simp only [sub_zero,Real.norm_eq_abs]
    apply squeeze_zero (fun i=>abs_nonneg _) _ rate
    intro i
    have fit:(D i).card^2+2*(D i).card≤2*Fintype.card (ZMod (q i))+B i:=by rw [ZMod.card];exact fits ..
    have point:=relative_error (N i) (large i) (f i) (inj i) (c i) (D i) (full i) (B i) fit
    exact point
  have asym:=critical_coset_square q N d index D full f inj c grow crit
  have total:=err.add asym
  simp only [zero_add] at total
  exact total.congr (fun i=>sub_add_cancel ..)

/-- With fixed index d and bounded prime count, ordered primitive
differences per unit of the coordinate group converge to 2/d. -/
theorem critical_primitive_law {ι:Type} {l:Filter ι} (q N:ι→ℕ+) (d:ℕ+) (R:ℕ)
    (large:∀ i,1<(N i).val) (few:∀ᶠ i in l,(N i).val.primeFactors.card≤R)
    (index:∀ i,(q i).val=d.val*(N i).val)
    (D:∀ i,Finset (ZMod (q i))) (full:∀ i,D i+D i=univ)
    (f:∀ i,ZMod (N i)→+ZMod (q i)) (inj:∀ i,Function.Injective (f i)) (c:∀ i,ZMod (q i))
    (grow:Tendsto (fun i=>(q i).val) l atTop)
    (crit:Tendsto (fun i=>((D i).card:ℝ)/Real.sqrt (q i)) l (𝓝 (Real.sqrt 2))) :
    Tendsto (fun i=>(primitivePairs (cosetLayer (f i) (c i) (D i)):ℝ)/(N i).val.totient) l (𝓝 (2/(d:ℝ))) := by
  apply critical_primitive_rate q N d large index D full f inj c grow crit
  have prec:=budget_vanishes q (fun i=>(D i).card) grow crit
  apply squeeze_zero' (Eventually.of_forall (fun i=>by positivity)) _ (by simpa using prec.const_mul ((2:ℝ)^R))
  filter_upwards [few] with i bound
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) bound) (by positivity)

#print axioms critical_coset_square
#print axioms critical_primitive_rate
#print axioms critical_primitive_law
end Green33Primitive
