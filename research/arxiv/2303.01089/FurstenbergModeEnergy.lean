import FurstenbergLacunaryProduct

/-! Compare a Riesz product expectation to a finite interval of physical Fourier coefficients. -/
noncomputable section
open Complex Finset Real AddCircle MeasureTheory
namespace Arxiv.id2303_01089.LacunaryEnergy

def energy (μ : Measure UnitAddCircle) (N : ℕ) : ℝ :=
  ∑ k∈Icc (-(N:ℤ)) (N:ℤ),‖coefficient μ k‖^2

theorem energy_nonneg (μ : Measure UnitAddCircle) (N : ℕ) : 0 ≤ energy μ N :=
  sum_nonneg (fun _ _ => sq_nonneg _)

theorem finite_spectrum {L b : ℕ} (hb : 3 ≤ b) {m : ℤ} (hm : m≠0) (μ : Measure UnitAddCircle) :
    (∑ u : Fin L → Fin 3,‖coefficient μ (m*frequency b u)‖^2) ≤ energy μ (m.natAbs*b^L) := by
  classical
  let g := fun u : Fin L → Fin 3 => m*frequency b u
  have inj : Function.Injective g := fun _ _ e => injective_frequency hb (mul_left_cancel₀ hm e)
  have incl : (univ.image g) ⊆ Icc (-((m.natAbs*b^L:ℕ):ℤ)) ((m.natAbs*b^L:ℕ):ℤ) := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    have h := mul_le_mul_of_nonneg_left (frequency_bound hb u) (abs_nonneg m)
    rw [←abs_mul] at h
    simpa only [mem_Icc,g,Nat.cast_mul,Nat.cast_pow,Int.natCast_natAbs,abs_le] using h
  unfold energy
  calc
    _ = ∑ j∈univ.image g,‖coefficient μ j‖^2 := (sum_image (fun _ _ _ _ e => inj e)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => sq_nonneg _)

theorem riesz_energy {b : ℕ} (hb : 3 ≤ b) {m : ℤ} (hm : m≠0) (L : ℕ)
    (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (t : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    (∫ x : UnitAddCircle,(∏ i : Fin L,(1+t*(z*fourier (m*(b:ℤ)^i.val) x).re)) ∂μ)^2 ≤
      (1+t^2/2)^L*energy μ (m.natAbs*b^L) := by
  classical
  let P := fun x : UnitAddCircle => ∏ i : Fin L,(1+t*(z*fourier (m*(b:ℤ)^i.val) x).re)
  let A := fun u : Fin L → Fin 3 => amplitude t z u
  let C := fun u : Fin L → Fin 3 => coefficient μ (m*frequency b u)
  have eq : (((∫ x,P x ∂μ):ℝ):ℂ)=∑ u,A u*C u := by
    rw [←integral_complex_ofReal (μ := μ) (f := P)]
    change (∫ x : UnitAddCircle,(((∏ i : Fin L,(1+t*(z*fourier (m*(b:ℤ)^i.val) x).re)):ℝ):ℂ) ∂μ)=_
    simp_rw [polynomial]
    rw [integral_finsetSum]
    · simp only [integral_const_mul,A,C,coefficient]
    · intro u _
      exact ((fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have H := norm_sum_le (univ : Finset (Fin L → Fin 3)) (fun u => A u*C u)
  rw [←eq,Complex.norm_real,Real.norm_eq_abs] at H
  simp only [norm_mul] at H
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun u => ‖A u‖) (fun u => ‖C u‖)
  have sq := sq_le_sq₀ (abs_nonneg _) (sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr H
  rw [sq_abs] at sq
  change _ ≤ (∑ u : Fin L → Fin 3,‖amplitude t z u‖^2)*(∑ u : Fin L → Fin 3,‖coefficient μ (m*frequency b u)‖^2) at cs
  rw [square_mass hz] at cs
  exact (sq.trans cs).trans (mul_le_mul_of_nonneg_left (finite_spectrum hb hm μ) (by positivity))

end Arxiv.id2303_01089.LacunaryEnergy
end

/- A nonzero invariant Fourier coefficient yields a lower bound for the Riesz product integral. -/
noncomputable section
open Complex MeasureTheory AddCircle Real
namespace Arxiv.id2303_01089.LacunaryEnergy

theorem choose_phase {u : ℂ} (hu : u≠0) : ∃ z : ℂ,‖z‖=1 ∧ (z*u).re=‖u‖ := by
  let z := (star u)/(‖u‖:ℂ)
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine ⟨z,?_,?_⟩
  · simp [z,div_self hp.ne']
  · have eq : z*u=(‖u‖:ℂ) := by
      rw [show z*u=star u*u/(‖u‖:ℂ) by dsimp [z];ring]
      rw [show star u*u=(‖u‖:ℂ)^2 from Complex.conj_mul' u]
      field_simp
    simp [eq]

theorem invariant_tilt {p : ℕ} {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (inv : MeasurePreserving (Tn p) μ μ) (m : ℤ) (s L : ℕ)
    {z : ℂ} (hz : ‖z‖=1) {a t : ℝ} (angle : (z*coefficient μ m).re=a) (tp : 0 ≤ t) (th : t ≤ 1/2) :
    Real.exp ((L:ℝ)*(t*a-2*t^2)) ≤
      (∫ x : UnitAddCircle,(∏ i : Fin L,(1+t*(z*fourier (m*((p^s:ℕ):ℤ)^i.val) x).re)) ∂μ) := by
  let n := fun i : Fin L => m*((p^s:ℕ):ℤ)^i.val
  let Y := fun i : Fin L => fun x : UnitAddCircle => (z*fourier (n i) x).re
  have cont (i : Fin L) : Continuous (Y i) := Complex.continuous_re.comp (continuous_const.mul (fourier (n i)).continuous)
  apply product_tilt μ Y tp th
  · intro i x
    exact (Complex.abs_re_le_norm _).trans (le_of_eq (by simp [hz,fourier_apply,Circle.norm_coe]))
  · intro i
    exact (cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro i
    have ci : Integrable (fun x : UnitAddCircle => z*fourier (n i) x) μ :=
      ((fourier _).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul z
    change (∫ x : UnitAddCircle,(z*fourier (n i) x).re ∂μ)=_
    have eq := integral_re ci
    change (∫ x,(z*fourier (n i) x).re ∂μ)=(∫ x,z*fourier (n i) x ∂μ).re at eq
    rw [eq,integral_const_mul]
    change (z*coefficient μ (n i)).re=_
    have index : n i=m*(p:ℤ)^(s*i.val) := by dsimp [n];rw [pow_mul]
    rw [index,orbit_power inv,angle]
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetProd _ (fun i _ => continuous_const.add (continuous_const.mul (cont i)))

end Arxiv.id2303_01089.LacunaryEnergy
end

/- An invariant nonzero Fourier mode forces exponential energy along a dilated geometric sequence. -/
noncomputable section
open Real MeasureTheory
namespace Arxiv.id2303_01089.LacunaryEnergy

theorem geometric_energy {p s : ℕ} (hb : 3≤p^s) {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (inv : MeasurePreserving (Tn p) μ μ) {m : ℤ} (hm : m≠0) (hu : coefficient μ m≠0) (L : ℕ) :
    Real.exp ((L:ℝ)*(2*‖coefficient μ m‖^2/9)) ≤ energy μ (m.natAbs*(p^s)^L) := by
  let a := ‖coefficient μ m‖
  let t := 2*a/9
  let E := energy μ (m.natAbs*(p^s)^L)
  have hp : 0<a := norm_pos_iff.mpr hu
  have h1 : a≤1 := coeff_bound μ m
  have tp : 0≤t := by dsimp [t];positivity
  have th : t≤1/2 := by dsimp [t];linarith
  obtain ⟨z,hz,phase⟩ := choose_phase hu
  have lo := invariant_tilt inv m s L hz phase tp th
  have hi := riesz_energy (b:=p^s) hb hm L μ t hz
  have chain := ((sq_le_sq₀ (Real.exp_pos _).le ((Real.exp_pos _).le.trans lo)).mpr lo).trans hi
  change Real.exp ((L:ℝ)*(t*a-2*t^2))^2≤(1+t^2/2)^L*E at chain
  have amp : (1+t^2/2)^L ≤ Real.exp ((L:ℝ)*(t^2/2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (t^2/2)]) L
  have en : 0≤E := energy_nonneg _ _
  apply le_of_mul_le_mul_left (a:=Real.exp ((L:ℝ)*(t^2/2))) _ (Real.exp_pos _)
  calc
    Real.exp ((L:ℝ)*(t^2/2))*Real.exp ((L:ℝ)*(2*a^2/9)) =
        Real.exp ((L:ℝ)*(t*a-2*t^2))^2 := by
          rw [←Real.exp_add,←Real.exp_nat_mul]
          congr 1
          dsimp [t]
          ring
    _ ≤ _ := chain.trans (mul_le_mul_of_nonneg_right amp en)

end Arxiv.id2303_01089.LacunaryEnergy
end

/- Interpolate exponential growth on geometric cutoffs to every physical cutoff. -/
noncomputable section
open MeasureTheory Finset Real
namespace Arxiv.id2303_01089.LacunaryEnergy

theorem energy_mono (μ : Measure UnitAddCircle) : Monotone (energy μ) := by
  intro n N h
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  intro k hk
  simp only [mem_Icc] at hk ⊢
  exact ⟨by omega, by omega⟩

theorem all_cutoffs {E : ℕ → ℝ} (mono : Monotone E) {M b : ℕ} (hM : 0<M) (hb : 1<b)
    {d : ℝ} (hd : 0≤d) (growth : ∀ L : ℕ,Real.exp ((L:ℝ)*d) ≤ E (M*b^L))
    {N : ℕ} (hN : M≤N) :
    ((N:ℝ)/((M:ℝ)*b))^(d/Real.log b) ≤ E N := by
  let L := Nat.log b (N/M)
  have posQ : 0<N/M := (Nat.le_div_iff_mul_le hM).mpr (by simpa using hN)
  have lower : M*b^L≤N := calc
    M*b^L ≤ M*(N/M) := Nat.mul_le_mul_left _ (Nat.pow_log_le_self b posQ.ne')
    _ ≤ N := by rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have upper : N<b^(L+1)*M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_pow_succ_log_self hb _)
  have up : (N:ℝ)/((M:ℝ)*b) ≤ (b:ℝ)^L := by
    apply (div_le_iff₀ (by positivity)).mpr
    have u : (N:ℝ) ≤ (b:ℝ)^(L+1)*M := by exact_mod_cast upper.le
    rw [pow_succ] at u
    linarith only [u,show (b:ℝ)^L*b*M=(b:ℝ)^L*(M*b) by ring]
  have hb' : 1<(b:ℝ) := by exact_mod_cast hb
  have logpos := Real.log_pos hb'
  calc
    _ ≤ ((b:ℝ)^L)^(d/Real.log b) := Real.rpow_le_rpow (by positivity) up (div_nonneg hd logpos.le)
    _ = Real.exp ((L:ℝ)*d) := by
      rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
      congr 1
      field_simp
    _ ≤ E N := (growth L).trans (mono lower)

end Arxiv.id2303_01089.LacunaryEnergy
end

#print axioms Arxiv.id2303_01089.LacunaryEnergy.energy_nonneg
#print axioms Arxiv.id2303_01089.LacunaryEnergy.finite_spectrum
#print axioms Arxiv.id2303_01089.LacunaryEnergy.riesz_energy
#print axioms Arxiv.id2303_01089.LacunaryEnergy.choose_phase
#print axioms Arxiv.id2303_01089.LacunaryEnergy.invariant_tilt
#print axioms Arxiv.id2303_01089.LacunaryEnergy.geometric_energy
#print axioms Arxiv.id2303_01089.LacunaryEnergy.energy_mono
#print axioms Arxiv.id2303_01089.LacunaryEnergy.all_cutoffs
