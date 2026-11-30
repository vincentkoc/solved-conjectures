import LawtonBoxCharacters

/-! Finite linear combinations of characters with bounded integer frequencies. -/

open MeasureTheory Finset Complex
open scoped ComplexConjugate

namespace MultivariableMahlerMeasure.Quantitative

variable {n : ℕ}

inductive Band (B : ℕ) : ((Fin n → ℝ) → ℂ) → Prop where
  | freq (s : Fin n → ℤ) (bounded : ∀ j, |s j| ≤ (B:ℤ)) : Band B (wave s)
  | add {f g} : Band B f → Band B g → Band B (f+g)
  | scale (c : ℂ) {f} : Band B f → Band B (c • f)

theorem wave_add (s v : Fin n → ℤ) : wave (s+v) = wave s * wave v := by
  funext θ
  simp only [wave, Pi.mul_apply, Pi.add_apply, tone, Int.cast_add, add_mul,
    Complex.exp_add, Finset.prod_mul_distrib]

theorem wave_zero : wave (0 : Fin n → ℤ) = 1 := by
  funext θ
  simp [wave,tone]

theorem wave_conj (s : Fin n → ℤ) :
    (fun θ => conj (wave s θ)) = wave (-s) := by
  funext θ
  simp [wave,tone,← Complex.exp_conj, map_ofNat]

theorem Band.mono {a b : ℕ} (hab : a≤b) {f : (Fin n → ℝ) → ℂ} (hf : Band a f) : Band b f := by
  induction hf with
  | freq s hs => exact .freq s fun j => (hs j).trans (by exact_mod_cast hab)
  | add _ _ ih ig => exact .add ih ig
  | scale c _ ih => exact .scale c ih

theorem Band.const (B : ℕ) (c : ℂ) : Band B (fun _ : Fin n → ℝ => c) := by
  have h := Band.freq (n := n) (B := B) 0 (by simp)
  rw [wave_zero] at h
  simpa [Pi.smul_def, smul_eq_mul] using h.scale c

private theorem wave_mul_band {a b : ℕ} (s : Fin n → ℤ) (hs : ∀ j, |s j| ≤ (a:ℤ))
    {g : (Fin n → ℝ) → ℂ} (hg : Band b g) : Band (a+b) (wave s*g) := by
  induction hg with
  | freq v hv =>
    rw [← wave_add]
    exact .freq (s+v) fun j => (abs_add_le (s j) (v j)).trans (by exact_mod_cast add_le_add (hs j) (hv j))
  | add _ _ ih ik => rw [mul_add]; exact .add ih ik
  | scale c _ ih => rw [mul_smul_comm]; exact .scale c ih

theorem Band.mul {a b : ℕ} {f g : (Fin n → ℝ) → ℂ} (hf : Band a f) (hg : Band b g) :
    Band (a+b) (f*g) := by
  induction hf with
  | freq s hs => exact wave_mul_band s hs hg
  | add _ _ ih ik => rw [add_mul]; exact .add ih ik
  | scale c _ ih => rw [smul_mul_assoc]; exact .scale c ih

theorem Band.conjugate {b : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Band b f) :
    Band b (fun θ => conj (f θ)) := by
  induction hf with
  | freq s hs => rw [wave_conj]; exact .freq (-s) fun j => by simpa using hs j
  | add _ _ ih ig => simpa [Pi.add_def] using ih.add ig
  | scale c _ ih => simpa [Pi.smul_def,smul_eq_mul] using ih.scale (conj c)

theorem Band.pow {b : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Band b f) (k : ℕ) :
    Band (k*b) (f^k) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.zero_mul]
    exact Band.const (n := n) 0 1
  | succ k ih => simpa [Nat.succ_mul,pow_succ] using ih.mul hf

theorem Band.continuous {B : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Band B f) : Continuous f := by
  induction hf with
  | freq s hs => unfold wave tone; fun_prop
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact continuous_const.smul ih

theorem Band.transfer {B : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : Band B f)
    (r : Fin n → ℤ) (hr : HasNoShortRelation B r) :
    (∫ t in Set.Icc (0:ℝ) 1, f (fun j => (r j:ℝ)*t)) = ∫ θ in Set.Icc (0:Fin n → ℝ) 1, f θ := by
  have linear : Continuous (fun t : ℝ => fun j => (r j:ℝ)*t) := by fun_prop
  induction hf with
  | freq s hs => exact wave_transfer r hr s hs
  | @add f g hf hg ih ig =>
    have li {u : (Fin n → ℝ) → ℂ} (hu : Continuous u) :
        IntegrableOn (fun t : ℝ => u (fun j => (r j:ℝ)*t)) (Set.Icc 0 1) :=
      (hu.comp linear).continuousOn.integrableOn_compact isCompact_Icc
    have ci {u : (Fin n → ℝ) → ℂ} (hu : Continuous u) :
        IntegrableOn u (Set.Icc (0:Fin n → ℝ) 1) :=
      hu.continuousOn.integrableOn_compact isCompact_Icc
    simp only [Pi.add_apply]
    rw [integral_add (li hf.continuous) (li hg.continuous),
      integral_add (ci hf.continuous) (ci hg.continuous),ih,ig]
  | scale c hf ih => simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,ih]

#print axioms MultivariableMahlerMeasure.Quantitative.Band.mul
#print axioms MultivariableMahlerMeasure.Quantitative.Band.transfer

end MultivariableMahlerMeasure.Quantitative
