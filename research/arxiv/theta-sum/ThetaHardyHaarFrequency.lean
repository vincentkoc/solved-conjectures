import ThetaHardyOrbitProduct

/-! Finite independent translations bound the characteristic function of the Haar Hardy mark. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace Arxiv.«2501.03234».ThetaHardyHaarFrequency
open ThetaHardyIndependentShifts ThetaHardyPrimeDamping ThetaHardyPrimeLinearization
open ThetaHardyOrbitProduct ThetaHardyPrimeOrbitMean ThetaHardyOrbitDisplacement
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyFlipTerms

lemma const_mean {p : ℕ} (hp : p.Prime) (c : ℂ) : cmean hp (fun _ => c)=c := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [cmean,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,size,
    inv_mul_cancel₀ (den hp).ne',one_smul]

lemma const_draw (l : List Prime) (c : ℂ) : draw l (fun _ => c)=c := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [draw,ih,const_mean]

lemma integrate (l : List Prime) (f : List Choice → G → ℂ) (hi : ∀ s,Integrable (f s) haar) :
    Integrable (fun x => draw l (fun s => f s x)) haar ∧
    (∫ x,draw l (fun s => f s x) ∂haar)=draw l (fun s => ∫ x,f s x ∂haar) := by
  induction l generalizing f with
  | nil => exact ⟨hi [],rfl⟩
  | cons p l ih =>
    let : Fact p.1.Prime := ⟨p.2⟩
    let F (v : (ZMod p.1)ˣ) (x : G) := draw l (fun s => f (⟨p.1,p.2,v⟩::s) x)
    have I (v : (ZMod p.1)ˣ) := ih (fun s => f (⟨p.1,p.2,v⟩::s)) (fun s => hi _)
    have integrableF (v : (ZMod p.1)ˣ) : Integrable (F v) haar := (I v).1
    constructor
    · change Integrable (fun x : G => ((p.1:ℝ)-1)⁻¹ • (∑ v,F v x)) haar
      exact (integrable_finsetSum (f:=F) univ (fun v _ => integrableF v)).smul (((p.1:ℝ)-1)⁻¹)
    · change (∫ x,((p.1:ℝ)-1)⁻¹ • (∑ v,F v x) ∂haar)=_
      rw [integral_smul,integral_finsetSum (f:=F) _ (fun v _ => integrableF v)]
      simp only [F,(fun v => (I v).2)]
      rfl

def frequency (d t : ℝ) := ∫ x, wave (t*mark d x) ∂haar

theorem bound {d z t ρ : ℝ} (hd : 0<d) (hz : 0≤z) (ht : 0≤t) (hρ : 0≤ρ)
    (l : List Prime) (nodup : (l.map Subtype.val).Nodup) (small : ∀ p∈l,scale p.1 d≤z)
    (damp : ∀ x p,p∈l → ‖single (fun c => wave (t*displacement d x c)) p‖≤ρ) :
    ‖frequency d t‖≤ρ^l.length+t*(budget d*z^2*l.length^2) := by
  have cont : Continuous (fun x : G => wave (t*mark d x)) := by
    change Continuous (fun x : G => Complex.exp (((t*mark d x:ℝ):ℂ)*Complex.I))
    have hmark := continuous_mark hd
    fun_prop
  let f (s : List Choice) (x : G) := direct d t x s
  have base : Integrable (fun x : G => wave (t*mark d x)) haar :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (s : List Choice) : Integrable (f s) haar := by
    change Integrable ((fun x : G => wave (t*mark d x)) ∘ (fun x => joint s*x)) haar
    exact (measurePreserving_mul_left haar (joint s)).integrable_comp_of_integrable base
  have I := (integrate l f hi).2
  have inv (s : List Choice) : (∫ x,f s x ∂haar)=frequency d t :=
    integral_mul_left_eq_self (fun x => wave (t*mark d x)) (joint s)
  simp_rw [inv] at I
  rw [const_draw] at I
  rw [←I]
  apply (norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall (fun x =>
    estimate hd hz ht hρ l nodup small x (damp x)))).trans_eq
  simp

#print axioms integrate
#print axioms bound
end Arxiv.«2501.03234».ThetaHardyHaarFrequency
