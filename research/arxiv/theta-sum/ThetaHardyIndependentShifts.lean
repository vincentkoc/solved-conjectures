import ThetaHardyPrimeDamping

/-! Iterated finite means for translations at an arbitrary list of prime moduli. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyIndependentShifts
open ThetaHardyPrimeDamping ThetaHardyPrimeOrbitMean ThetaHardyPrimeLinearization
abbrev Prime := {p : ℕ // p.Prime}

lemma cmean_mul {p : ℕ} (hp : p.Prime) (a : ℂ) (f : (ZMod p)ˣ → ℂ) :
    cmean hp (fun i => a*f i)=a*cmean hp f := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [cmean,←mul_sum,Complex.real_smul]
  ring

lemma cmean_sub {p : ℕ} (hp : p.Prime) (f g : (ZMod p)ˣ → ℂ) :
    cmean hp (fun i => f i-g i)=cmean hp f-cmean hp g := by
  let : Fact p.Prime := ⟨hp⟩
  simp [cmean,sum_sub_distrib,smul_sub]

lemma cmean_le {p : ℕ} (hp : p.Prime) (f : (ZMod p)ˣ → ℂ) {B : ℝ} (bound : ∀ i,‖f i‖≤B) :
    ‖cmean hp f‖≤B := by
  let : Fact p.Prime := ⟨hp⟩
  have H := (norm_sum_le (s:=univ) (f:=f)).trans (sum_le_sum (fun i _ => bound i))
  rw [sum_const,card_univ,nsmul_eq_mul,size] at H
  rw [cmean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (den hp))]
  calc _ ≤ ((p:ℝ)-1)⁻¹*(((p:ℝ)-1)*B) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (den hp).le)
       _ = B := by field_simp [(den hp).ne']

def draw : List Prime → (List Choice → ℂ) → ℂ
  | [],f => f []
  | p::l,f => cmean p.2 (fun v => draw l (fun s => f (⟨p.1,p.2,v⟩::s)))

theorem linear (l : List Prime) (a : ℂ) (f : List Choice → ℂ) :
    draw l (fun s => a*f s)=a*draw l f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih => simp only [draw,ih,cmean_mul]

theorem subtract (l : List Prime) (f g : List Choice → ℂ) :
    draw l (fun s => f s-g s)=draw l f-draw l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons p l ih => simp only [draw,ih,cmean_sub]

theorem norm_bound (l : List Prime) (f : List Choice → ℂ) {B : ℝ}
    (h : ∀ s : List Choice,s.map Choice.prime=l.map Subtype.val → ‖f s‖≤B) :
    ‖draw l f‖≤B := by
  induction l generalizing f with
  | nil => exact h [] rfl
  | cons p l ih =>
    apply cmean_le
    intro v
    exact ih _ (fun s hs => h _ (by simp only [List.map_cons,hs]))

def single (f : Choice → ℂ) (p : Prime) := cmean p.2 (fun v => f ⟨p.1,p.2,v⟩)
theorem multiply (l : List Prime) (f : Choice → ℂ) :
    draw l (fun s => (s.map f).prod)=(l.map (single f)).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [draw,List.map_cons,List.prod_cons,linear,ih]
    have h := cmean_mul p.2 (l.map (single f)).prod (fun v => f ⟨p.1,p.2,v⟩)
    simpa only [mul_comm (l.map (single f)).prod,single] using h

#print axioms norm_bound
#print axioms multiply
end Arxiv.«2501.03234».ThetaHardyIndependentShifts
