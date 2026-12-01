import RunnerTentShift

/-! Factor the mass and each chord moment of the tent kernel along a runner orbit. -/

set_option pp.fullNames true

namespace LonelyRunnerConjecture.HalfScale

open Finset MeasureTheory

local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩

def shortBox (M : ℕ) : Finset ℤ := Icc (-(2*M)) (2*M)

def separated {k : ℕ} (v : Fin k → ℤ) (M : ℕ) : Prop :=
  ∀ a : Fin k → ℤ, (∀ i,a i∈shortBox M) → (∑ i,a i*v i)=0 → a=0

noncomputable def weight {k : ℕ} (v : Fin k → ℤ) (M : ℕ) (t : Circle) : ℝ :=
  ∏ i, ‖poly (tentRange M) (alternatingTent M) (v i) t‖^2

noncomputable def mass (M : ℕ) : ℝ := ∑ j∈tentRange M,(alternatingTent M j)^2

noncomputable def cost (M : ℕ) : ℝ :=
  ∑ j∈tentRange M,(alternatingTent M j+alternatingTent M (j-1))^2

theorem tent_differences {M : ℕ} {m n : ℤ} (hm : m∈tentRange M) (hn : n∈tentRange M) :
    m-n∈shortBox M := by
  obtain ⟨hm₀,hm₁⟩ := mem_Icc.mp hm
  obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem weight_mass {k M : ℕ} (v : Fin k → ℤ) (hf : separated v M) :
    (∫ t : Circle, weight v M t ∂AddCircle.haarAddCircle)=(mass M)^k := by
  simpa only [weight,mass,prod_const,card_univ,Fintype.card_fin] using
    product_mean_squares v (shortBox M) (mem_Icc.mpr ⟨by simp,by positivity⟩) hf
      (fun _ => tentRange M) (fun _ _ h _ h' => tent_differences h h') (fun _ => alternatingTent M)

theorem single_factor {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) (f : α → ℝ) (z : ℝ) :
    (∏ j, if j=i then z*f j else f j)=z*∏ j,f j := by
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ f (mem_univ i)]
  simp only [ite_true,eq_self,mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => if_neg (mem_erase.mp hj).1

theorem weight_chord {k M : ℕ} (v : Fin k → ℤ) (hf : separated v M) (i : Fin k) :
    (∫ t : Circle, ‖1+fourier (v i) t‖^2*weight v M t ∂AddCircle.haarAddCircle)=
      cost M*(mass M)^(k-1) := by
  classical
  let c (j : Fin k) (a : ℤ) := if j=i then alternatingTent M a+alternatingTent M (a-1)
      else alternatingTent M a
  have one (t : Circle) : ‖1+fourier (v i) t‖^2*weight v M t=
      ∏ j,‖poly (tentRange M) (c j) (v j) t‖^2 := by
    unfold weight
    rw [← single_factor i]
    apply prod_congr rfl
    intro j _
    by_cases h : j=i
    · subst j
      simp only [c,ite_true,eq_self]
      rw [← mul_pow,← norm_mul,chord_shift]
    · simp only [c,if_neg h]
  simp_rw [one]
  rw [product_mean_squares v (shortBox M) (mem_Icc.mpr ⟨by simp,by positivity⟩) hf
    (fun _ => tentRange M) (fun _ _ h _ h' => tent_differences h h')]
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [c,ite_true,eq_self]
  congr 1
  calc
    _ = ∏ _j∈univ.erase i, mass M := by
      apply prod_congr rfl
      intro j hj
      simp only [if_neg (mem_erase.mp hj).1,mass]
    _ = _ := by simp

#print axioms LonelyRunnerConjecture.HalfScale.weight_mass
#print axioms LonelyRunnerConjecture.HalfScale.weight_chord

end LonelyRunnerConjecture.HalfScale
