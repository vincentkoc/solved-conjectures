import Green51ReciprocalCharacterSlice
import Green51KloostermanScaling

/-! # Simultaneous equations on the graph of inversion -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [Fintype (Module.Dual F G)]

noncomputable def zeros (A C D : K →ₗ[F] G) : ℕ := by
  classical
  exact (univ.filter (fun p : Kˣ×K => equation A C D p=0)).card

theorem count_by_characters (A C D : K →ₗ[F] G) :
    (Fintype.card (Module.Dual F G) : ℤ)*(zeros A C D : ℤ)=∑ l,characterSum A C D l := by
  classical
  simp_rw [characterSum]
  rw [sum_comm]
  simp only [dual_delta]
  simp [zeros,sum_ite,mul_comm]

theorem simultaneous_lower (A C D : K →ₗ[F] G) {B : ℤ} (nn : 0≤B)
    (lb : ∀ f : K×K,f≠0 → -B ≤ kloosterman f) :
    (Fintype.card Kˣ : ℤ)*(Fintype.card K : ℤ) ≤ (Fintype.card (Module.Dual F G) : ℤ)*
      ((zeros A C D : ℤ)+(Fintype.card K : ℤ)*B) := by
  classical
  let q : ℤ := Fintype.card K
  let u : ℤ := Fintype.card Kˣ
  have hq : 0≤q := by dsimp [q];positivity
  have hu : 0≤u := by dsimp [u];positivity
  have all (f : K×K) : -B≤kloosterman f := by
    by_cases e : f=0
    · subst f
      simp [kloosterman,charPair,additive,sign_zero]
      omega
    · exact lb f e
  have each (l : Module.Dual F G) :
      (if l=0 then u*q else 0) ≤ characterSum A C D l+q*B := by
    by_cases e : l=0
    · simp [e,trivial_character,u,q,mul_nonneg hq nn]
    rw [if_neg e]
    obtain ⟨a,c,d,value⟩ := standardized A C D l
    rw [value]
    by_cases hc : c=0
    · rw [if_pos hc]
      have h := mul_le_mul_of_nonneg_right (all (a,d)) hq
      change 0 ≤ kloosterman (a,d)*q+q*B
      linarith
    · simp [hc,mul_nonneg hq nn]
  have total := Finset.sum_le_sum (s := univ) (fun l _ => each l)
  rw [sum_add_distrib,←count_by_characters] at total
  simpa [u,q,mul_add] using total

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.count_by_characters
#print axioms Green51QuarticGraphs.simultaneous_lower
