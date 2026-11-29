import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! At least one fiber of any nonzero sign pattern has Fourier amplitude
at least one. This supplies a coordinate for counting possible sizes. -/
namespace Green33CoreSpectrum
open Finset
open scoped Classical
variable {K:Type*} [AddCommGroup K] [Fintype K]

abbrev Freq (K:Type*) [AddCommGroup K] := {χ:AddChar K ℂ // χ≠0}

noncomputable def mask (σ:Freq K→ℝ) (a:K) : ℂ :=
  ∑ j:Freq K,j.val (-a)*(σ j:ℂ)

/-- A sign pattern on nontrivial characters cannot cancel at every fiber. -/
theorem large_mask (σ:Freq K→ℝ) (unit:∀ j,σ j=1 ∨ σ j= -1) (k:Freq K) :
    ∃ a:K,1≤‖mask σ a‖ := by
  classical
  have ortho (j:Freq K) : (∑ a:K,k.val a*j.val (-a))=
      if k=j then (Fintype.card K:ℂ) else 0 := by
    calc
      _ = ∑ a:K,(k.val-j.val) a := rfl
      _ = _ := by
        rw [AddChar.sum_eq_ite]
        by_cases eq:k=j
        · simp [eq]
        · have ne:k.val≠j.val := fun h=>eq (Subtype.ext h)
          simp [eq,sub_ne_zero.mpr ne]
  have main : (∑ a:K,k.val a*mask σ a)=(Fintype.card K:ℂ)*σ k := by
    unfold mask
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [←mul_assoc,←sum_mul,ortho,ite_mul,zero_mul]
    simp
  by_contra! bad
  have sumcap:=norm_sum_le (univ:Finset K) (fun a=>k.val a*mask σ a)
  rw [main] at sumcap
  have top:=sum_lt_sum_of_nonempty (s:=(univ:Finset K)) univ_nonempty (fun a _=>
    show ‖k.val a*mask σ a‖<(1:ℝ) by simpa using bad a)
  have pos:(0:ℝ)≤Fintype.card K := Nat.cast_nonneg _
  rcases unit k with h|h <;> simp [h] at sumcap top <;> linarith


/-- Fiber error after recombining uniformly accurate real character data. -/
theorem mask_error (x σ v:Freq K→ℝ) (s e:ℝ) (pt:∀ j,|x j-σ j*s-v j|≤e) (a:K) :
    ‖mask x a-(s:ℂ)*mask σ a-mask v a‖≤(Fintype.card (Freq K):ℝ)*e := by
  let err (j:Freq K):ℝ:=x j-σ j*s-v j
  have eq:mask x a-(s:ℂ)*mask σ a-mask v a=mask err a := by
    dsimp only [mask,err]
    rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    push_cast
    ring
  rw [eq]
  refine (norm_sum_le ..).trans ?_
  have sum:=sum_le_sum (s:=univ) (fun j _=>show ‖j.val (-a)*(err j:ℂ)‖≤e by
    rw [norm_mul,AddChar.norm_apply,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact pt j)
  simpa [nsmul_eq_mul] using sum

/-- Signs and their halves give uniform upper bounds for the amplitudes.
The estimate also controls the shift in the square approximation. -/
theorem mask_bound (v:Freq K→ℝ) (M:ℝ) (bd:∀ j,|v j|≤M) (a:K) :
    ‖mask v a‖≤(Fintype.card (Freq K):ℝ)*M := by
  refine (norm_sum_le ..).trans ?_
  have sum:=sum_le_sum (s:=univ) (fun j _=>show ‖j.val (-a)*(v j:ℂ)‖≤M by simpa using bd j)
  simpa [nsmul_eq_mul] using sum

#print axioms mask_error
#print axioms mask_bound

#print axioms large_mask
end Green33CoreSpectrum
