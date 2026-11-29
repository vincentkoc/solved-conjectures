import ThetaShortPrimeOrthogonality

/-! At a prime, short squared character polynomials have their exact integer product diagonal. -/
namespace Arxiv.«2501.03234».ThetaShortPrimeDiagonal
open Finset Filter ThetaHarmonicProductGrid ThetaPrimitiveMomentLower ThetaShortPrimeOrthogonality
open ThetaCharacterPolynomialEnergy ThetaShortPrimitiveFourth ThetaConductorHarmonicTail
noncomputable section

def term (i j : ℕ×ℕ) : ℝ := if label i=label j then w i*w j else 0
def diag (s : Finset (ℕ×ℕ)) : ℝ := ∑ i∈s,∑ j∈s,term i j

theorem term_nonneg (i j : ℕ×ℕ) : 0 ≤ term i j := by
  unfold term w ThetaHarmonicCollisions.coeff;split <;> positivity

theorem subset {M N : ℕ} (h : M ≤ N) : grid M⊆grid N := by
  intro i hi
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  exact mem_product.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp ha).1,(mem_Ico.mp ha).2.trans_le h⟩,
    mem_Ico.mpr ⟨(mem_Ico.mp hb).1,(mem_Ico.mp hb).2.trans_le h⟩⟩

theorem remainder {s t : Finset (ℕ×ℕ)} (h : t⊆s) : diag (s\t)+diag t ≤ diag s := by
  let z := fun i => ∑ j∈s,term i j
  have H (u : Finset (ℕ×ℕ)) (hu : u⊆s) : diag u ≤ ∑ i∈u,z i :=
    sum_le_sum (fun i _ => sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => term_nonneg i j))
  exact (add_le_add (H _ sdiff_subset) (H t h)).trans_eq (sum_sdiff h)

theorem increasing : Monotone diagonal := by
  intro M N h
  have r := remainder (subset h)
  have h0 (s : Finset (ℕ×ℕ)) : 0 ≤ diag s :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => term_nonneg i j))
  exact (le_add_of_nonneg_left (h0 _)).trans r

theorem converges : ∃ D : ℝ,Tendsto diagonal atTop (nhds D) := by
  obtain ⟨A,_,H⟩ := bounded
  exact ⟨_,tendsto_atTop_ciSup increasing ⟨A,by rintro _ ⟨n,rfl⟩;exact H n⟩⟩

variable {p : ℕ} [Fact p.Prime]

theorem exact_grid {N : ℕ} (hp : 2*N^2<p) (s : Finset (ℕ×ℕ)) (hs : s⊆grid N) :
    2*(∑ χ∈good p,‖∑ i∈s,(w i:ℂ)*χ (label i:ZMod p)‖^2)=(p.totient:ℝ)*diag s := by
  rw [identity]
  simp only [diag,mul_sum]
  apply sum_congr rfl;intro i hi
  apply sum_congr rfl;intro j hj
  have leN {x : ℕ×ℕ} (hx : x∈grid N) : label x ≤ N^2 := by
    obtain ⟨a,b⟩ := mem_product.mp hx
    exact (Nat.mul_le_mul (mem_Ico.mp a).2.le (mem_Ico.mp b).2.le).trans_eq (sq N).symm
  have h := small (p:=p) (pos (hs hi)) (pos (hs hj))
    (show label i+label j<p by have := leN (hs hi);have := leN (hs hj);omega)
  by_cases e : label i=label j
  · rw [if_pos e] at h
    have h' := congrArg Complex.re h
    simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,Complex.natCast_re] at h'
    simp only [term,if_pos e]
    linear_combination w i*w j*h'
  · rw [if_neg e] at h
    have h' := congrArg Complex.re h
    simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,Complex.zero_re] at h'
    simp only [term,if_neg e,mul_zero]
    linear_combination w i*w j*h'

theorem square_gap {M N : ℕ} (hM : 0<M) (h : M≤N) (hp : 2*N^2<p) :
    2*(∑ χ∈good p,‖shortSum N χ^2-shortSum M χ^2‖^2)
      ≤ (p.totient:ℝ)*(diagonal N-diagonal M) := by
  let s := grid N\grid M
  have hs := subset h
  have eq (χ : DirichletCharacter ℂ p) :
      shortSum N χ^2-shortSum M χ^2=∑ i∈s,(w i:ℂ)*χ (label i:ZMod p) := by
    rw [product_expansion χ (hM.trans_le h),product_expansion χ hM]
    exact (eq_sub_of_add_eq (sum_sdiff (f:=fun i => (w i:ℂ)*χ (label i:ZMod p)) hs)).symm
  simp_rw [eq]
  rw [exact_grid hp s sdiff_subset]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr (remainder hs)) (Nat.cast_nonneg _)

#print axioms converges
#print axioms exact_grid
#print axioms square_gap
end
end Arxiv.«2501.03234».ThetaShortPrimeDiagonal
