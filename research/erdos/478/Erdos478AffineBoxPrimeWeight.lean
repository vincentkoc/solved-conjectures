import Erdos478UniformEndpointPatterns
import Erdos478PrimeSpacingBudget

/-! Prime divisors of the bounded values of an integral affine obstruction
have logarithmic weight controlled by the volume of its coefficient box. -/
namespace Erdos478.AffineEndpointSets
open Finset Real MvPolynomial
open scoped Classical
noncomputable section
variable {s : ℕ}

def weightsBox (s H : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset (fun _ => Icc (-(H:ℤ)) H)

private def sample (P : Form s) (a : Fin s → ℤ) : ℕ :=
  if (∑ i,a i)=0 then 1 else (eval a P).natAbs

theorem coefficient_weight {P : Form s} (sp : 0<s) (reg : Regular P) :
    ∃ K : ℕ,∀ H (B : Finset ℕ),(∀ p∈B,p.Prime ∧ Exceptional P p H) →
      ∑ p∈B,log p≤PrimeSpacing.budget K (H^s) := by
  obtain ⟨C,n,height⟩ := ProgressionErasures.polynomial_height P
  let K := max C (3^s*(n+1))+1
  refine ⟨K,?_⟩
  intro H B hB
  let E := weightsBox s H
  let M := ∏ a∈E,sample P a
  have positive : 0<M := prod_pos (fun a _ => by
    unfold sample
    split
    · decide
    · exact Int.natAbs_pos.mpr (reg a ‹_›))
  have facts (p : ℕ) (hp : p∈B) : p.Prime ∧ p∣M := by
    obtain ⟨pr,a,short,nz,dv⟩ := hB p hp
    have inside : a∈E := Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (by have := short i;omega))
    exact ⟨pr,(show p∣sample P a by simpa only [sample,if_neg nz] using dv).trans (dvd_prod_of_mem _ inside)⟩
  apply (PrimeSpacing.divisor_weights B positive facts).trans
  let S := H^s
  let T := S+K+2
  have ht : H+1≤T := by have := Nat.le_self_pow sp.ne' H;dsimp [T,S];omega
  have hk : C≤K := by dsimp [K];omega
  have upper (a : Fin s → ℤ) (mem : a∈E) : sample P a≤T^(n+1) := by
    unfold sample
    split
    · exact Nat.one_le_pow _ _ (by dsimp [T];omega)
    · have bound (i : Fin s) : (a i).natAbs≤H := by
        have := mem_Icc.mp (Fintype.mem_piFinset.mp mem i);omega
      apply (height H _ bound).trans
      rw [pow_succ']
      exact Nat.mul_le_mul (by dsimp [T];omega) (Nat.pow_le_pow_left ht _)
  have card : E.card=(2*H+1)^s := by
    rw [show E=Fintype.piFinset (fun _ : Fin s => Icc (-(H:ℤ)) H) from rfl,Fintype.card_piFinset_const,Int.card_Icc]
    congr 1;omega
  have power : (2*H+1)^s≤3^s*(S+1) := by
    by_cases zero : H=0
    · subst H
      simp only [Nat.mul_zero,Nat.zero_add,one_pow]
      exact Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _)
    · calc
        _≤(3*H)^s := Nat.pow_le_pow_left (by omega) _
        _≤_ := by rw [mul_pow];exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have size : E.card*(n+1)≤(S+1)*K^4 := by
    rw [card]
    calc
      _ ≤ 3^s*(S+1)*(n+1) := Nat.mul_le_mul_right _ power
      _ = (S+1)*(3^s*(n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((show 3^s*(n+1)≤K by dsimp [K];omega).trans
        (Nat.le_self_pow (by decide) _))
  have lim : M≤(T^(n+1))^E.card := by simpa only [M,prod_const] using prod_le_prod' (s:=E) upper
  have z := log_le_log (Nat.cast_pos.mpr positive) (show (M:ℝ)≤(T^(n+1))^E.card by exact_mod_cast lim)
  rw [log_pow,log_pow] at z
  have nl : 0≤log (T:ℝ) := log_nonneg (by exact_mod_cast (by dsimp [T];omega : 1≤T))
  have step := mul_le_mul_of_nonneg_right (show ((E.card*(n+1):ℕ):ℝ)≤((S+1)*K^4:ℕ) by exact_mod_cast size) nl
  unfold PrimeSpacing.budget
  push_cast at z step ⊢
  dsimp [T,S] at z step
  push_cast at z step
  linarith only [z,step]

#print axioms coefficient_weight
end
end Erdos478.AffineEndpointSets
