import Erdos478ModularProgressionCertificate
import Erdos478PrimeSpacingBudget

/-! Summing prime divisors over a two-dimensional box of integer coefficients. -/
namespace Erdos478.ProgressionErasures
open Finset Real MvPolynomial
noncomputable section

abbrev BinaryForm := MvPolynomial (Fin 2) ℤ

def Restricted (P : BinaryForm) : Prop := ∀ a b : ℤ,a+b≠0 → eval ![a,b] P≠0

def Obstructed (P : BinaryForm) (p H : ℕ) : Prop :=
  ∃ a b : ℤ,a.natAbs≤H ∧ b.natAbs≤H ∧ a+b≠0 ∧ p∣(eval ![a,b] P).natAbs

theorem obstruction_mono {P : BinaryForm} {p h H : ℕ} (le : h≤H) (bad : Obstructed P p h) :
    Obstructed P p H := by
  obtain ⟨a,b,ha,hb,nz,dv⟩ := bad
  exact ⟨a,b,ha.trans le,hb.trans le,nz,dv⟩

def box (H : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(H:ℤ)) H) ×ˢ (Icc (-(H:ℤ)) H)

def value (P : BinaryForm) (ab : ℤ × ℤ) : ℕ :=
  if ab.1+ab.2=0 then 1 else (eval ![ab.1,ab.2] P).natAbs

def modulus (P : BinaryForm) (H : ℕ) := ∏ ab∈box H,value P ab

theorem positive_modulus {P : BinaryForm} (good : Restricted P) (H : ℕ) : 0<modulus P H := by
  apply Finset.prod_pos
  intro ab _
  unfold value
  split
  · decide
  · exact Int.natAbs_pos.mpr (good ab.1 ab.2 ‹_›)

theorem divides_modulus {P : BinaryForm} {p H : ℕ} (bad : Obstructed P p H) : p∣modulus P H := by
  obtain ⟨a,b,ha,hb,nz,dvd⟩ := bad
  have inside : (a,b)∈box H := by
    simp only [box,mem_product,mem_Icc]
    omega
  apply dvd_trans (b:=value P (a,b)) _ (dvd_prod_of_mem _ inside)
  simpa only [value,if_neg nz] using dvd

/-- Any fixed integral coefficient form with no vanishing off the diagonal
has total prime-divisor weight bounded by the earlier one-dimensional budget
evaluated at the square of the index span. -/
theorem box_prime_weight {P : BinaryForm} (good : Restricted P) :
    ∃ K : ℕ, ∀ H (B : Finset ℕ), (∀ p∈B,p.Prime ∧ Obstructed P p H) →
      ∑ p∈B,log p ≤ PrimeSpacing.budget K (H^2) := by
  obtain ⟨C,n,height⟩ := polynomial_height P
  let K := max C (8*(n+1))+1
  refine ⟨K,?_⟩
  intro H B hB
  have pos := positive_modulus good H
  apply (PrimeSpacing.divisor_weights B pos (fun p hp => ⟨(hB p hp).1,divides_modulus (hB p hp).2⟩)).trans
  let S := H^2
  let T := S+K+2
  have hp : H≤S := by dsimp [S];nlinarith [Nat.zero_le ((H-1)^2)]
  have hk : C≤K := by dsimp [K];omega
  have ht : H+1≤T := by dsimp [T];omega
  have upper (ab : ℤ × ℤ) (hab : ab∈box H) : value P ab≤T^(n+1) := by
    unfold value
    split
    · exact Nat.one_le_pow _ _ (by dsimp [T];omega)
    · obtain ⟨⟨lo,hi⟩,⟨lo',hi'⟩⟩ := (mem_product.mp hab).imp mem_Icc.mp mem_Icc.mp
      have bound (i : Fin 2) : (![ab.1,ab.2] i).natAbs≤H := by fin_cases i <;> simp <;> omega
      apply (height H _ bound).trans
      rw [pow_succ']
      exact Nat.mul_le_mul (by dsimp [T];omega) (Nat.pow_le_pow_left ht _)
  have count : (box H).card=(2*H+1)^2 := by
    simp only [box,card_product,Int.card_Icc,pow_two]
    congr 1 <;> omega
  have lim : modulus P H ≤ (T^(n+1))^(box H).card := by
    simpa only [modulus,prod_const] using prod_le_prod' (s:=box H) upper
  have z := Real.log_le_log (Nat.cast_pos.mpr pos) (show (modulus P H:ℝ)≤(T^(n+1))^(box H).card by exact_mod_cast lim)
  rw [Real.log_pow,Real.log_pow,count] at z
  have size : (2*H+1)^2*(n+1)≤(S+1)*K^4 := by
    have sq : (2*H+1)^2≤8*(S+1) := by dsimp [S];nlinarith
    have power : 8*(n+1)≤K^4 := (show 8*(n+1)≤K by dsimp [K];omega).trans (Nat.le_self_pow (by decide) _)
    calc
      _ ≤ 8*(S+1)*(n+1) := Nat.mul_le_mul_right _ sq
      _ = (S+1)*(8*(n+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ power
  have nl : 0≤log (T:ℝ) := log_nonneg (by exact_mod_cast (by dsimp [T];omega : 1≤T))
  unfold PrimeSpacing.budget
  push_cast at z ⊢
  have step := mul_le_mul_of_nonneg_right (show (((2*H+1)^2*(n+1):ℕ):ℝ)≤((S+1)*K^4:ℕ) by exact_mod_cast size) nl
  push_cast at step
  dsimp [T,S] at z step
  push_cast at z step
  linarith only [z,step]

#print axioms box_prime_weight
end
end Erdos478.ProgressionErasures
