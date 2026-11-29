import Green53CriticalHalfMasks

/-! # A positive proportion of frames with a successful critical quotient -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2

theorem critical_first {n l K m : ℕ} (len : n=l+K) (room : m+m≤n)
    (S : Fin K→Finset (Cube K)) (g : Fin K→Fin m→Cube K)
    (half : ∀ i,2*(S i).card=Fintype.card (Cube K)) (zero : ∀ i,0∈S i)
    (inside : ∀ i j,g i j∈S i) (onto : ∀ i,Function.Surjective (combine (g i)))
    (e : Cube n≃ₗ[F] Cube K×Cube l) :
    ((1/(2:ℝ)^K)^(m+m))^K/(2^K)^K ≤ ∑ f : Fin l→Cube K,mass (frame_test S e f) := by
  let M := (2:ℝ)^K
  let C := (1/M)^(m+m)
  have pos : 0<M := by dsimp [M]; positivity
  have msize : (Fintype.card (Cube K):ℝ)=M := by simp [M,Fintype.card_pi,ZMod.card]
  have one (i : Fin K) : C*(1/2:ℝ)^n ≤ mass (closed_mask (n:=n) (S i)) := by
    have b := padded_mass room (S i) (half i) (zero i) (g i) (inside i) (onto i)
    have c : 0<((S i).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨0,zero i⟩
    have le : ((S i).card:ℝ)≤M := by rw [←msize]; exact_mod_cast (S i).card_le_univ
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le c le) _) (by positivity)).trans b
  have lows (f : Fin l→Cube K) : (C*(1/2:ℝ)^n)^K≤ mass (frame_test S e f) := by
    have p := prod_le_prod (s:=(univ:Finset (Fin K))) (f:=fun _ => C*(1/2:ℝ)^n)
      (fun _ _ => by dsimp [C,M]; positivity) (fun i _ => one i)
    simpa only [prod_const,card_univ,Fintype.card_fin] using p.trans (frame_test_lower S e f)
  have tot := sum_le_sum (s:=(univ:Finset (Fin l→Cube K))) (fun f _ => lows f)
  simp only [sum_const,card_univ,Fintype.card_pi,prod_const,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,ZMod.card,Nat.cast_ofNat] at tot
  apply le_trans _ tot
  change C^K/M^K ≤ M^l*(C*(1/2:ℝ)^n)^K
  have switch : ((1/2:ℝ)^n)^K=(1/M)^n := by
    dsimp [M]; rw [div_pow,one_pow,div_pow,one_pow,div_pow,one_pow]; simp only [←pow_mul,Nat.mul_comm n K]
  rw [mul_pow,switch,len,pow_add,div_pow,div_pow,one_pow,one_pow]
  field_simp [pos.ne'] <;> exact le_rfl

theorem witness_fraction {n l K m : ℕ} (len : n=l+K) (room : m+m≤n)
    (S : Fin K→Finset (Cube K)) (g : Fin K→Fin m→Cube K) (bal : balanced_product S)
    (half : ∀ i,2*(S i).card=Fintype.card (Cube K)) (zero : ∀ i,0∈S i)
    (inside : ∀ i j,g i j∈S i) (onto : ∀ i,Function.Surjective (combine (g i)))
    (e : Cube n≃ₗ[F] Cube K×Cube l) :
    (((1/(2:ℝ)^K)^(m+m))^K/(2^K)^K)^2/(4^K*Fintype.card (Submodule F (Cube K))) ≤
      mass (fun b => ∃ f,frame_test S e f b) := by
  let A := fun f : Fin l→Cube K => frame_test S e f
  have first := critical_first len room S g half zero inside onto e
  have second := critical_second (by omega : l≤n) S e bal
  have cs := trial_witness_mass A
  have bound := (sq_le_sq' (by have v := sum_nonneg (s:=(univ:Finset (Fin l→Cube K))) (fun f _ => mass_nonneg (A f)); dsimp [A] at v; linarith [show 0≤((1/(2:ℝ)^K)^(m+m))^K/(2^K)^K by positivity]) first).trans cs
  apply (div_le_iff₀ (by positivity)).mpr
  exact bound.trans (mul_le_mul_of_nonneg_left second (mass_nonneg _))

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.critical_first
#print axioms Green53CriticalPairCodimension.witness_fraction
