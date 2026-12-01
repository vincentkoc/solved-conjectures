import Green51IteratedPlaneCertificates
import Green51EvenPlaneQuotients
import Green51SubcriticalPowerBudgets
import Green51PrescribedDirectionEdits

/-! # Square-root size for every fixed subcritical omission exponent -/

open scoped Pointwise

open Finset Filter Green33BinaryDirections
open scoped Classical Pointwise Topology

namespace Green51RepeatedAxes

theorem cube_power (n k : ℕ) (dim : 0 < n) (kp : 0 < k) (D : Finset (Cube n)) (zero : 0 ∉ D)
    (sparse : D.card^k ≤ (2^((n+1)/2))^(k-1)) (scale : (24*k)^(3*k) < 2^((n+1)/2)) :
    ∃ W : Finset (Cube n),W+W=Dᶜ ∧ W.card ≤ 6*k*2^((n+1)/2) := by
  classical
  let m := (n+1)/2
  let r := n%2
  have pos : 0 < m := by dsimp [m];omega
  have dims : n+r=2*m := by dsimp [m,r];omega
  have pr : 2^r ≤ 2 := (Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 1 by dsimp [r];omega)).trans_eq (by decide)
  apply project_cube pos dims D zero
  intro T nz card
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have sz : Fintype.card K = 2^m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m pos.ne')
  have inf : T.card ≤ 2*D.card := by rw [card,mul_comm 2];exact Nat.mul_le_mul_left _ pr
  obtain ⟨W,eq,cost⟩ := repeated_plane T nz (3*k) (by rw [sz];exact power_budget kp inf sparse scale)
  refine ⟨W,fun z => (show z ∈ W+W ↔ z ∈ Tᶜ by rw [eq]).trans mem_compl,?_⟩
  rw [sz] at cost
  change W.card ≤ 6*k*2^m
  exact cost.trans_eq (by ring)

theorem uniform_edits (k : ℕ) (kp : 0 < k) :
    ∀ᶠ n : ℕ in atTop,∀ D A : Finset (Cube n),0 ∉ D → D.card^k ≤ (2^((n+1)/2))^(k-1) →
      Disjoint (A+A) D → ∃ C : Finset (Cube n),C+C=Dᶜ ∧
        (A \ C).card+(C \ A).card ≤ (D.card+1)*(6*k*2^((n+1)/2)) := by
  filter_upwards [eventually_ge_atTop (2*((24*k)^(3*k)+1))] with n hn
  intro D A zero sparse safe
  have hi : (24*k)^(3*k) < 2^((n+1)/2) := by
    have p := Nat.lt_two_pow_self (n := (n+1)/2)
    omega
  obtain ⟨W,eq,cost⟩ := cube_power n k (by omega) kp D zero sparse hi
  obtain ⟨C,hit,del,ins⟩ := Green51ExactMasks.edit_with_certificate cube_two D A W safe eq
  refine ⟨C,hit,?_⟩
  calc _ ≤ D.card*W.card+W.card := Nat.add_le_add del ins
       _ = (D.card+1)*W.card := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ cost

theorem optimal_order {ε : ℝ} (pos : 0 < ε) (half : ε ≤ 1/2) :
    ∃ C : ℕ,∀ᶠ n : ℕ in atTop,∀ D : Finset (Cube n),0 ∉ D →
      (D.card : ℝ) ≤ ((2 : ℝ)^n)^(1/2-ε) →
      ∃ W : Finset (Cube n),W+W=Dᶜ ∧ W.card ≤ C*2^((n+1)/2) ∧
        2^n-D.card ≤ W.card^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*ε))
  have prod : 1 < (k : ℝ)*(2*ε) := (div_lt_iff₀ (by positivity)).mp hk
  have kp : 0 < k := by
    by_contra! h
    have kz : k=0 := by omega
    norm_num [kz] at prod
  refine ⟨6*k,?_⟩
  filter_upwards [eventually_ge_atTop (2*((24*k)^(3*k)+1))] with n hn
  intro D zero bd
  let m := (n+1)/2
  have dim : n ≤ 2*m := by dsimp [m];omega
  have q : 1 ≤ (2 : ℝ)^m := one_le_pow₀ (by norm_num)
  have orig : (2 : ℝ)^n ≤ ((2 : ℝ)^m)^2 := by
    rw [←pow_mul,Nat.mul_comm m 2]
    exact pow_le_pow_right₀ (by norm_num) dim
  have power : (D.card : ℝ)^k ≤ ((2 : ℝ)^m)^(k-1) := by
    have kcast : ((k-1 : ℕ) : ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    calc _ ≤ ((((2 : ℝ)^m)^2)^(1/2-ε : ℝ))^k :=
            pow_le_pow_left₀ (by positivity) (bd.trans (Real.rpow_le_rpow (by positivity) orig (by linarith))) _
         _ = ((2 : ℝ)^m)^((2:ℝ)*(1/2-ε)*(k:ℝ)) := by
            rw [Real.rpow_mul (by positivity),Real.rpow_mul (by positivity)]
            simp only [Real.rpow_natCast,Real.rpow_two]
         _ ≤ ((2 : ℝ)^m)^((k-1 : ℕ) : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le q
            rw [kcast]
            nlinarith
         _ = _ := Real.rpow_natCast _ _
  have sp : D.card^k ≤ (2^m)^(k-1) := by exact_mod_cast power
  have scale : (24*k)^(3*k) < 2^m := by
    have l := Nat.lt_two_pow_self (n := m)
    dsimp only [m] at *
    omega
  obtain ⟨W,eq,cost⟩ := cube_power n k (by omega) kp D zero sp scale
  refine ⟨W,eq,cost,?_⟩
  have bound : (W+W).card ≤ W.card*W.card := Finset.card_add_le
  rwa [eq,card_compl,cube_card,←pow_two] at bound

end Green51RepeatedAxes

#print axioms Green51RepeatedAxes.cube_power
#print axioms Green51RepeatedAxes.uniform_edits
#print axioms Green51RepeatedAxes.optimal_order
