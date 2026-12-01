import CunninghamJonesMixedShiftCutoff
import CunninghamJonesMixedBankSeparability
import CunninghamJonesTwoSignedDiscriminants

/-! Uniform independence of all signed discriminants in the effective mixed window. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial Finset JonesEffectiveSquareGaps
open scoped Classical
noncomputable section

def multiplier (H k : ℕ) : ℤ :=
  if k%2=0 then 6*2^(H-k/2) else 48*(scale H k : ℤ)

theorem atom_specialization (H u k : ℕ) (inside : k/2≤H) :
    (normalAtom ℤ H k).eval (argument H u : ℤ)=(-3*disc u k)*(multiplier H k)^2 := by
  have splitpow : (2:ℤ)^H=2^(H-k/2)*2^(k/2) := by rw [←pow_add,Nat.sub_add_cancel inside]
  have sc : (scale H k : ℤ)=((2:ℤ)^(H-k/2))^2 := by
    simp only [scale,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4:ℤ)=2^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm]
  rw [raw_disc]
  dsimp only
  by_cases e : k%2=0
  all_goals simp [normalAtom,baseAtom,multiplier,argument,e,eval_comp,dyadic_power,
    Nat.cast_mul,Nat.cast_pow,splitpow,sc] <;> ring

theorem bank_value_nonsquare {H u : ℕ} {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k/2≤H) (large : 1024*(H+1)^2≤2*u+1) :
    ¬IsSquare ((bank ℤ H S).eval (argument H u : ℤ)) :=
  bounded_square_values _ (half_bounds ne).1 (budget_lower H ne) (bank_shape ℤ H S).2
    (bank_shape ℤ H S).1 (bank_four H S) (fun _ => deficit_bound H S)
    (bank_nonsquare H ne inside) (argument_above ne inside large)

theorem discriminants_independent {H u : ℕ} {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k/2≤H) (large : 1024*(H+1)^2≤2*u+1) :
    ¬IsSquare (∏ k∈S,disc u k) := by
  classical
  rintro ⟨z,hz⟩
  rcases Nat.even_or_odd S.card with ev|od
  · obtain ⟨b,hb⟩ := ev
    apply bank_value_nonsquare ne inside large
    unfold bank
    rw [eval_prod]
    have eq := prod_congr rfl (fun k (hk : k∈S) => atom_specialization H u k (inside k hk))
    rw [eq,prod_mul_distrib,prod_mul_distrib,prod_const,hz,prod_pow,hb,pow_add]
    exact ⟨(-3)^b*z*(∏ k∈S,multiplier H k),by ring⟩
  · have sign : (∏ k∈S,disc u k)=(-1:ℤ)^S.card*∏ k∈S,(-disc u k) := by
      rw [←prod_const,←prod_mul_distrib]
      simp
    have pos : 0<∏ k∈S,(-disc u k) := prod_pos (fun k _ => neg_pos.mpr (disc_negative u k))
    rw [od.neg_one_pow] at sign
    nlinarith [sq_nonneg z]

#print axioms atom_specialization
#print axioms discriminants_independent
end
end CunninghamChain.JonesMixedShiftFields
