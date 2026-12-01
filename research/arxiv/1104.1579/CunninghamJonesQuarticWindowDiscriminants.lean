import CunninghamJonesQuarticWindowEstimate
import CunninghamJonesQuarticOddDiscriminants
import CunninghamJonesTwoSignedDiscriminants

/-! Independence of the discriminants of the actual cubic resolvents at every shift in the window. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset QuarticGalois
open scoped Classical
noncomputable section

def multiplier (H k : ℕ) : ℤ := 6144*((2:ℤ)^(H-k))^3

theorem atom_specialization (H u k : ℕ) (inside : k≤H) :
    (atom ℤ H k).eval (argument H u:ℤ)=3*disc u k*(multiplier H k)^2 := by
  have splitpow : (2:ℤ)^H=2^(H-k)*2^k := by rw [←pow_add,Nat.sub_add_cancel inside]
  have sc : (shiftScale H k:ℤ)=((2:ℤ)^(H-k))^2 := by
    simp only [shiftScale,Nat.cast_pow,Nat.cast_ofNat]
    rw [show (4:ℤ)=2^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm]
  let c : ℤ := constant u k
  have eq : 27*disc u k=256*(3*c)^3-609*(3*c)^2+792*(3*c)-432 := by
    unfold disc discriminant c;ring
  rw [show 3*c=2*((2:ℤ)^(2*u+1+2*k)+1) from constant_relation u k,JonesMixedShiftFields.dyadic_power] at eq
  simp only [atom,baseAtom,eval_comp,eval_add,eval_pow,eval_X,eval_mul,eval_C,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,argument,multiplier,splitpow,sc]
  linear_combination -(2048*((2:ℤ)^(H-k))^3)^2*eq

theorem window_discriminants {H u : ℕ} {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k≤H) (large : 1024*(H+1)^2≤2*u+1) :
    ¬IsSquare (∏ k∈S,disc u k) := by
  rcases Nat.even_or_odd S.card with ev|od
  · rintro ⟨z,hz⟩
    obtain ⟨b,hb⟩ := ev
    apply bank_value_nonsquare ne inside large
    unfold bank
    rw [eval_prod]
    have eq := prod_congr rfl (fun k (hk : k∈S) => atom_specialization H u k (inside k hk))
    rw [eq,prod_mul_distrib,prod_mul_distrib,prod_const,hz,prod_pow,hb,pow_add]
    exact ⟨3^b*z*∏ k∈S,multiplier H k,by ring⟩
  · exact odd_bank_nonsquare u od

#print axioms atom_specialization
#print axioms window_discriminants
end
end CunninghamChain.JonesQuarticBanks
