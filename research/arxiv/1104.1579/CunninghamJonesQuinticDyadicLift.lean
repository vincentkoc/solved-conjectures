import Erdos478LocalFrobeniusLift
import Erdos478LocalRootReduction

/-! A residue field splitting the even Jones quintic contains an element
of order five. A lift of squaring therefore has order divisible by four. -/
namespace CunninghamChain.QuinticRunge
open Polynomial NumberField Ideal Erdos478.LocalWitness
noncomputable section
attribute [local instance] Int.ideal_span_isMaximal_of_prime
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def fifthUnity (K : Type*) [CommRing K] : K[X] := X^4+X^3+X^2+X+1

private theorem pow_mod_five {n : ℕ} (h : 2^n%5=1) : 4∣n := by
  have split := Nat.mod_add_div n 4
  have ht : 2^n%5=2^(n%4)%5 := by
    conv_lhs => rw [←split,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^4)]
    norm_num
  have eq := ht.symm.trans h
  have bound := Nat.mod_lt n (by decide : 0<4)
  have z : n%4=0 := by
    by_contra nz
    have s : n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    rcases s with h|h|h <;> rw [h] at eq <;> norm_num at eq
  exact Nat.dvd_of_mod_eq_zero z

theorem four_divides_order_lift (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (f : ℤ[X]) (mon : f.Monic) (sep : (f.map (Int.castRingHom K)).Separable)
    (split : (f.map (Int.castRingHom K)).Splits)
    (binary : f.map (Int.castRingHom (ZMod 2))=X*fifthUnity (ZMod 2)) :
    ∃ σ : K ≃ₐ[ℚ] K,4∣orderOf σ := by
  classical
  let P : Ideal ℤ := span {(2:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨J,hJ,under⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]; exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver P := ⟨under.symm⟩
  let B := (𝓞 K) ⧸ J
  let : Field B := Ideal.Quotient.field J
  let red := Ideal.Quotient.mk J
  let ι := residueEmbedding (p:=2) J
  have all := (splits_iff_card_roots.mpr (integral_root_count K f mon sep split)).map red
  have eq : (f.map (Int.castRingHom (𝓞 K))).map red=(f.map (Int.castRingHom (ZMod 2))).map ι := by
    rw [Polynomial.map_map,Polynomial.map_map];congr 1;exact Subsingleton.elim _ _
  rw [eq,binary] at all
  have prod : (X*fifthUnity (ZMod 2)).map ι=X*fifthUnity B := by simp [fifthUnity]
  rw [prod] at all
  have qm : (fifthUnity B).Monic := by unfold fifthUnity;monicity!
  have qs := all.of_dvd (mul_ne_zero X_ne_zero qm.ne_zero) (dvd_mul_left ..)
  have deg : (fifthUnity B).natDegree=4 := by unfold fifthUnity;compute_degree!
  obtain ⟨r,hr⟩ := qs.exists_eval_eq_zero (by rw [degree_eq_natDegree qm.ne_zero,deg];decide)
  simp only [fifthUnity,eval_add,eval_pow,eval_X,eval_one] at hr
  have nn : r≠1 := by
    intro e
    rw [e] at hr
    have one : (5:B)=1 := by
      simpa only [map_ofNat,map_one] using congrArg ι (show (5:ZMod 2)=1 by decide)
    norm_num at hr
    exact one_ne_zero (one.symm.trans hr)
  have fifth : r^5=1 := by linear_combination (r-1)*hr
  have ord : orderOf r=5 := orderOf_eq_prime fifth nn
  have nz : r≠0 := by intro h;simp [h] at fifth
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (I:=J) r
  obtain ⟨σ,act⟩ := residue_lift K 2 J
  have iter (n : ℕ) : red ((σ^n) • z)=r^(2^n) := by
    induction n with
    | zero => simpa [red] using hz
    | succ n ih =>
      rw [pow_succ',mul_smul]
      change Ideal.Quotient.mk J (σ • _) = _
      rw [act]
      change (red ((σ^n) • z))^2=_
      rw [ih,pow_succ (2:ℕ) n,pow_mul]
  have ret := iter (orderOf σ)
  rw [pow_orderOf_eq_one,one_smul] at ret
  change red z=r^(2^orderOf σ) at ret
  rw [show red z=r from hz] at ret
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (orderOf σ) (by decide : (2:ℕ)≠0))
  rw [hk,pow_succ] at ret
  have one : r^k=1 := mul_right_cancel₀ nz (ret.symm.trans (one_mul r).symm)
  have div := orderOf_dvd_of_pow_eq_one one
  rw [ord] at div
  exact ⟨σ,pow_mod_five (by omega)⟩

#print axioms four_divides_order_lift
end
end CunninghamChain.QuinticRunge
