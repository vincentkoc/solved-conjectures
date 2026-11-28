import ThetaHorizontalUnitCost
import ThetaHorizontalWitness
import Mathlib.Data.Nat.Prime.Factorial

/-! The common horizontal period, its prime divisors, and transfer to reduced classes. -/
namespace Arxiv.«2501.03234».ThetaHorizontalCommonPeriod
open Finset ThetaSmoothPeriodDensity ThetaAdditiveReciprocity ThetaHorizontalWitness
noncomputable section

def period (R : ℕ) := 4*(range R).lcm (fun d => d+1)

instance (R : ℕ) : NeZero (period R) := ⟨Nat.mul_ne_zero (by decide)
  (lcm_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _))⟩

theorem supports {R d : ℕ} (hd : d∈Ioc 0 R) : 4*d∣period R := by
  apply Nat.mul_dvd_mul_left
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hd
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₁.ne'
  exact dvd_lcm (mem_range.mpr (by omega))

theorem monotone {n R : ℕ} (h : n≤R) : period n∣period R := by
  apply Nat.mul_dvd_mul_left
  exact lcm_dvd (fun d hd => dvd_lcm (mem_range.mpr ((mem_range.mp hd).trans_le h)))

theorem factors {R p : ℕ} (hR : 4≤R) (hp : p.Prime) (h : p∣period R) : p≤R := by
  rcases hp.dvd_mul.mp h with h|h
  · exact (Nat.le_of_dvd (by decide) h).trans hR
  · have hf : (range R).lcm (fun d => d+1) ∣ R.factorial :=
      lcm_dvd (fun d hd => Nat.dvd_factorial (by omega) (by have := mem_range.mp hd;omega))
    exact hp.dvd_factorial.mp (h.trans hf)

theorem unit_cost {k : ℕ} (hk : 1≤k) :
    ((period (2^(k+1)):ℕ):ℝ)/(period (2^(k+1))).totient≤Real.exp 5*((k:ℝ)+1)^4 := by
  apply ThetaHorizontalUnitCost.ratio (NeZero.pos _)
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact Nat.mem_primesLE.mpr ⟨factors (by exact (show 2^2≤2^(k+1) from Nat.pow_le_pow_right (by decide) (by omega))) hp hd,hp⟩

theorem lift {p R N : ℕ} (hR : 4≤R) (hp : p.Prime) (hrp : R<p) (hn : N≤R)
    (hs : horizontalSignal p N) :
    ∃ u : (ZMod (period R))ˣ,(u:ZMod (period R))=(p:ZMod (period R)) ∧
      horizontalSignal (u:ZMod (period R)).val N := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => hrp.not_ge (factors hR hp h))
  let u := ZMod.unitOfCoprime p hc
  refine ⟨u,ZMod.coe_unitOfCoprime ..,?_⟩
  obtain ⟨j,hj,hmag,hs⟩ := hs
  refine ⟨j,hj,hmag,?_⟩
  have hPQ : (u:ZMod (period R)).val ≡ p [MOD period R] := by
    rw [show (u:ZMod (period R))=(p:ZMod (period R)) from ZMod.coe_unitOfCoprime ..,ZMod.val_natCast]
    exact Nat.mod_modEq ..
  rw [depends_on_residue j (hPQ.of_dvd (monotone hn))]
  exact hs

#print axioms unit_cost
#print axioms lift
end
end Arxiv.«2501.03234».ThetaHorizontalCommonPeriod
