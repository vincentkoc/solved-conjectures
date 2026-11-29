import HosoyaWindowDominance
import HosoyaPowerWindows

/-! Evaluate a product of signed rational powers on one prime valuation. -/
namespace Arxiv.«2211.10788».WindowValuations
open Finset HosoyaPowerIsolation

def primeCoordinate (p : ℕ) (hp : p.Prime) : ℚˣ →* Multiplicative ℤ where
  toFun z := Multiplicative.ofAdd (padicValRat p (z:ℚ))
  map_one' := by simp
  map_mul' a b := by
    let : Fact p.Prime := ⟨hp⟩
    exact padicValRat.mul a.ne_zero b.ne_zero

theorem coordinate_site (p : ℕ) (hp : p.Prime) (u : Site) :
    ((primeCoordinate p hp) (siteUnit u)).toAdd=((val u).factorization p:ℤ) := by
  change padicValRat p (val u:ℚ)=_
  rw [padicValRat.of_nat,←Nat.factorization_def _ hp]

theorem divides_valuation_row {ι : Type*} [Fintype ι] (s : ι → Site)
    (e : ι → ℤ) (p : ℕ) (hp : p.Prime) (k : ℤ) (z : ℚˣ)
    (eq : (∏ j,siteUnit (s j)^e j)=z^k) :
    k∣ ∑ j, ((val (s j)).factorization p:ℤ)*e j := by
  have h := congrArg (primeCoordinate p hp) eq
  rw [map_prod,map_zpow] at h
  simp_rw [map_zpow] at h
  have a := congrArg Multiplicative.toAdd h
  rw [toAdd_prod,toAdd_zpow] at a
  simp only [toAdd_zpow,zsmul_eq_mul,coordinate_site] at a
  exact ⟨_,by simpa only [Int.cast_id,mul_comm] using a⟩

#print axioms coordinate_site
#print axioms divides_valuation_row
end Arxiv.«2211.10788».WindowValuations
