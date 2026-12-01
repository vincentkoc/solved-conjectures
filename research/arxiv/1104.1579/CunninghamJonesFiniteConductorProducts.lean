import CunninghamJonesTameConductorOrders
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Tactic

/-! Positive finite conductors have maximal product exactly at pairwise coprime indices. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Finset
open scoped Function

theorem pairwise_of_lcm_product {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (pos : ∀ i∈S, 0<f i) (prod : S.lcm f=S.prod f) :
    Set.Pairwise ↑S (Nat.Coprime.onFun f) := by
  classical
  intro i hi j hj ne
  let T := S.erase i
  have ni : i∉T := Finset.notMem_erase _ _
  have restore : insert i T=S := Finset.insert_erase hi
  have jT : j∈T := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  have tp : ∀ x∈T, 0<f x := fun x hx => pos x (Finset.mem_of_mem_erase hx)
  have pp : 0<T.prod f := Finset.prod_pos tp
  have lp : 0<T.lcm f := Nat.pos_of_dvd_of_pos (T.lcm_dvd_prod f) pp
  have ip := pos i hi
  have eq : (f i).lcm (T.lcm f)=f i*T.prod f := by
    rw [←restore,Finset.lcm_insert,Finset.prod_insert ni] at prod
    exact prod
  have lower : f i*T.prod f≤f i*T.lcm f := eq ▸ Nat.le_of_dvd (Nat.mul_pos ip lp) (Nat.lcm_dvd_mul ..)
  have same := Nat.le_antisymm (Nat.le_of_dvd pp (T.lcm_dvd_prod f)) (Nat.le_of_mul_le_mul_left lower ip)
  rw [←same] at eq
  have cop : (f i).Coprime (T.lcm f) := by
    simpa [Nat.lcm_eq_mul_iff,ip.ne',lp.ne'] using eq
  exact cop.of_dvd_right (Finset.dvd_lcm jT)

theorem conductor_pairwise {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    (pair : Set.Pairwise ↑S (Nat.Coprime.onFun f)) :
    Set.Pairwise ↑S (Nat.Coprime.onFun (fun i => tameConductor (f i))) := by
  intro i hi j hj ne
  change Nat.gcd _ _=1
  rw [conductor_gcd,(pair hi hj ne).gcd_eq_one]
  rfl

#print axioms pairwise_of_lcm_product
#print axioms conductor_pairwise
end CunninghamChain.JonesFactorCounting.TameFields
