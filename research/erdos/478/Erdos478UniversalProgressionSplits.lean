import Erdos478DivisibleWitnessPeriods
import Erdos478ReflectedLinearCeiling

/-! If at least the longest factorial gap remains, it alone forces the
observation prime above every torsion order used in the other slots. -/
namespace Erdos478.PeriodWitness
open Finset Polynomial EffectiveResolvent ReflectedOrbit TrimmedSchur

theorem apply_schedule {n s p : ℕ} (hs : s < n) (hp : p.Prime)
    (split : ∀ i : Fin n,(factor (ZMod p) (decide (i.val<s)) (i.val+1)).Splits)
    (simple : (evenGapProduct (ZMod p) (fun i : Fin n ↦ i.val+1)).Separable) :
    ProgressionWitness n s p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S := (univ : Finset (Fin n)).filter (fun i ↦ s ≤ i.val)
  have gaps (i : Fin n) (hi : i∈S) : (descPochhammer (ZMod p) (2*(i.val+1))-1).Splits := by
    have h : ¬i.val<s := not_lt.mpr (mem_filter.mp hi).2
    simpa [factor,h] using split i
  have mass := surviving_endpoints (fun i : Fin n ↦ i.val+1) S (fun _ ↦ Nat.succ_pos _) simple gaps
  let last : Fin n := ⟨n-1,by omega⟩
  have belowSum : n ≤ ∑ i∈S,(i.val+1) := by
    have mem : last∈S := mem_filter.mpr ⟨mem_univ _,by change s≤n-1;omega⟩
    have h := single_le_sum (f:=fun i : Fin n ↦ i.val+1) (fun _ _ ↦ Nat.zero_le _) mem
    change n-1+1≤_ at h
    omega
  have big : 2*n<p := by have := hp.pos;omega
  change _+2*(∑ i : Fin n with s ≤ i.val, (i.val+1))≤p-1 at mass
  rw [tail_sum hs.le] at mass
  refine ⟨hp,?_,mass⟩
  intro j hj hjs
  let i : Fin n := ⟨j-1,by omega⟩
  have small : i.val<s := by change j-1<s;omega
  have val : i.val+1=j := by change j-1+1=j;omega
  apply period_from_short (by omega) (by omega)
  simpa [factor,small,val] using split i

theorem split_schedule {n s : ℕ} (hs : s < n) (C : ℕ) (hC : 0 < C) (method : RootPrimeBound) :
    let U := 2*n+1
    let D := pairedDegrees n
    let V := wordBound (pairCount n) D U
    ∃ e ≤ orbitDegree n, ∃ p ≤ method.bound e V ((C*(2*U)^((2*pairCount n)^2))*(2*V)^(D^2)),
      ProgressionWitness n s p ∧ ¬p∣C := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let r : Fin n ↪ ℕ := ⟨fun i ↦ i.val+1,fun i j h ↦ Fin.ext (by dsimp at h;omega)⟩
  have hu (i : Fin n) : 2*r i+1 ≤ 2*n+1 := by change 2*(i.val+1)+1 ≤ 2*n+1;omega
  obtain ⟨e,de,p,lp,prime,away,split,simple⟩ := mixed_splitting r (fun i ↦ decide (i.val<s))
    (fun i ↦ Nat.succ_pos _) (2*n+1) C hu hC method
  exact ⟨e,de,p,lp,apply_schedule hs prime split simple,away⟩

#print axioms apply_schedule
#print axioms split_schedule
end Erdos478.PeriodWitness
