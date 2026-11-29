import Erdos478WilsonCollisionStarts
import Erdos478CompleteEvenCeiling

/-! Simple splitting after reduction determines each actual even-gap starting count. -/
namespace Erdos478.RobustHalves
open Polynomial Finset FallingGap GapFamilies EffectiveResolvent

theorem split_start_count {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (fac : k.factorial < p)
    (split : (gap (ZMod p) k).Splits) (sep : (gap (ZMod p) k).Separable) :
    (starts k p).card = k := by
  classical
  let F := gap (ZMod p) k
  have dm := SplittingDensity.gap_degree (by omega : 0 < k)
  have mapEq : (SplittingDensity.gapPoly k).map (Int.castRingHom (ZMod p)) = F := by
    simp [F,gap,SplittingDensity.gapPoly]
  have monic : F.Monic := mapEq ▸ dm.monic.map _
  have degree : F.natDegree = k := mapEq ▸ (dm.monic.natDegree_map (Int.castRingHom (ZMod p))).trans dm.natDegree_eq
  have cmp : (starts k p).card = F.roots.toFinset.card := by
    apply card_nbij' (fun i : ℕ => ((i + k : ℕ) : ZMod p)) (fun x : ZMod p => x.val - k)
    · intro i hi
      obtain ⟨_,pos,top,eq⟩ := mem_starts.mp hi
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots monic.ne_zero).mpr
      have raw := LocalSpacing.collision_root (a := 0) (Fact.out : p.Prime) (Nat.zero_le i)
        (by omega : i < i + k) top eq
      simpa [LocalSpacing.translatedGap,IsRoot.def,taylor_eval,F,gap] using raw
    · intro x hx
      have root := (mem_roots monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      obtain ⟨le,eq⟩ := endpoints_of_root root
      have lt : k < x.val := by
        apply lt_of_le_of_ne le
        intro same
        rw [← same,Nat.sub_self,Nat.factorial_zero,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,
          Nat.mod_eq_of_lt fac] at eq
        exact (Nat.one_lt_factorial.mpr hk).ne eq
      apply mem_starts.mpr
      change PrimeSpacing.Collision p (x.val - k) k
      exact ⟨by omega,by omega,by simpa [Nat.sub_add_cancel le] using x.val_lt,by simpa [Nat.sub_add_cancel le] using eq⟩
    · intro i hi
      have top := (mem_starts.mp hi).2.2.1
      change ((i + k : ℕ) : ZMod p).val - k = i
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt top,Nat.add_sub_cancel]
    · intro x hx
      have root := (mem_roots monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      have le := (endpoints_of_root root).1
      change ((x.val - k + k : ℕ) : ZMod p) = x
      rw [Nat.sub_add_cancel le,ZMod.natCast_zmod_val]
  exact cmp.trans ((Multiset.toFinset_card_of_nodup (nodup_roots sep)).trans
    ((splits_iff_card_roots.mp split).trans degree))

theorem complete_start_count {n p : ℕ} (witness : CompleteEvenWitness n p) (r : Fin n)
    (fac : (2*(r.val+1)).factorial < p) :
    (starts (2*(r.val+1)) p).card = 2*(r.val+1) := by
  classical
  let : Fact p.Prime := ⟨witness.1⟩
  let g (i : Fin n) := gap (ZMod p) (2*(i.val+1))
  have dv : g r ∣ ∏ i, g i := dvd_prod_of_mem g (mem_univ r)
  have split : (∏ i, g i).Splits := witness.2.1
  have sep : (∏ i, g i).Separable := witness.2.2.1
  exact split_start_count (by omega) fac (split.of_dvd sep.ne_zero dv) (sep.of_dvd dv)

#print axioms split_start_count
#print axioms complete_start_count
end Erdos478.RobustHalves
