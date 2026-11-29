import CunninghamSameSeedLengths
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Reduction of the only infinite joint-length cases to the individual
upstream conjectures, without a prime-tuples hypothesis. -/
namespace CunninghamChain.SameSeedPatterns

private theorem opposite_stops {p : ℕ} (big : 3<p) (prime : p.Prime) :
    ¬((firstKindTerm p 1).Prime ∧ (secondKindTerm p 1).Prime) := by
  rintro ⟨a,b⟩
  let T : Finset Site := {(true,1),(false,1)}
  have h (w : Site) (hw : w∈T) : (term p w).Prime := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact a
    · exact b
  rcases parity_necessary big prime T h with f | s
  · exact (by decide : ¬Even 1) (f 1 (by simp [T]))
  · exact (by decide : ¬Even 1) (s 1 (by simp [T]))

/-- For each seed beyond the two exceptions, a nontrivial chain stops the
opposite recurrence immediately. -/
theorem opposite_length_one {p k : ℕ} (big : 3<p) (hk : 2≤k) :
    (IsFirstKindChainOfLength p k → IsSecondKindChainOfLength p 1) ∧
    (IsSecondKindChainOfLength p k → IsFirstKindChainOfLength p 1) := by
  constructor
  · intro h
    have prime : p.Prime := h.2.1 0 (by omega)
    refine ⟨by decide,fun i hi => ?_,fun b => opposite_stops big prime ⟨h.2.1 1 (by omega),b⟩⟩
    obtain rfl : i=0 := by omega
    exact prime
  · intro h
    have prime : p.Prime := h.2.1 0 (by omega)
    refine ⟨by decide,fun i hi => ?_,fun a => opposite_stops big prime ⟨a,h.2.1 1 (by omega)⟩⟩
    obtain rfl : i=0 := by omega
    exact prime

/-- The nontrivial marginal cases are precisely the single-kind Jones
infinitude statements at the same length. -/
theorem marginal_iff {k : ℕ} (hk : 2≤k) :
    ({p : ℕ | IsFirstKindChainOfLength p k ∧ IsSecondKindChainOfLength p 1}.Infinite ↔
      {p : ℕ | IsFirstKindChainOfLength p k}.Infinite) ∧
    ({p : ℕ | IsFirstKindChainOfLength p 1 ∧ IsSecondKindChainOfLength p k}.Infinite ↔
      {p : ℕ | IsSecondKindChainOfLength p k}.Infinite) := by
  constructor
  · refine ⟨fun h => h.mono (fun _ hp => hp.1),fun h => Set.infinite_of_forall_exists_gt (fun B => ?_)⟩
    obtain ⟨p,hp,big⟩ := h.exists_gt (max B 3)
    exact ⟨p,⟨hp,(opposite_length_one (by omega) hk).1 hp⟩,by omega⟩
  · refine ⟨fun h => h.mono (fun _ hp => hp.2),fun h => Set.infinite_of_forall_exists_gt (fun B => ?_)⟩
    obtain ⟨p,hp,big⟩ := h.exists_gt (max B 3)
    exact ⟨p,⟨(opposite_length_one (by omega) hk).2 hp,hp⟩,by omega⟩

/-- The prime class 13 mod 15 supplies a common exact length-one family. -/
theorem joint_length_one : {p : ℕ | IsFirstKindChainOfLength p 1 ∧ IsSecondKindChainOfLength p 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,⟨prime,cong⟩,large⟩ := (Nat.infinite_setOfPred_prime_and_modEq
    (by decide : 15≠0) (by decide : Nat.Coprime 13 15)).exists_gt (max B 5)
  have c3 := cong.of_dvd (show 3∣15 by decide)
  have c5 := cong.of_dvd (show 5∣15 by decide)
  change p%3=13%3 at c3
  change p%5=13%5 at c5
  have np (n q : ℕ) (hq : q.Prime) (small : q<n) (dvd : q∣n) : ¬n.Prime :=
    fun h => (Nat.ne_of_lt small) ((Nat.prime_dvd_prime_iff_eq hq h).mp dvd)
  have upper : ¬(2*p+1).Prime := np _ 3 (by decide) (by omega) (by omega)
  have lower : ¬(2*p-1).Prime := np _ 5 (by decide) (by omega) (by omega)
  refine ⟨p,⟨⟨by decide,fun i hi => ?_,upper⟩,⟨by decide,fun i hi => ?_,lower⟩⟩,by omega⟩
  all_goals obtain rfl : i=0 := by omega
            exact prime

#print axioms opposite_length_one
#print axioms marginal_iff
#print axioms joint_length_one
end CunninghamChain.SameSeedPatterns
