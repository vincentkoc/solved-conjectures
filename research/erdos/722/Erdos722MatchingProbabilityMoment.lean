import Erdos722MatchingExposure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential moments from the hit probabilities of all submatchings -/
namespace Erdos722.BlockRefinements
open Finset Equiv Real
noncomputable section

theorem subset_powers {B : Type*} (D : Finset B) (z : ℝ) :
    ∑ S∈D.powerset,z^S.card=(1+z)^D.card := by
  simpa using (prod_one_add (f:=fun _ : B => z) D).symm

/-- This finite transform does not require independent trials. -/
theorem hit_moment_identity {B G : Type*} [Fintype G] (D : Finset B) (hit : B → G → Prop)
    [DecidableRel hit] (z : ℝ) :
    ∑ g : G,(1+z)^(D.filter fun a => hit a g).card =
      ∑ S∈D.powerset, z^S.card*((univ.filter fun g => ∀ a∈S,hit a g).card:ℝ) := by
  classical
  have one (g : G) : (1+z)^(D.filter fun a => hit a g).card =
      ∑ S∈D.powerset,if ∀ a∈S,hit a g then z^S.card else 0 := by
    rw [←sum_filter,←subset_powers]
    have same : D.powerset.filter (fun S => ∀ a∈S,hit a g)=(D.filter fun a => hit a g).powerset := by
      ext S
      simp only [mem_filter,mem_powerset]
      exact ⟨fun ⟨sub,ok⟩ a ha => mem_filter.mpr ⟨sub ha,ok a ha⟩,
        fun h => ⟨fun a ha => (mem_filter.mp (h ha)).1,fun a ha => (mem_filter.mp (h ha)).2⟩⟩
    rw [same]
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [←sum_filter]
  simp [mul_comm]

theorem matching_moment {X V : Type*} [Fintype X] [DecidableEq X] [DecidableEq V]
    (e : X ↪ V) {H : Finset (Finset V)} {t k s : ℕ} (target : H.IsBlockDesign t k)
    (tk : t≤k) (D : Finset (Finset X)) (uniform : ∀ B∈D,B.card=k)
    (apart : (D:Set (Finset X)).PairwiseDisjoint id) (room : k*D.card+s≤Fintype.card X)
    (ks : k≤s) {z : ℝ} (hz : 0≤z) :
    ∑ g : Perm X,(1+z)^(D.filter fun B => B.map (g.toEmbedding.trans e)∈H).card ≤
      Fintype.card (Perm X)*(1+z/((s-t).choose (k-t):ℝ))^D.card := by
  classical
  let q := (s-t).choose (k-t)
  have pos : 0<(q:ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right ks t)
  rw [hit_moment_identity]
  change _≤(Fintype.card (Perm X):ℝ)*(1+z/q)^D.card
  rw [←subset_powers,mul_sum]
  refine sum_le_sum fun S hS => ?_
  have sub := mem_powerset.mp hS
  have dis : (S:Set (Finset X)).PairwiseDisjoint id := by
    intro A ha B hb ne
    exact apart (sub ha) (sub hb) ne
  have fit := (Nat.add_le_add_right (Nat.mul_le_mul_left k (card_le_card sub)) s).trans room
  have key := matching_joint_hits e target tk S (fun B hb => uniform B (sub hb)) dis fit
  suffices goal : z^S.card*(matchingHits e H S).card≤(Fintype.card (Perm X):ℝ)*(z/q)^S.card by
    unfold matchingHits at goal
    convert! goal using 2
    congr!
  have realkey : (q:ℝ)^S.card*(matchingHits e H S).card≤Fintype.card (Perm X) := by exact_mod_cast key
  rw [div_pow,mul_div_assoc',le_div_iff₀ (pow_pos pos _)]
  calc _ = z^S.card*((q:ℝ)^S.card*(matchingHits e H S).card) := by ring
       _ ≤ z^S.card*Fintype.card (Perm X) := mul_le_mul_of_nonneg_left realkey (pow_nonneg hz _)
       _ = _ := mul_comm ..

#print axioms hit_moment_identity
#print axioms matching_moment
end
end Erdos722.BlockRefinements
