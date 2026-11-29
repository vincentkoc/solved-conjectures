import Erdos722BinomialMatchAvoidance
import Erdos722ArbitraryTraceAvoidance

/-! Sum the binomial translate-match bounds over the actual trace fibres. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking
open scoped Classical BigOperators
noncomputable section

def binomialTraceCost {v : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v)) (t k : ℕ) : ℝ :=
  ∑ l : LowTraces U t,((traceFibre D U l.2.val).card:ℝ)^2*binomialMatchCost (v-U.card) (k-l.1.val)

theorem external_binomial_avoidance {T : Type*} [Fintype T] {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (tk : t≤k) (U : Finset (Fin v))
    (τ : T → Perm (FreePoints U)) (long : ∀ j,LongCycles (τ j) (t-1))
    (self : ∀ j E,E∈D → ¬E⊆U → ∀ g,¬translateMatch (freeBlock U E) (freeBlock U E) (τ j) g)
    (room : 2*k≤v-U.card)
    (budget : (Fintype.card T:ℝ)*binomialTraceCost D U t k<1) :
    ∃ g : Perm (FreePoints U),∀ j,∀ A∈D,∀ B∈D,¬A⊆U → A∩U=B∩U →
      ¬translateMatch (freeBlock U A) (freeBlock U B) (τ j) g := by
  classical
  let X := FreePoints U
  let L := LowTraces U t
  let P (l : L) := ↥(traceFibre D U l.2.val)
  let I := T × ((l : L) × (P l × P l))
  let A (i : I) := freeSide D U i.2.1.2.val i.2.2.1
  let B (i : I) := freeSide D U i.2.1.2.val i.2.2.2
  have rk (l : L) : l.2.val.card=l.1.val := (mem_powersetCard.mp l.2.property).2
  have sa (i : I) : (A i).card=k-i.2.1.1.val :=
    (freeSide_size design U _ _).trans (by rw [rk])
  have sb (i : I) : (B i).card=k-i.2.1.1.val :=
    (freeSide_size design U _ _).trans (by rw [rk])
  let c (l : L) := binomialMatchCost (v-U.card) (k-l.1.val)
  have total : (∑ i : I,binomialMatchCost (Fintype.card X) (A i).card)<1 := by
    simp only [sa,show Fintype.card X=v-U.card by simp [X]]
    change (∑ i : T × ((l : L) × (P l × P l)),c i.2.1)<1
    rw [sum_within_rows P c]
    simpa only [P,Fintype.card_coe,c,binomialTraceCost,L] using budget
  have rule (i : I) : LongCycles (τ i.1) ((A i)∩(B i)).card ∨ ∀ g,¬translateMatch (A i) (B i) (τ i.1) g := by
    let E := i.2.2.1.val
    let F := i.2.2.2.val
    have hem := (mem_filter.mp i.2.2.1.property).1
    have hfm := (mem_filter.mp i.2.2.2.property).1
    by_cases eq : E=F
    · right
      have out : ¬E⊆U := by
        intro sub
        have tr : E∩U=i.2.1.2.val := (mem_filter.mp i.2.2.1.property).2
        rw [inter_eq_left.mpr sub] at tr
        have sz := (congrArg card tr).trans (rk _)
        have totalE := design.1 E hem
        have low := i.2.1.1.isLt
        omega
      change ∀ g,¬translateMatch (freeBlock U E) (freeBlock U F) (τ i.1) g
      rw [←eq]
      exact self _ _ hem out
    · exact Or.inl (fun C n le => long _ C n (le.trans (common_free_points design U hem hfm eq)))
  obtain ⟨g,good⟩ := avoid_binomial_matches A B (fun i => τ i.1) rule
    (fun i => (sa i).trans (sb i).symm) (by
      intro i
      rw [sa,show Fintype.card X=v-U.card by simp [X]]
      exact (Nat.mul_le_mul_left 2 (Nat.sub_le ..)).trans room) total
  refine ⟨g,?_⟩
  intro j E e F f outside trace hit
  by_cases low : (E∩U).card<t
  · let l : L := ⟨⟨(E∩U).card,low⟩,E∩U,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩
    let a : P l := ⟨E,mem_filter.mpr ⟨e,rfl⟩⟩
    let b : P l := ⟨F,mem_filter.mpr ⟨f,trace.symm⟩⟩
    exact good (j,⟨l,a,b⟩) hit
  · obtain ⟨S,sub,size⟩ := exists_subset_card_eq (le_of_not_gt low)
    have eq : E=F := (design.2 S size).unique ⟨e,sub.trans inter_subset_left⟩
      ⟨f,(sub.trans_eq trace).trans inter_subset_left⟩
    subst F
    exact self j E e outside g hit

#print axioms binomialTraceCost
#print axioms external_binomial_avoidance
end
end Erdos722.CyclicPacking
