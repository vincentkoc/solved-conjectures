import Erdos722SeparatedCircleSwaps

/-! Count ordered pairs separated by a test. A surviving test must detect
each point transposition even after adversarial erasures. -/
namespace Erdos722.CircleTestDistance
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

noncomputable def separating (T : Finset (Finset V)) (x y : V) :=
  T.filter (fun B ↦ ¬(x∈B ↔ y∈B))

theorem swap_tolerance {q r : ℕ} {D T : Finset (Finset V)} (st : D.IsBlockDesign 3 (q+1))
    (large : 2<q) (order : Fintype.card V=q^2+1) (sub : T⊆D)
    (recognizes : ∀ X : Finset (Finset V),X.card<r → ∀ u : Equiv.Perm V,
      (∀ B∈T\X,B.map u.toEmbedding∈D) → ∀ B∈D,B.map u.toEmbedding∈D)
    {x y : V} (ne : x≠y) : r≤(separating T x y).card := by
  classical
  by_contra! small
  let u := Equiv.swap x y
  have good : ∀ B∈T\separating T x y,B.map u.toEmbedding∈D := by
    intro B hB
    obtain ⟨bt,out⟩ := mem_sdiff.mp hB
    apply (swap_good_iff st large (sub bt) x y).mpr
    by_contra h
    exact out (mem_filter.mpr ⟨bt,h⟩)
  have all := recognizes _ small u good
  have empty : D.filter (fun B ↦ B.map u.toEmbedding∉D)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hb
    exact (mem_filter.mp hb).2 (all B (mem_filter.mp hb).1)
  have count := swap_failure_count st large order ne
  change (D.filter (fun B ↦ B.map u.toEmbedding∉D)).card=_ at count
  rw [empty,card_empty] at count
  have two : 1<q^2 := by nlinarith
  omega

theorem block_pair_count (B : Finset V) :
    (∑ x : V,∑ y : V,if ¬(x∈B ↔ y∈B) then 1 else 0)=2*B.card*(Fintype.card V-B.card) := by
  classical
  have row (x : V) : (∑ y : V,if ¬(x∈B ↔ y∈B) then 1 else 0)=
      if x∈B then Fintype.card V-B.card else B.card := by
    by_cases hx : x∈B
    · simp [hx,sum_ite,filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ B)]
    · simp [hx]
  rw [sum_congr rfl fun x _ ↦ row x,sum_ite]
  simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ B)]
  ring

theorem separated_pairs_budget {r k : ℕ} (T : Finset (Finset V)) (size : ∀ B∈T,B.card=k)
    (needed : ∀ x y : V,x≠y → r≤(separating T x y).card) :
    Fintype.card V*(Fintype.card V-1)*r≤2*T.card*k*(Fintype.card V-k) := by
  classical
  have row (x : V) : (Fintype.card V-1)*r≤∑ y : V,(separating T x y).card := by
    calc
      _ = ∑ _y∈univ.erase x,r := by simp
      _ ≤ ∑ y∈univ.erase x,(separating T x y).card := sum_le_sum fun y hy ↦ needed x y (mem_erase.mp hy).1.symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
  have rhs : (∑ x : V,∑ y : V,(separating T x y).card)=∑ B∈T,2*B.card*(Fintype.card V-B.card) := by
    simp only [separating,card_filter]
    calc
      _ = ∑ x : V,∑ B∈T,∑ y : V,if ¬(x∈B ↔ y∈B) then 1 else 0 := sum_congr rfl fun _ _ ↦ sum_comm
      _ = _ := by rw [sum_comm];exact sum_congr rfl fun B _ ↦ block_pair_count B
  have h := sum_le_sum fun x (_ : x∈(univ : Finset V)) ↦ row x
  rw [rhs,sum_congr rfl (fun B hb ↦ congrArg (fun n ↦ 2*n*(Fintype.card V-n)) (size B hb))] at h
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.separating
#print axioms Erdos722.CircleTestDistance.swap_tolerance
#print axioms Erdos722.CircleTestDistance.block_pair_count
#print axioms Erdos722.CircleTestDistance.separated_pairs_budget
