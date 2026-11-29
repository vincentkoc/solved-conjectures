import Green53CausalLayerCounts

/-! # Uniformly bounded sums with a choice of sign at each update -/

open scoped Pointwise

namespace Green53FiniteSigningTypes
open Finset
open scoped Classical
variable {m : ℕ}

noncomputable def scoreBox (m H : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(H:ℤ)) (H:ℤ)

theorem mem_scoreBox (H : ℕ) (v : Fin m → ℤ) : v∈scoreBox m H ↔ ∀ i, |v i|≤H := by
  simp only [scoreBox,Fintype.mem_piFinset,mem_Icc,abs_le]

theorem card_scoreBox (m H : ℕ) : (scoreBox m H).card=(2*H+1)^m := by
  classical
  have size : (Icc (-(H:ℤ)) (H:ℤ)).card=2*H+1 := by rw [Int.card_Icc]; omega
  simp [scoreBox,Fintype.card_piFinset,size]

/-- A state is the sum of distinct vectors from one finite box. -/
def feasible (B : Finset (Fin m → ℤ)) (t : Fin m → ℤ) : Prop :=
  ∃ M : Finset (Fin m → ℤ), M⊆B ∧ t=∑ v∈M,v

theorem zero_feasible (B : Finset (Fin m → ℤ)) : feasible B 0 :=
  ⟨∅,empty_subset _,by simp⟩

theorem signed_update (B : Finset (Fin m → ℤ)) (s v : Fin m → ℤ) (state : feasible B s) (mem : v∈B) :
    feasible B (s+v) ∨ feasible B (s-v) := by
  classical
  obtain ⟨M,inc,rfl⟩ := state
  by_cases used:v∈M
  · right
    refine ⟨M.erase v,(erase_subset _ _).trans inc,?_⟩
    exact sub_eq_iff_eq_add.mpr (sum_erase_add M (fun u => u) used).symm
  · left
    exact ⟨insert v M,insert_subset mem inc,by rw [sum_insert used,add_comm]⟩

theorem state_bound (H : ℕ) (s : Fin m → ℤ) (state : feasible (scoreBox m H) s) (i : Fin m) :
    |s i|≤((H*(2*H+1)^m:ℕ):ℤ) := by
  classical
  obtain ⟨M,inc,rfl⟩ := state
  rw [Finset.sum_apply]
  calc
    _ ≤ ∑ v∈M,|v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v∈M,(H:ℤ) := sum_le_sum fun v hv => ((mem_scoreBox H v).mp (inc hv)) i
    _ = (H:ℤ)*M.card := by simp [mul_comm]
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_left H ((card_le_card inc).trans_eq (card_scoreBox m H))

theorem paired_count {X : Type*} (A B : Finset X) (f : X → X) (inv : Function.Involutive f)
    (either : ∀ x∈A, x∈B ∨ f x∈B) : A.card ≤ 2*B.card := by
  classical
  have sub : A⊆B ∪ B.image f := by
    intro x hx
    rcases either x hx with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨f x,h,inv x⟩)
  have le := (card_le_card sub).trans (card_union_le B (B.image f))
  have im : (B.image f).card≤B.card := card_image_le
  omega
end Green53FiniteSigningTypes

#print axioms Green53FiniteSigningTypes.scoreBox
#print axioms Green53FiniteSigningTypes.mem_scoreBox
#print axioms Green53FiniteSigningTypes.card_scoreBox
#print axioms Green53FiniteSigningTypes.feasible
#print axioms Green53FiniteSigningTypes.zero_feasible
#print axioms Green53FiniteSigningTypes.signed_update
#print axioms Green53FiniteSigningTypes.state_bound
#print axioms Green53FiniteSigningTypes.paired_count
