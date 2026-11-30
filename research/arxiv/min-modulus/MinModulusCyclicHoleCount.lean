import MinModulusSaturatedQuotientBasis
/-! Count the preimages of missing doubled or quadrupled residues in a finite cyclic group. -/
noncomputable section
open Finset
namespace Arxiv.«2607.08366».SubgroupPacking
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [IsAddCyclic K]

theorem preimage_budget (D : Finset K) {r : ℕ} (pos : 0<r) :
    ((univ : Finset K).filter fun x => r • x∈D).card ≤ D.card*r := by
  classical
  let S := (univ : Finset K).filter (fun x => r • x∈D)
  have part := card_eq_sum_card_fiberwise (s:=S) (t:=D) (f:=fun x => r • x) (fun _ hx => (mem_filter.mp hx).2)
  have each (y : K) : (S.filter (fun x => r • x=y)).card ≤ r := by
    let F := S.filter (fun x => r • x=y)
    by_cases e : F.Nonempty
    · obtain ⟨a,ha⟩ := e
      let T := (univ : Finset K).filter (fun x => r • x=0)
      have maps (x : K) (hx : x∈F) : x-a∈T := mem_filter.mpr ⟨mem_univ _,
        by rw [nsmul_sub,(mem_filter.mp hx).2,(mem_filter.mp ha).2,sub_self]⟩
      have b : F.card≤T.card := card_le_card_of_injOn (fun x => x-a) maps (fun _ _ _ _ h => sub_left_inj.mp h)
      exact b.trans (IsAddCyclic.card_nsmul_eq_zero_le pos)
    · change F.card≤r
      simp [not_nonempty_iff_eq_empty.mp e]
  change S.card≤_
  rw [part]
  exact (sum_le_sum (fun y _ => each y)).trans_eq (by simp)

theorem cyclic_hole_count (P D : Finset K) (nonzero : 0∉P)
    (hit : ∀ x∈P,3 • x≠0 → 4 • x≠0 → 2 • x∈D ∨ 4 • x∈D) :
    P.card ≤ 5+6*D.card := by
  classical
  let T (r : ℕ) := ((univ : Finset K).filter (fun x => r • x=0)).erase 0
  let S (r : ℕ) := (univ : Finset K).filter (fun x => r • x∈D)
  have tb (r : ℕ) (pos : 0<r) : (T r).card ≤ r-1 := by
    have has : (0:K)∈(univ.filter fun x : K => r • x=0) := by simp
    change ((univ.filter fun x : K => r • x=0).erase 0).card ≤ _
    rw [card_erase_of_mem has]
    exact Nat.sub_le_sub_right (IsAddCyclic.card_nsmul_eq_zero_le pos) _
  have p : P ⊆ T 3 ∪ T 4 ∪ S 2 ∪ S 4 := by
    intro x hx
    have nx : x≠0 := fun e => nonzero (e ▸ hx)
    by_cases h3 : 3 • x=0
    · simp [T,S,nx,h3]
    by_cases h4 : 4 • x=0
    · simp [T,S,nx,h4]
    rcases hit x hx h3 h4 with h|h <;> simp [T,S,h]
  have b := card_le_card p
  have u := card_union_le (T 3 ∪ T 4 ∪ S 2) (S 4)
  have w := card_union_le (T 3 ∪ T 4) (S 2)
  have j := card_union_le (T 3) (T 4)
  have t3 := tb 3 (by decide)
  have t4 := tb 4 (by decide)
  have v2 : (S 2).card≤D.card*2 := preimage_budget D (by decide)
  have v4 : (S 4).card≤D.card*4 := preimage_budget D (by decide)
  omega

#print axioms Arxiv.«2607.08366».SubgroupPacking.preimage_budget
#print axioms Arxiv.«2607.08366».SubgroupPacking.cyclic_hole_count
end Arxiv.«2607.08366».SubgroupPacking
