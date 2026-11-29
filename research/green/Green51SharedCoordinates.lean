import Green51TwoSiteCounting
import Green51SixPointMatchings
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Two-site cancellation on shared coordinates -/

open Finset
namespace Green51SixBlocks
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- For a coordinate read at two distinct sites, the other sites can be kept fixed. -/
theorem reset_two (v : ι → State → Tag) (i j : ι) (ne : i ≠ j)
    (atI : ∀ t : Tag, t ≠ 0 → ∃ a, v i a=t)
    (atJ : ∀ t : Tag, t ≠ 0 → ∃ a, v j a=t) (x : ι → State) :
    ∃ y : ι → State, (∑ b, v b (y b))=0 ∧ ∀ b, b ≠ i → b ≠ j → y b=x b := by
  classical
  let C := ((univ : Finset ι).erase i).erase j
  let c := ∑ b ∈ C, v b (x b)
  obtain ⟨s, t, hs, ht, eq⟩ := two_nonzero (-c)
  obtain ⟨a, ha⟩ := atI s hs
  obtain ⟨d, hd⟩ := atJ t ht
  let y (b : ι) := if b=i then a else if b=j then d else x b
  have away (b : ι) (hi : b ≠ i) (hj : b ≠ j) : y b=x b := by simp [y, hi, hj]
  refine ⟨y,?_, away⟩
  have tail : (∑ b ∈ C, v b (y b))=c := by
    apply sum_congr rfl
    intro b hb
    have hj := mem_erase.mp hb
    rw [away b (mem_erase.mp hj.2).1 hj.1]
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hj]
  change v i (y i) + (v j (y j)+∑ b ∈ C, v b (y b))=0
  rw [tail]
  simp only [y, if_pos rfl, if_true, if_neg ne.symm, ha, hd,← add_assoc, eq, neg_add_cancel]

def block_signal (Q : ι → Edge → Finset β) (b : ι) (x : State) (z : β) : Tag :=
  localTag x (fun j => decide (z ∈ Q b (x.1, j)))

theorem block_hits (Q : ι → Edge → Finset β) {b : ι} {e : Edge} {z : β} (hit : z ∈ Q b e)
    (t : Tag) (hz : t ≠ 0) : ∃ x, block_signal Q b x z=t := by
  let mask (j : Fin 3) := decide (z ∈ Q b (e.1, j))
  have yes : mask e.2 = true := decide_eq_true hit
  obtain ⟨x, hx, hv⟩ := local_surjects e.1 mask ⟨e.2, yes⟩ t hz
  exact ⟨x, by simpa only [block_signal, hx, mask] using hv⟩

def shared (Z : Finset β) (Q : ι → Edge → Finset β) : Finset β :=
  Z.filter fun z => ∃ b c : ι, b ≠ c ∧ (∃ i : Edge, z ∈ Q b i) ∧ (∃ j : Edge, z ∈ Q c j)

/-- Every shared coordinate can be killed by two fixed block choices. -/
theorem shared_bound (Z : Finset β) (Q : ι → Edge → Finset β) (d : ℕ)
    (cap : ∀ x : ι → State, (Z.filter (fun z => (∑ b, block_signal Q b (x b) z)=0)).card ≤ d) :
    (shared Z Q).card ≤ 900 * d := by
  classical
  let dead (x : ι → State) := Z.filter fun z => (∑ b, block_signal Q b (x b) z)=0
  have repair (z) (h : z ∈ shared Z Q) := (mem_filter.mp h).2
  have bound := two_site_average (shared Z Q) dead d cap (by
    intro z hz
    obtain ⟨b, c, bc, ⟨i, hi⟩, ⟨j, hj⟩⟩ := repair z hz
    refine ⟨b, c,?_⟩
    intro x
    obtain ⟨y, h, hy⟩ := reset_two (fun a u => block_signal Q a u z) b c bc (block_hits Q hi) (block_hits Q hj) x
    exact ⟨y, mem_filter.mpr ⟨(mem_filter.mp hz).1, h⟩, hy⟩)
  have count : Fintype.card State=30 := by decide
  rw [count] at bound
  omega
end Green51SixBlocks
#print axioms Green51SixBlocks.reset_two
#print axioms Green51SixBlocks.block_signal
#print axioms Green51SixBlocks.block_hits
#print axioms Green51SixBlocks.shared
#print axioms Green51SixBlocks.shared_bound
