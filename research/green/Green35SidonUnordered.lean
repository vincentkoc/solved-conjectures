import Green35SidonSparseLimit
import FormalConjectures.ErdosProblems.«158»

/-! Ordered caps and the unordered finite-set convention of Erdős 158. -/
namespace Green35Sidon
open Finset

def unordered (A : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ) :=
  (fiber A z).filter fun p => p.1≤p.2

private theorem swapped {A : Finset ℕ} {z : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ fiber A z ↔ p ∈ fiber A z := by
  simp only [fiber,mem_filter,mem_product,Prod.fst_swap,Prod.snd_swap]
  rw [Nat.add_comm];tauto

/-- At any integer sum the ordered count is twice the unordered count,
with one subtracted precisely when a diagonal pair occurs. -/
theorem double_count (A : Finset ℕ) (z : ℕ) :
    (fiber A z).card + ((fiber A z).filter (fun p => p.1=p.2)).card =
      2*(unordered A z).card := by
  let F := fiber A z
  let U := unordered A z
  let L := F.filter fun p => ¬p.1≤p.2
  let H := U.filter fun p => ¬p.1=p.2
  have split : U.card+L.card=F.card := card_filter_add_card_filter_not ..
  have d := card_filter_add_card_filter_not (s:=U) (fun p => p.1=p.2)
  have eq : U.filter (fun p => p.1=p.2) = F.filter (fun p => p.1=p.2) := by
    ext p
    simp only [U,unordered,F,mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩
  rw [eq] at d
  have rev : L.card=H.card := by
    apply card_bij' (s:=L) (t:=H) (fun p _ => p.swap) (fun p _ => p.swap)
    · intro p hp
      obtain ⟨hf,lt⟩ := mem_filter.mp hp
      simp only [H,U,unordered,mem_filter,Prod.fst_swap,Prod.snd_swap]
      exact ⟨⟨swapped.mpr hf,by omega⟩,by omega⟩
    · intro p hp
      obtain ⟨hu,ne⟩ := mem_filter.mp hp
      obtain ⟨hf,le⟩ := mem_filter.mp hu
      simp only [L,F,mem_filter,Prod.fst_swap,Prod.snd_swap]
      exact ⟨swapped.mpr hf,by omega⟩
    · intro p _;rfl
    · intro p _;rfl
  change F.card + (F.filter fun p => p.1=p.2).card = 2*U.card
  change (F.filter (fun p => p.1=p.2)).card+H.card=U.card at d
  omega

private theorem diagonal_le_one (A : Finset ℕ) (z : ℕ) :
    ((fiber A z).filter (fun p => p.1=p.2)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  rintro ⟨a,b⟩ ⟨c,d⟩ h h'
  obtain ⟨f,eq⟩ := mem_filter.mp h
  obtain ⟨f',eq'⟩ := mem_filter.mp h'
  have u := (mem_filter.mp f).2
  have v := (mem_filter.mp f').2
  change a+b=z at u
  change c+d=z at v
  change a=b at eq
  change c=d at eq'
  exact Prod.ext (by omega) (by omega)

/-- The factor two is exact for even ordered caps, including even target sums. -/
theorem b2_iff_ordered (A : Finset ℕ) (g : ℕ) :
    Erdos158.B2 g (A : Set ℕ) ↔ ∀ z, (fiber A z).card ≤ 2*g := by
  have counted (z : ℕ) : {p : ℕ × ℕ | p.1+p.2=z ∧ p.1≤p.2 ∧ p.1∈(A:Set ℕ) ∧ p.2∈(A:Set ℕ)} =
      (unordered A z : Set (ℕ × ℕ)) := by
    ext p;simp [unordered,fiber];tauto
  unfold Erdos158.B2
  simp_rw [counted,Set.encard_coe_eq_coe_finsetCard]
  constructor
  · intro h z
    have hu : (unordered A z).card ≤ g := by exact_mod_cast h z
    have eq := double_count A z
    omega
  · intro h z
    have eq := double_count A z
    have := diagonal_le_one A z
    have hf := h z
    exact_mod_cast (show (unordered A z).card ≤ g by omega)

#print axioms unordered
#print axioms double_count
#print axioms b2_iff_ordered
end Green35Sidon
