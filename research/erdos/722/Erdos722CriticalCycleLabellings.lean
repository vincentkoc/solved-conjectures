import Erdos722FullDirectionPacking
import Erdos722LinearCyclicSubpackings
import Erdos722RefinementOrbitCover

/-! A full cycle gives v pairwise disjoint copies of each prescribed canonical
critical-width design, including the original system. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv Equiv.Perm Filter CriticalDirections BlockRefinements
open scoped Classical
noncomputable section
variable {X : Type*}

private theorem conjugate_clear {D : Finset (Finset X)} {p g : Perm X} {h : ℕ}
    (clear : ∀ n,0<n → n≤h → ∀ A∈D,∀ B∈D,
      (A.map g.toEmbedding).map (p^n).toEmbedding≠B.map g.toEmbedding) :
    ∀ i j : ℕ,i<j → j≤h → Disjoint (powerCopy D (g⁻¹*p*(g⁻¹)⁻¹) i)
      (powerCopy D (g⁻¹*p*(g⁻¹)⁻¹) j) := by
  intro i j ij jh
  apply disjoint_consecutive _ ij jh
  intro n np nh A ha B hb hit
  apply clear n np nh A ha B hb
  rw [←hit,Finset.map_map,Finset.map_map]
  congr 1
  ext x
  change (p^n) (g x)=g (((g⁻¹*p*(g⁻¹)⁻¹)^n) x)
  rw [conj_pow]
  simp

def fullCyclePacking (v r : ℕ) (D : Finset (Finset (Fin v))) : Prop :=
  ∃ f : Perm (Fin v),f.IsCycle ∧ f.support=univ ∧ powerCopy D f 0=D ∧
    (∀ i,(powerCopy D f i).IsBlockDesign r (2*r)) ∧
    ((range v).image (powerCopy D f)).card=v ∧
    ∀ i j : ℕ,i<j → j<v → Disjoint (powerCopy D f i) (powerCopy D f j)

theorem canonical_full_cycle {r : ℕ} (hr : 14≤r) :
    ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r) → fullCyclePacking v r D := by
  filter_upwards [eventually_avoid_full_list hr,eventually_ge_atTop r] with v avoid size
  intro D des
  have thin (A) (ha : A∈D) (B) (hb : B∈D) (ne : A≠B) : (A∩B).card<r := by
    by_contra! meet
    exact ne (unique_carrier des meet ha hb inter_subset_left inter_subset_right)
  let p := finRotate v
  let S : Finset (Perm (Fin v)) := (range (v-1)).image (fun i => p^(i+1))
  have cycle : p.IsCycle := isCycle_finRotate_of_le (by omega)
  have full : p.support=univ := support_finRotate_of_le (by omega)
  have free (s) (hs : s∈S) (x : Fin v) : s x≠x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact free_powers_of_full_cycle p cycle full (by omega)
      (by rw [Fintype.card_fin];have := mem_range.mp hi;omega) x
  have cap : S.card≤v := card_image_le.trans ((card_range _).le.trans (Nat.sub_le ..))
  obtain ⟨g,good⟩ := avoid (Fin v) (Fintype.card_fin v) D des.1 thin S free cap
  let f := g⁻¹*p*(g⁻¹)⁻¹
  have clear (n) (np : 0<n) (nh : n≤v-1) := good (p^n) (by
    exact mem_image.mpr ⟨n-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel np]⟩)
  have apart (i j : ℕ) (lt : i<j) (small : j<v) : Disjoint (powerCopy D f i) (powerCopy D f j) :=
    conjugate_clear clear i j lt (by omega)
  obtain ⟨T,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin v))) (show r≤(univ : Finset (Fin v)).card by simpa using size)
  obtain ⟨A,⟨ha,_⟩,_⟩ := des.2 T sz
  have diff {i j : ℕ} (lt : i<j) (small : j<v) : powerCopy D f i≠powerCopy D f j := by
    intro eq
    have both := apart i j lt small
    rw [eq] at both
    have present : (powerCopy D f j).Nonempty := ⟨_,mem_map.mpr ⟨A,ha,rfl⟩⟩
    exact present.ne_empty ((disjoint_self_iff_empty _).mp both)
  refine ⟨f,cycle.conj,by dsimp only [f];rw [support_conj,full,map_univ_equiv],
    powerCopy_zero D f,fun i => RefinementPacking.relabel_design des (f^i),?_,apart⟩
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  rcases lt_trichotomy i j with h|h|h
  · exact (diff h (mem_range.mp hj) eq).elim
  · exact h
  · exact (diff h (mem_range.mp hi) eq.symm).elim

#print axioms fullCyclePacking
#print axioms canonical_full_cycle
end
end Erdos722.CriticalOrbitPacking
