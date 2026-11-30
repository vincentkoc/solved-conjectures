import Green39CoveredBlockEntrance
import Green39DirectedGapMarks

/-! # Trimming neighborhoods of a maximal packing of deleted sites -/

open Finset Green39CoveredBlockEntrance Green39DirectedGapMarks
open scoped Classical Pointwise

namespace Green39TrimmedHoleComponents

def separated (k : ℕ) (P : Finset ℕ) : Prop := ∀ x∈P, ∀ y∈P, x<y → x+k≤y

def hood (k h : ℕ) := Icc (h+1-k) (h+k-1)

noncomputable def trimmed (m k : ℕ) (P : Finset ℕ) :=
  range m \ P.biUnion (hood k)

/-- A maximum separated subfamily covers every hole by a neighborhood of radius strictly less
than the separation. Ties between maximum packings can be resolved arbitrarily. -/
theorem net (D : Finset ℕ) (k : ℕ) (positive : 0<k) :
    ∃ P⊆D, separated k P ∧ D⊆P.biUnion (hood k) ∧
      ∀ Q⊆D,separated k Q → Q.card≤P.card := by
  classical
  let candidates := D.powerset.filter (separated k)
  have empty : ∅∈candidates := by simp [candidates,separated]
  obtain ⟨P,hp,best⟩ := exists_max_image candidates card ⟨∅,empty⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hp
  have pd := mem_powerset.mp sub
  refine ⟨P,pd,sep,?_,fun Q qd qs => best Q (mem_filter.mpr ⟨mem_powerset.mpr qd,qs⟩)⟩
  intro x hx
  by_contra missing
  have outside (y) (hy : y∈P) : x∉hood k y := fun inH => missing (mem_biUnion.mpr ⟨y,hy,inH⟩)
  have fresh : x∉P := fun hh => outside x hh (mem_Icc.mpr ⟨by omega,by omega⟩)
  have extend : separated k (insert x P) := by
    intro y hy z hz order
    simp only [mem_insert] at hy hz
    rcases hy with rfl|hy <;> rcases hz with rfl|hz
    · omega
    · have miss := outside z hz
      simp only [hood,mem_Icc,not_and_or] at miss
      omega
    · have miss := outside y hy
      simp only [hood,mem_Icc,not_and_or] at miss
      omega
    · exact sep y hy z hz order
  have comp := best (insert x P) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx pd),extend⟩)
  rw [card_insert_of_notMem fresh] at comp
  omega

theorem length (m k : ℕ) (P : Finset ℕ) :
    m ≤ (trimmed m k P).card + 2*k*P.card := by
  have sub : range m ⊆ trimmed m k P ∪ P.biUnion (hood k) := by
    intro x hx
    by_cases h : x∈P.biUnion (hood k)
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have h := (card_le_card sub).trans (card_union_le ..)
  rw [card_range] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i∈P,2*k := by
      apply sum_le_sum
      intro i _
      rw [hood,Nat.card_Icc]
      by_cases zero : k=0
      · subst k;omega
      · omega
    _ = _ := by simp [Nat.mul_comm]

theorem boundaries (m k : ℕ) (P : Finset ℕ) (x : ℕ) (yes : x∈trimmed m k P)
    (edge : x+1∉trimmed m k P) :
    x∈insert (m-1) (P.image fun h => (h+1-k)-1) := by
  obtain ⟨xr,notH⟩ := mem_sdiff.mp yes
  have xm := mem_range.mp xr
  by_cases last : x+1=m
  · exact mem_insert.mpr (Or.inl (by omega))
  have rr : x+1∈range m := mem_range.mpr (by omega)
  have inH : x+1∈P.biUnion (hood k) := by
    by_contra no
    exact edge (mem_sdiff.mpr ⟨rr,no⟩)
  obtain ⟨h,hp,hin⟩ := mem_biUnion.mp inH
  have out : x∉hood k h := fun z => notH (mem_biUnion.mpr ⟨h,hp,z⟩)
  simp only [hood,mem_Icc,not_and_or] at hin out
  exact mem_insert_of_mem (mem_image.mpr ⟨h,hp,by omega⟩)

variable {p : ℕ}

noncomputable def inner (m k : ℕ) (P : Finset ℕ) : Finset (ZMod p) :=
  (trimmed m k P).image Nat.cast

theorem inner_card {m : ℕ} (fit : m≤p) (k : ℕ) (P : Finset ℕ) :
    (inner (p:=p) m k P).card=(trimmed m k P).card := by
  apply card_image_of_injOn
  intro x hx y hy eq
  have small {w} (h : w∈trimmed m k P) : w<p := (mem_range.mp (mem_sdiff.mp h).1).trans_le fit
  have v := congrArg ZMod.val eq
  simpa only [ZMod.val_natCast_of_lt (small hx),ZMod.val_natCast_of_lt (small hy)] using v

theorem exit_count (m k : ℕ) (P : Finset ℕ) :
    (exits (inner (p:=p) m k P)).card ≤ P.card+1 := by
  let V := insert (m-1) (P.image fun h => (h+1-k)-1)
  have sub : exits (inner (p:=p) m k P) ⊆ V.image Nat.cast := by
    intro y hy
    obtain ⟨inside,out⟩ := mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp inside
    refine mem_image.mpr ⟨x,boundaries m k P x hx ?_,rfl⟩
    intro h
    apply out
    exact mem_image.mpr ⟨x+1,h,by push_cast; rfl⟩
  calc
    _ ≤ (V.image (Nat.cast : ℕ → ZMod p)).card := card_le_card sub
    _ ≤ V.card := card_image_le
    _ ≤ _ := (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)


/-- Taking the holes directly from a cyclic template yields a smaller contained
template with a size and exit count controlled by the packing number. -/
theorem contained (T : Finset (ZMod p)) (m k : ℕ) (P : Finset ℕ)
    (cover : (range m).filter (fun j : ℕ => (j:ZMod p)∉T) ⊆ P.biUnion (hood k)) :
    inner m k P ⊆ T := by
  rintro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_contra bad
  obtain ⟨small,out⟩ := mem_sdiff.mp hx
  exact out (cover (mem_filter.mpr ⟨small,bad⟩))

theorem trim_of_packing (T : Finset (ZMod p)) {m k H : ℕ} (fit : m≤p) (pos : 0<k)
    (bound : ∀ (Q : Finset ℕ), Q ⊆ (range m).filter (fun j : ℕ => (j:ZMod p)∉T) → separated k Q → Q.card ≤ H) :
    ∃ U ⊆ T, m ≤ U.card+2*k*H ∧ (exits U).card ≤ H+1 := by
  obtain ⟨P,hd,sep,cover,_best⟩ := net ((range m).filter (fun j : ℕ => (j:ZMod p)∉T)) k pos
  have b := bound P hd sep
  refine ⟨inner m k P,contained T m k P cover,?_,(exit_count m k P).trans (Nat.add_le_add_right b 1)⟩
  rw [inner_card fit]
  exact (length m k P).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _)

#print axioms trim_of_packing

#print axioms net
#print axioms length
#print axioms boundaries
#print axioms inner_card
#print axioms exit_count

end Green39TrimmedHoleComponents
