import Green51VisibleLineObstructions
import Green51FiniteParallelLineRepair

/-! # Repairing a class of lines under local omission bounds -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem contract_visible {A B : Finset K} (full : A+B=univ) (Y : Finset Q)
    (D T Z : Finset (Q × K)) (two : ∀ h : Q,h+h=0) (cleanD : ∀ d ∈ D,d.1≠0)
    (safe : Disjoint (T+T) D) (target : ∀ z ∈ Z,z.1 ∈ Y) {k : ℕ} (kp : 0 < k)
    (phase : ∀ z ∈ Z,(forbiddenMoves full (visible D Y z.1) z.1 z.2).card*(2*k) ≤ Fintype.card (Kˣ × (Q → K)))
    (shift : 2*D.card*T.card*(2*k) ≤ Fintype.card (Q × K)) :
    ∃ C : Finset (Q × K),T ⊆ C ∧ C.card ≤ T.card+(A.card+Y.card*B.card) ∧
      Disjoint (C+C) D ∧ (Z.filter fun z => z ∉ C+C).card*k ≤ Z.card := by
  classical
  have positive : 0 < 2*k := by omega
  obtain ⟨m,mscore⟩ := pick_few Z (fun z => forbiddenMoves full (visible D Y z.1) z.1 z.2) positive phase
  let outside (z : Q × K) := externalMoves D T (leftLabel full z.1 z.2 m) (rightLabel full z.1 z.2 m)
  have cap : ∀ z ∈ Z,(outside z).card*(2*k) ≤ Fintype.card (Q × K) :=
    fun z _ => (Nat.mul_le_mul_right _ (external_budget D T _ _)).trans shift
  obtain ⟨g,gscore⟩ := pick_few Z outside positive cap
  let P := rowBank Y A B (m.1 : K) m.2
  let C := extend D T P g
  let F := Z.filter fun z => m ∈ forbiddenMoves full (visible D Y z.1) z.1 z.2
  let E := Z.filter fun z => g ∈ outside z
  let M := Z.filter fun z => z ∉ C+C
  have sub : M ⊆ F ∪ E := by
    rintro ⟨j,x⟩ hz
    obtain ⟨mem,miss⟩ := mem_filter.mp hz
    by_cases first : m ∈ forbiddenMoves full (visible D Y j) j x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,first⟩)
    by_cases second : g ∈ outside (j,x)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,second⟩)
    exact False.elim (miss (visible_witness full D T two cleanD (target _ mem) x m g first second))
  have pair (v : Q × K) : v+v=0 := Prod.ext (two _) (CharTwo.add_self_eq_zero _)
  obtain ⟨inc,sz,sc⟩ := safe_extension pair D T P g safe
  refine ⟨C,inc,sz.trans (Nat.add_le_add_left (bank_card Y A B (m.1 : K) m.2) _),sc,?_⟩
  have count : M.card ≤ F.card+E.card := (card_le_card sub).trans (card_union_le _ _)
  change F.card*(2*k) ≤ Z.card at mscore
  change E.card*(2*k) ≤ Z.card at gscore
  change M.card*k ≤ Z.card
  nlinarith only [Nat.mul_le_mul_right k count,mscore,gscore]

theorem fill_visible {A B : Finset K} (full : A+B=univ) (Y : Finset Q) (D : Finset (Q × K))
    (two : ∀ v : Q,v+v=0) (safe : ∀ d ∈ D,d.1≠0) {h k : ℕ} (kp : 0 < k)
    (fib : ∀ j ∈ Y,(D.filter fun d => d.1=j).card ≤ h)
    (room : ∀ j ∈ Y,(2*(visible D Y j).card*(Fintype.card Kˣ*B.card)+
      h*((A-A).card+(B-B).card)*Fintype.card K)*(2*k) ≤ Fintype.card Kˣ*Fintype.card K) (n : ℕ) :
    ∀ T Z : Finset (Q × K),Disjoint (T+T) D → (∀ z ∈ Z,z.1 ∈ Y) → Disjoint Z D →
      2*D.card*(T.card+n*(A.card+Y.card*B.card))*(2*k) ≤ Fintype.card (Q × K) →
      Z.card < k^n → ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+n*(A.card+Y.card*B.card) ∧
        Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let L := A.card+Y.card*B.card
  induction n with
  | zero =>
    intro T Z clean _ _ _ small
    have card : Z.card=0 := by simpa using small
    exact ⟨T,Subset.rfl,by simp,clean,by simp [card_eq_zero.mp card]⟩
  | succ n ih =>
    intro T Z clean rows allow cap small
    have base : 2*D.card*T.card*(2*k) ≤ Fintype.card (Q × K) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))).trans cap
    have phase (z : Q × K) (hz : z ∈ Z) :=
      phase_capacity full (visible D Y z.1) (fun d hd => safe d (mem_filter.mp hd).1)
        (fun bad => disjoint_left.mp allow hz (mem_filter.mp bad).1) h k
        (le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) (fib _ (rows z hz)))
        (room z.1 (rows z hz))
    obtain ⟨C,inc,sz,sc,cut⟩ := contract_visible full Y D T Z two safe clean rows kp phase base
    let M := Z.filter fun z => z ∉ C+C
    have next : M.card < k^n := by
      exact Nat.lt_of_mul_lt_mul_right ((lt_of_le_of_lt cut small).trans_eq (pow_succ k n))
    have cc : C.card+n*L ≤ T.card+(n+1)*L := by
      change C.card ≤ T.card+L at sz
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨W,cw,budget,ss,cover⟩ := ih C M sc (fun z hz => rows z (mem_filter.mp hz).1)
      (allow.mono_left (filter_subset _ _))
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cc)).trans cap) next
    refine ⟨W,inc.trans cw,budget.trans cc,ss,?_⟩
    intro z hz
    by_cases known : z ∈ C+C
    · exact add_subset_add cw cw known
    · exact cover (mem_filter.mpr ⟨hz,known⟩)

end Green51SharedLines

#print axioms Green51SharedLines.contract_visible
#print axioms Green51SharedLines.fill_visible
