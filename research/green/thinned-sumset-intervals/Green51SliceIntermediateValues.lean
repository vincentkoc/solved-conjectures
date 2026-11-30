import Green51PopularLayerSwap

/-! # Intermediate values along single exchanges of a subsample -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem exchange_crossing {V : Type*} [DecidableEq V] {P A B : Finset V} {s : ℕ}
    (f : Finset V→ℝ) (L z : ℝ) (lp : 0≤L) (a : A⊆P) (b : B⊆P) (sa : A.card=s) (sb : B.card=s)
    (lo : f A≤z) (hi : z≤f B)
    (step : ∀ (T : Finset V) (x y : V), T.card+1=s → f (insert y T) ≤ f (insert x T)+L) :
    ∃ C⊆P,C.card=s ∧ z≤f C ∧ f C≤z+L := by
  classical
  by_cases eq : A=B
  · exact ⟨A,a,sa,eq ▸ hi,by linarith⟩
  have eo : A.card=B.card := sa.trans sb.symm
  have ab : ¬A⊆B := fun inc => eq (eq_of_subset_of_card_le inc eo.ge)
  have ba : ¬B⊆A := fun inc => eq (eq_of_subset_of_card_le inc eo.le).symm
  obtain ⟨x,xa,xb⟩ := Finset.not_subset.mp ab
  obtain ⟨y,yb,ya⟩ := Finset.not_subset.mp ba
  let T := A.erase x
  let D := insert y T
  have sz : T.card+1=s := by rw [←sa];exact card_erase_add_one xa
  have yn : y∉T := fun h => ya (mem_of_mem_erase h)
  have ds : D.card=s := (card_insert_of_notMem yn).trans sz
  have inc : D⊆P := insert_subset (b yb) ((erase_subset x A).trans a)
  have prev : insert x T=A := insert_erase xa
  have next := step T x y sz
  rw [prev] at next
  by_cases cross : z≤f D
  · exact ⟨D,inc,ds,cross,le_trans next (add_le_add_left lo L)⟩
  · exact exchange_crossing f L z lp inc b ds sb (le_of_not_ge cross) hi step
termination_by (A\B).card
decreasing_by
  have old : x∈A\B := mem_sdiff.mpr ⟨xa,xb⟩
  have reduction : D\B=(A\B).erase x := by
    ext w
    by_cases h : w=y
    · subst w;simp [D,T,yb]
    · simp [D,T,h,mem_sdiff,mem_erase,and_assoc,and_left_comm]
  rw [reduction]
  exact card_erase_lt_of_mem old

theorem sums_insert {n : ℕ} (T : Finset (Cube n)) (y : Cube n) :
    ((insert y T)+(insert y T)).card ≤ (T+T).card+(T.card+1) := by
  classical
  have inc : insert y T+insert y T ⊆ (T+T)∪(insert y T).image (fun x => x+y) := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    rcases mem_insert.mp hu with rfl|old
    · exact mem_union_right _ (mem_image.mpr ⟨v,hv,add_comm v _⟩)
    · rcases mem_insert.mp hv with rfl|vold
      · exact mem_union_right _ (mem_image.mpr ⟨u,mem_insert_of_mem old,rfl⟩)
      · exact mem_union_left _ (add_mem_add old vold)
  exact (card_le_card inc).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans (card_insert_le ..)) _))

theorem spectrum_mesh {n : ℕ} {P A B : Finset (Cube n)} {s : ℕ} (a : A⊆P) (b : B⊆P)
    (sa : A.card=s) (sb : B.card=s) {z : ℝ} (lo : ((A+A).card:ℝ)≤z) (hi : z≤(B+B).card) :
    ∃ C⊆P,C.card=s ∧ z≤((C+C).card:ℝ) ∧ ((C+C).card:ℝ)≤z+s := by
  refine exchange_crossing (fun C => ((C+C).card:ℝ)) s z (by positivity) a b sa sb lo hi ?_
  intro T x y sz
  have inc := card_le_card (add_subset_add (subset_insert x T) (subset_insert x T))
  have up := sums_insert T y
  exact_mod_cast (show (insert y T+insert y T).card≤(insert x T+insert x T).card+s by omega)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.exchange_crossing
#print axioms Green51ThinnedSumsetInterval.sums_insert
#print axioms Green51ThinnedSumsetInterval.spectrum_mesh
