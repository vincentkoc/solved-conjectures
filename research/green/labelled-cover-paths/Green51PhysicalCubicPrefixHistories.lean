import Green51PrescribedCubicFutureWords
import Green51PhysicalOmissionLabels

/-! # All nonvertical missing graph sums at every future prefix -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit Green51LabelledOmissions Green51RandomCubicWindow
open Green51PowerSubspaceCovers Green51PunctureUnions
open scoped Classical Pointwise

namespace Green51LabelledCoverPaths

noncomputable def liveLabels {α : Type*} {L : ℕ} (S : Finset α) (w : F)
    (bits : Fin L → Fin S.card → F) (t : Fin (L+1)) : Finset α :=
  (univ.filter (fun i => ∀ j : Fin L,j.val<t.val → bits j i=w)).image (listing S)

theorem live_test {α : Type*} {L : ℕ} (S : Finset α) (w : F) (f : Fin L → α → F)
    (t : Fin (L+1)) (p : α) :
    p∈liveLabels S w (fun j i => f j (listing S i)) t ↔ p∈S ∧ ∀ j : Fin L,j.val<t.val → f j p=w := by
  classical
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨(labelEquiv S i).property,(mem_filter.mp hi).2⟩
  · rintro ⟨hp,all⟩
    obtain ⟨i,hi⟩ := (tuple_mem _ _).mp ((listing_set S).symm ▸ hp)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [hi] using all⟩,hi⟩

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def physicalHistory {n L : ℕ} (e : ℕ) (z : Fin n → K) (v : Fin n → Kˣ×K)
    (a : Fin L → Kˣ) (b z' : Fin L → K) (t : Fin (L+1)) : Finset (K×K) :=
  (uncovered z e v).filter (fun p => ∀ j : Fin L,j.val<t.val →
    p∉graph (polynomial (a j:K) (b j) (z' j) e)+graph (polynomial (a j:K) (b j) (z' j) e))

noncomputable def liftedHistory {L : ℕ} (j : ℕ) (S : Finset (K×K)) (w : F)
    (bits : Fin L → Fin S.card → F) (t : Fin (L+1)) : Finset (K×K) :=
  liftCells K j (liveLabels S w bits t)

theorem physical_history_eq {n L m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : Fin n → K) (v : Fin n → Kˣ×K) (a : Fin L → Kˣ) (b z' : Fin L → K) :
    let j := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    let S := rowLabels (cells K j) w v
    physicalHistory e z v a b z'=liftedHistory j S w (futureWord S a b) := by
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels (cells K d) w v
  let f := fun (j : Fin L) (p : K×K) => Algebra.trace F K ((b j/(a j:K))*p.1+p.2/(a j:K))
  funext t
  ext ⟨h,y⟩
  change (h,y)∈(uncovered z e v).filter _ ↔ (h,y)∈liftCells K d (liveLabels S w (fun j i => f j (listing S i)) t)
  rw [uncovered_eq_lift hm dim]
  simp only [liftCells,mem_filter,mem_univ,true_and,live_test]
  by_cases nh : h=0
  · simp [nh]
  · simp only [Prod.fst,Prod.snd,ne_eq,nh,not_false_eq_true,true_and]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    exact physical_point_test hm dim (fun i => (a i:K)) b z' (fun i => (a i).ne_zero) e nh y i

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.liveLabels
#print axioms Green51LabelledCoverPaths.live_test
#print axioms Green51LabelledCoverPaths.physicalHistory
#print axioms Green51LabelledCoverPaths.liftedHistory
#print axioms Green51LabelledCoverPaths.physical_history_eq
