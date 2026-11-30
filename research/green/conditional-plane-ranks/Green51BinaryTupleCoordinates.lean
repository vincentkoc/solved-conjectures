import Green51AnchoredRankCriterion

/-! # Counting full affine span through uniform matrix columns -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset Green53BasisHoles Green51OmissionHyperplaneWindow Module
open scoped Classical

noncomputable def points {k d : ℕ} (v : Fin k → Cube d) := univ.image v

def coordinates (d a : ℕ) : (Fin (a+1) → Cube d) ≃ Cube d × (Fin d → Cube a) where
  toFun v := (v 0,fun j i => v i.succ j - v 0 j)
  invFun z := Fin.cons z.1 (fun i j => z.2 j i + z.1 j)
  left_inv v := by
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    funext j
    simp
  right_inv z := by
    apply Prod.ext
    · rfl
    · funext j i
      simp

theorem points_cloud {a d : ℕ} (v : Fin (a+1) → Cube d) :
    points v = cloud (v 0) (fun i : Fin a => v i.succ - v 0) := by
  ext y
  constructor
  · rintro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine Fin.cases (mem_insert_self ..) (fun j => ?_) i
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨j,mem_univ _,by simp [add_comm]⟩
  · intro h
    rcases mem_insert.mp h with rfl|hi
    · exact mem_image_of_mem _ (mem_univ 0)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨j.succ,mem_univ _,by simp [add_comm]⟩

theorem rank_event {a d : ℕ} (v : Fin (a+1) → Cube d) :
    ¬enclosed (points v) ↔ LinearIndependent Bit ((coordinates d a v).2) := by
  rw [points_cloud]
  exact cloud_full_rank (v 0) (fun i j => v i.succ j - v 0 j)

private noncomputable def restrictSecond {α β γ : Type*} (e : α ≃ β × γ)
    (P : α → Prop) (Q : γ → Prop) (same : ∀ x,P x ↔ Q (e x).2) :
    {x // P x} ≃ β × {z // Q z} where
  toFun x := ((e x.1).1,⟨(e x.1).2,(same _).mp x.2⟩)
  invFun y := ⟨e.symm (y.1,y.2.1),(same _).mpr (by simpa using y.2.2)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := by
    apply Prod.ext
    · simp
    · apply Subtype.ext
      simp

theorem full_count {a d : ℕ} (room : d≤a) :
    Nat.card {v : Fin (a+1) → Cube d // ¬enclosed (points v)} =
      2^d * ∏ i : Fin d, (2^a-2^(i:ℕ)) := by
  have e : {v : Fin (a+1) → Cube d // ¬enclosed (points v)} ≃ Cube d × {u : Fin d → Cube a // LinearIndependent Bit u} :=
    restrictSecond (coordinates d a) (fun v => ¬enclosed (points v))
      (fun u : Fin d → Cube a => LinearIndependent Bit u) (fun v => rank_event v)
  rw [Nat.card_congr e,Nat.card_prod]
  have dim : finrank Bit (Cube a)=a := finrank_fin_fun ..
  rw [card_linearIndependent (K:=Bit) (V:=Cube a) (by simpa only [dim] using room),dim]
  simp [Green53BasisHoles.Cube,Bit,Nat.card_eq_fintype_card]

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.points_cloud
#print axioms Green51ConditionalPlaneRanks.rank_event
#print axioms Green51ConditionalPlaneRanks.full_count
