import MaxwellOrderedGaps

/-! # The exact number of equilibria for positive collinear point charges -/

open Set
namespace Arxiv.«2607.27197».CollinearMaxwell

lemma point_injective (o u : Space) (hu : ‖u‖ = 1) : Function.Injective (point o u) := by
  intro a b he
  have hzero : (a - b) • u = 0 := by rw [← point_sub o u b a]; exact sub_eq_zero.mpr he
  apply sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right _)
  intro e
  simp [e] at hu

/-- For n+1 distinct ordered positive charges on any unit-speed line,
the full canonical equilibrium set has cardinality n. -/
theorem ordered_equilibria_encard {n : ℕ} (q s : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : StrictMono s) (o u : Space) (hu : ‖u‖ = 1) :
    (equilibria q (fun i => point o u (s i))).encard = n := by
  classical
  let t (i : Fin n) := (unique_scalar_gap q s hq hs i).choose
  have ht (i : Fin n) := (unique_scalar_gap q s hq hs i).choose_spec
  have hti (i : Fin n) : t i ∈ Ioo (s i.castSucc) (s i.succ) := (ht i).1.1
  have hmono : StrictMono t := by
    intro i j hij
    have hle : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact hij
    exact (hti i).2.trans ((hs.monotone hle).trans_lt (hti j).1)
  have heq : equilibria q (fun i => point o u (s i)) = range (fun i => point o u (t i)) := by
    ext x
    constructor
    · intro h
      obtain ⟨v,rfl⟩ := equilibrium_on_line (Nat.succ_pos n) q s hq o u h
      have hvreg (i) : v ≠ s i := by
        intro e
        exact h.1 ⟨i,congrArg (point o u) e.symm⟩
      have hv := (axial_equilibrium_iff q s o u hu v hvreg).mp h
      obtain ⟨hl,hr⟩ := zero_straddled q s hq hvreg hv
      obtain ⟨i,hi⟩ := covering_gap s hs hvreg hl hr
      exact ⟨i,congrArg (point o u) ((ht i).2 v ⟨hi,hv⟩).symm⟩
    · rintro ⟨i,rfl⟩
      have hvreg (j) : t i ≠ s j := by
        rcases gap_partition hs i j with h | h
        · exact (h.trans_lt (hti i).1).ne'
        · exact ((hti i).2.trans_le h).ne
      exact (axial_equilibrium_iff q s o u hu _ hvreg).mpr (ht i).1.2
  have inj : Function.Injective (fun i => point o u (t i)) := (point_injective o u hu).comp hmono.injective
  rw [heq, ← image_univ, inj.encard_image, encard_univ]
  simp

#print axioms Arxiv.«2607.27197».CollinearMaxwell.point_injective
#print axioms Arxiv.«2607.27197».CollinearMaxwell.ordered_equilibria_encard
end Arxiv.«2607.27197».CollinearMaxwell
