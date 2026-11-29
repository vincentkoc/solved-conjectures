import Erdos722SteinerTraceFlags

/-! Avoid every external block of a list of target designs while fixing a
closed point set pointwise. The targets need only satisfy the ordinary Steiner axioms. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv
noncomputable section

abbrev TraceRow {v : ℕ} (U : Finset (Fin v)) (t m : ℕ) :=
  Fin m × ((r : Fin t) × (U.powersetCard r.val))

private def rowBound (v u t k r : ℕ) : ℝ :=
  (incidenceNumber v t k (r+1):ℝ) * incidenceNumber v t k r * (((v-u).choose (k-r):ℝ))⁻¹

private theorem all_rows {v t k m : ℕ} (U : Finset (Fin v)) :
    (∑ i : TraceRow U t m,rowBound v U.card t k i.2.1.val) =
      m*incidenceCharge v U.card t k := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,sum_const,card_univ,Fintype.card_coe,card_powersetCard,
    Fintype.card_fin,nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun r => (U.card.choose r:ℝ)*rowBound v U.card t k r)]
  unfold incidenceCharge rowBound
  simp only [mul_assoc]

/-- Add a relabelled design to an arbitrary finite list. Every external source
block avoids all target blocks. All points of the prescribed set are fixed. -/
theorem extend_avoiding_list {v t k m : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (K : Fin m → Finset (Finset (Fin v)))
    (target : ∀ j,(K j).IsBlockDesign t k) (tk : t≤k) (U : Finset (Fin v))
    (closed : ∀ A∈D, ¬A⊆U → (A∩U).card<t)
    (small : ∀ r<t,2*(((v-U.card).choose (k-r):ℝ))⁻¹<1)
    (budget : 8*k*(m*incidenceCharge v U.card t k)≤1) :
    ∃ g : Perm (Fin v),(∀ x∈U,g x=x) ∧
      ∀ j A,A∈D → ¬A⊆U → A.map g.toEmbedding∉K j := by
  classical
  let L := TraceRow U t m
  let R (i : L) := i.2.2.val
  let r (i : L) := i.2.1.val
  have key (i : L) : R i⊆U ∧ (R i).card=r i := mem_powersetCard.mp i.2.2.property
  let d (i : L) := k-r i
  let F (i : L) := freeSide D U (R i)
  let G (i : L) := freeSide (K i.1) U (R i)
  have sF (i : L) (a) : (F i a).card=d i := (freeSide_size design U _ a).trans (by rw [(key i).2])
  have sG (i : L) (a) : (G i a).card=d i := (freeSide_size (target _) U _ a).trans (by rw [(key i).2])
  let q (i : L) := rowCharge (Fintype.card (FreePoints U)) d i
  have charge (i : L) : q i=(((v-U.card).choose (k-r i):ℝ))⁻¹ := by simp [q,rowCharge,d]
  have lo (i : L) : r i<t := i.2.1.isLt
  have count {H : Finset (Finset (Fin v))} (h : H.IsBlockDesign t k) (i : L) (x : FreePoints U) :
      pointCount (freeSide H U (R i)) x ≤ incidenceNumber v t k (r i+1) := by
    rw [←(key i).2]
    exact freeSide_count h tk U _ (key i).1 (by rw [(key i).2]; exact lo i) x
  have size {H : Finset (Finset (Fin v))} (h : H.IsBlockDesign t k) (i : L) :
      Fintype.card (traceFibre H U (R i)) ≤ incidenceNumber v t k (r i) := by
    rw [←(key i).2]
    exact traceFibre_size h tk U _ (by rw [(key i).2]; exact (lo i).le)
  have weighted (a b : ℕ) (i : L) (ha : a ≤ incidenceNumber v t k (r i+1))
      (hb : b ≤ incidenceNumber v t k (r i)) :
      (a:ℝ)*b*q i ≤ rowBound v U.card t k (r i) := by
    rw [charge,rowBound]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul ha hb
  have nonneg : 0≤(m:ℝ)*incidenceCharge v U.card t k := by
    unfold incidenceCharge
    positivity
  obtain ⟨g,avoid⟩ := exists_avoiding_rows F G d sF sG k _ (fun i => Nat.sub_le ..)
    (fun i => by change 2*q i<1; rw [charge]; exact small _ (lo i))
    (fun x => (sum_le_sum (s:=univ) (fun i _ => weighted _ _ i (count design i x)
      (size (target i.1) i))).trans_eq (all_rows U))
    (fun x => (sum_le_sum (s:=univ) (fun i _ => (by
      have b := weighted _ _ i (count (target i.1) i x) (size design i)
      rwa [mul_comm (pointCount (freeSide (K i.1) U (R i)) x:ℝ) (Fintype.card (traceFibre D U (R i)):ℝ)] at b))).trans_eq (all_rows U))
    nonneg budget
  refine ⟨Perm.ofSubtype g,lift_free_fixed U g,?_⟩
  intro j A hA external hit
  let B := A.map (Perm.ofSubtype g).toEmbedding
  obtain ⟨eq,onFree⟩ := trace_of_hit (B:=B) g rfl
  let i : L := ⟨j,⟨(A∩U).card,closed A hA external⟩,A∩U,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩
  let a : traceFibre D U (R i) := ⟨A,mem_filter.mpr ⟨hA,rfl⟩⟩
  let b : traceFibre (K j) U (R i) := ⟨B,mem_filter.mpr ⟨hit,eq.symm⟩⟩
  exact avoid i a b onFree

#print axioms extend_avoiding_list
end
end Erdos722.SubsystemPacking
