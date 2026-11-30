import ThetaHardyExtremeCutoff

/-! The possible limiting normalized contributions of any bounded number of original rows form a countable compact set. -/
noncomputable section
open Set Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBoundedRowValues

def poles : Set ℝ := insert 0 (range (fun n : ℕ => (n:ℝ)⁻¹))
def atoms : Set ℝ := poles ∪ (fun x : ℝ => -x) '' poles
def sums : ℕ → Set ℝ
  | 0 => {0}
  | k+1 => (fun z : ℝ×ℝ => z.1+z.2) '' (atoms ×ˢ sums k)

lemma compact_poles : IsCompact poles := by
  apply Tendsto.isCompact_insert_range
  simpa only [Function.comp_def] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma countable_poles : poles.Countable := (countable_range _).insert 0
theorem compact (k : ℕ) : IsCompact (sums k) := by
  have a : IsCompact atoms := compact_poles.union (compact_poles.image continuous_neg)
  induction k with
  | zero => exact isCompact_singleton
  | succ k ih => exact (a.prod ih).image (continuous_fst.add continuous_snd)

theorem countable (k : ℕ) : (sums k).Countable := by
  have a : atoms.Countable := countable_poles.union (countable_poles.image _)
  induction k with
  | zero => exact countable_singleton _
  | succ k ih => exact (a.prod ih).image _

lemma zero_atom : (0:ℝ)∈atoms := Or.inl (Or.inl rfl)
lemma positive_atom (n : ℕ) : (n:ℝ)⁻¹∈atoms := Or.inl (Or.inr ⟨n,rfl⟩)
lemma negative_atom (n : ℕ) : -(n:ℝ)⁻¹∈atoms := Or.inr ⟨_,Or.inr ⟨n,rfl⟩,rfl⟩

lemma add {k : ℕ} {x y : ℝ} (hx : x∈atoms) (hy : y∈sums k) : x+y∈sums (k+1) :=
  ⟨(x,y),⟨hx,hy⟩,rfl⟩

lemma nested : Monotone sums := by
  apply monotone_nat_of_le_succ
  intro k y hy
  simpa only [zero_add] using add zero_atom hy

end Arxiv.«2501.03234».ThetaHardyBoundedRowValues
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowValues.compact
#print axioms Arxiv.«2501.03234».ThetaHardyBoundedRowValues.countable
