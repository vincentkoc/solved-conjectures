import Green51BinarySubsampleCells
import Green51ConditionedSubsamples

/-! # Every sufficiently large sample has a cell that can supply all retained labels -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem heavy_cell {d r t : ℕ} (A : Finset (Cube (d+r))) (budget : 2^r*t≤A.card) :
    ∃ c : Cube r,t≤(A∩cell d c).card := by
  classical
  by_contra! light
  have eq (c : Cube r) : A∩cell d c=A.filter (fun x => ((split_chart d r) x).2=c) := by
    ext x;simp [cell_characterization]
  have sum := card_eq_sum_card_fiberwise (s:=A) (t:=(univ : Finset (Cube r))) (f:=fun x => ((split_chart d r) x).2)
    (fun x _ => mem_univ _)
  have strict := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun c _ => light c)
  simp_rw [eq] at strict
  rw [←sum,sum_const,smul_eq_mul,card_univ] at strict
  have size : Fintype.card (Cube r)=2^r := by simp [Cube,Fintype.card_pi]
  rw [size] at strict
  omega

noncomputable def cell_bad {r : ℕ} (d t : ℕ) (mu ε : ℝ) (c : Cube r) :=
  (sumset_failures d t mu ε).image (lift_cell c)

theorem cell_bad_card {r : ℕ} (d t : ℕ) (mu ε : ℝ) (c : Cube r) :
    (cell_bad d t mu ε c).card=(sumset_failures d t mu ε).card :=
  card_image_of_injective _ (lift_injective c)

theorem cell_bad_slice {r : ℕ} (d t : ℕ) (mu ε : ℝ) (c : Cube r) :
    cell_bad d t mu ε c ⊆ (cell d c).powersetCard t := by
  intro B h
  obtain ⟨V,f,rfl⟩ := mem_image.mp h
  exact mem_powersetCard.mpr ⟨image_subset_image (subset_univ _),
    (cell_lift_card _ _).trans (mem_powersetCard.mp (mem_filter.mp f).1).2⟩

theorem in_cell_bad {d r t : ℕ} (c : Cube r) {B : Finset (Cube (d+r))}
    (inc : B⊆cell d c) (sz : B.card=t) {mu ε : ℝ}
    (bad : ε≤|((B+B).card:ℝ)/(2:ℝ)^d-(1-exp (-mu))|) : B∈cell_bad d t mu ε c := by
  obtain ⟨V,rfl⟩ := lift_preimage inc
  rw [lifted_sums,cell_lift_card] at bad
  rw [cell_lift_card] at sz
  exact mem_image.mpr ⟨V,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,bad⟩,rfl⟩

theorem local_rate {d r s t : ℕ} (room : s≤2^(d+r)) (ts : t≤2^d) (mu ε : ℝ) (c : Cube r) :
    ((cell_failures univ (cell d c) s t (cell_bad d t mu ε c)).card:ℝ)/((2^(d+r)).choose s:ℝ) ≤
      ((sumset_failures d t mu ε).card:ℝ)/((2^d).choose t:ℝ) := by
  have h := cell_failure_count (subset_univ (cell d c)) s t (cell_bad d t mu ε c) (cell_bad_slice d t mu ε c)
  rw [cell_card,cell_bad_card] at h
  have size : (univ : Finset (Cube (d+r))).card=2^(d+r) := by simp [Cube,Fintype.card_pi]
  rw [size] at h
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos room) (by exact_mod_cast Nat.choose_pos ts)]
  exact_mod_cast h.trans_eq (Nat.mul_comm _ _)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.heavy_cell
#print axioms Green51ThinnedSumsetInterval.cell_bad
#print axioms Green51ThinnedSumsetInterval.cell_bad_card
#print axioms Green51ThinnedSumsetInterval.cell_bad_slice
#print axioms Green51ThinnedSumsetInterval.in_cell_bad
#print axioms Green51ThinnedSumsetInterval.local_rate
