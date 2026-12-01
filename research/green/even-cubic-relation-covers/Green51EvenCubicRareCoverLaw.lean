import Green51SampledCubicRelationUnion
import Green51RareRelationNormalization

/-! # the uniform relative error in the original labelled cover probability -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem catalogue_pos (n : ℕ) (large : 3 ≤ n) : 0 < 2^(n-1)-n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
  apply Nat.sub_pos_of_lt
  induction d with
  | zero => decide
  | succ d ih =>
    have ex : 3+(d+1)-1 = (3+d-1)+1 := by omega
    rw [ex,pow_succ]
    omega

noncomputable def coverProbability (z : I → K) (e : ℕ) : ℝ :=
  ((allCovers z e).card : ℝ)/Fintype.card (I → Kˣ×K)

theorem rare_law {m : ℕ} (dim : Module.finrank F K = m) (ev : Even m)
    (z : I → K) (e : ℕ) (large : 3 ≤ Fintype.card I)
    (room : 2*(Fintype.card I+3)+6*Nat.sqrt m ≤ m) :
    let L := 2^(Fintype.card I-1)-Fintype.card I
    |coverProbability z e*(Fintype.card K:ℝ)^2/L-1| ≤ 3/((Fintype.card K:ℝ)-1) := by
  classical
  let n := Fintype.card I
  let A := Fintype.card (Kˣ×K)
  let L := 2^(n-1)-n
  let q := Fintype.card K
  have aq : A = q*(q-1) := by simp [A,q,Fintype.card_prod,Fintype.card_units,Nat.mul_comm]
  have field_size : q = 2^m := by dsimp [q]; rw [Module.card_eq_pow_finrank (K := F),ZMod.card,dim]
  have few : L ≤ q := by
    rw [field_size]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by dsimp [n];omega))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨high,low⟩ := union_size (K := K) i
  rw [←physical_count dim ev z e room] at high low
  have rate := relative_count q A n L (allCovers z e).card Fintype.one_lt_card
    (by dsimp [n];omega) aq (catalogue_pos n large) few high low
  unfold coverProbability
  rw [Fintype.card_fun,Nat.cast_pow]
  change |((allCovers z e).card : ℝ)/(A:ℝ)^n*(q:ℝ)^2/(L:ℝ)-1| ≤ 3/((q:ℝ)-1)
  convert rate using 2 <;> ring

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.catalogue_pos
#print axioms Green51EvenRelationCovers.rare_law
