import Green51MesoscopicShearRank
import Green51PrescribedOmissionRepair
import Green51PhysicalOmissionLabels

/-! # Selecting the shear of one extra cubic graph to prescribe its residual omissions -/

open scoped Pointwise

open Finset Green51FibreBalance Green51LabelledOmissions Green51LabelledCoverPaths Green51SparseOrbitCounts
open Green51FrobeniusCubicOrbit Green51RandomCubicWindow Green51PowerOrbitOptima Green51PowerSubspaceCovers
open Green51BalancedOmissions Green51PunctureUnions Green51TwistedGraphs Green51QuarticGraphs
open scoped Classical Pointwise

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def afterOne {n : ℕ} (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K)
    (a : Kˣ) (b c : K) : Finset (K×K) :=
  (uncovered z e v).filter (fun p =>
    p ∉ graph (polynomial (a:K) b c e)+graph (polynomial (a:K) b c e))

theorem one_row_identity {n m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K) (a : Kˣ) (b c : K) :
    let d := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    let S := rowLabels (cells K d) w v
    afterOne z e v a b c=liftCells K d (S.filter (fun p => Algebra.trace F K ((b/(a:K))*p.1+p.2/(a:K))=w)) := by
  classical
  ext ⟨h,y⟩
  simp only [afterOne,uncovered_eq_lift hm dim,liftCells,mem_filter,mem_univ,true_and,Prod.fst,Prod.snd]
  by_cases nh : h=0
  · simp [nh]
  · simp only [ne_eq,nh,not_false_eq_true,true_and]
    apply and_congr_right
    intro _
    exact physical_point_test hm dim (fun _ : Fin 1 => (a:K)) (fun _ => b) (fun _ => c)
      (fun _ => a.ne_zero) e nh y 0

noncomputable def shatters {n : ℕ} (m e : ℕ) (z : Fin n → K) (v : Fin n → Kˣ×K) : Prop :=
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels (cells K d) w v
  ∀ a : Kˣ,∀ T ⊆ S,∃ b : K,∀ c : K,afterOne z e v a b c=liftCells K d T

theorem shatters_of_rank {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : Fin n → K) (v : Fin n → Kˣ×K) :
    let d := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    let S := rowLabels (cells K d) w v
    ¬weakProjection (orbit K d) univ S → shatters m e z v := by
  dsimp only
  intro good
  unfold shatters
  dsimp only
  intro a T sub
  obtain ⟨b,hb⟩ := prescribe_remaining _ _ T (fun p hp => ((row_label_test _ _ _ p).mp hp).1) good sub _ a
  exact ⟨b,fun c => (one_row_identity hm dim z e v a b c).trans (congrArg (liftCells K _) hb)⟩

theorem shattering_failure {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e : ℕ) (z : (Fin n → Kˣ×K) → Fin n → K) :
    let d := 2^(e+m)-3
    let H := orbit K d
    let q := (Fintype.card K:ℝ)
    event_mean (fun v => ¬shatters m e (z v) v) ≤
      n/q+q*rate n+orbitError K d*Real.exp ((H.card:ℝ)*(q*rate n)) := by
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤e+m by omega)
  let d := 2^(e+m)-3
  have pos : 0<d := by dsimp [d];omega
  apply le_trans _ (projection_budget (K:=K) pos (-(Algebra.trace F K 1+1)) n)
  apply finite_mean_mono
  intro v
  split_ifs with bad weak weak
  · rfl
  · exact (bad (shatters_of_rank hm dim e (z v) v weak)).elim
  · norm_num
  · rfl

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.afterOne
#print axioms Green51AdaptiveShearRepair.one_row_identity
#print axioms Green51AdaptiveShearRepair.shatters
#print axioms Green51AdaptiveShearRepair.shatters_of_rank
#print axioms Green51AdaptiveShearRepair.shattering_failure
