import SingmasterLongestProfile

/-! Extremal lengths of consecutive runs of the original multiplicities. -/
namespace Singmaster.MultiplicityGaps

open Finset

def isRun (M len : ℕ) : Prop := ∃ x : ℕ,
  M.choose 3 ≤ x ∧ x+len ≤ (2*M).choose 3 + 1 ∧
  ∀ t, x≤t → t<x+len → hasBaseline t

noncomputable def longest (M : ℕ) : ℕ := by
  classical
  exact ((range ((2*M).choose 3 + 2)).filter (isRun M)).sup id

private theorem run_le {M len : ℕ} (run : isRun M len) : len ≤ longest M := by
  classical
  obtain ⟨x,_,hi,_⟩ := (show isRun M len from run)
  exact Finset.le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),run⟩)

private theorem tetra_step (n : ℕ) :
    (n+1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2

private theorem triangle_double (M : ℕ) : (2*M).choose 2 + M = 2*M^2 := by
  rcases M with _|M
  · decide
  rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have h : 2*(M+1)-1=2*M+1 := by omega
  rw [h]
  ring

private theorem run_upper {M len : ℕ} (hM : 6≤M) (run : isRun M len) :
    len ≤ (2*M).choose 2 := by
  obtain ⟨x,lo,hi,clean⟩ := run
  by_cases hlen : len=0
  · simp [hlen]
  have cap : x≤(M+M).choose 3 := by simpa [two_mul] using (show x≤(2*M).choose 3 by omega)
  have ex : ∃ j : ℕ, x ≤ (M+j).choose 3 := ⟨M,cap⟩
  let j := Nat.find ex
  have top : x≤(M+j).choose 3 := Nat.find_spec ex
  have jm : j≤M := Nat.find_min' ex cap
  have nj : 0<j := by
    by_contra! h
    have z : j=0 := by omega
    rw [z,Nat.add_zero] at top
    exact tetrahedral_defect hM (clean _ top (by omega))
  have before : (M+(j-1)).choose 3 < x := by
    have := Nat.find_min ex (show j-1<j by omega)
    omega
  have after : x+len ≤ (M+j).choose 3 := by
    by_contra! h
    exact tetrahedral_defect (by omega : 6≤M+j) (clean _ top h)
  have step := tetra_step (M+(j-1))
  rw [show M+(j-1)+1=M+j by omega] at step
  have mono := Nat.choose_le_choose 2 (show M+(j-1) ≤ 2*M by omega)
  omega

theorem longest_upper {M : ℕ} (hM : 6≤M) : longest M ≤ 2*M^2 := by
  classical
  unfold longest
  apply Finset.sup_le
  intro len h
  have := run_upper hM (mem_filter.mp h).2
  have calc' := triangle_double M
  simpa only [id_eq] using (show len≤2*M^2 by omega)

private theorem triangle_growth {a b : ℕ} (h : a ≤ b) :
    b.choose 2 ≤ a.choose 2 + b*(b-a) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have step := Nat.choose_succ_succ' (a+d) 1
    rw [Nat.choose_one_right] at step
    change (a+d+1).choose 2 = a+d+(a+d).choose 2 at step
    change (a+d+1).choose 2 ≤ a.choose 2 + (a+d+1)*(d+1)
    rw [step]
    nlinarith

open scoped Classical in
theorem longest_loss {M : ℕ} (hM : 6≤M) :
    2*M^2 ≤ longest M + 2*M*(((Ico M (2*M)).filter gapDefect).card+3) := by
  classical
  let b := ((Ico M (2*M)).filter gapDefect).card
  change 2*M^2 ≤ longest M + 2*M*(b+3)
  by_cases space : M+b < 2*M
  · obtain ⟨n,left,right,near,clean,_,_⟩ := last_clean_gap hM space
    change 2*M≤n+1+b at near
    have low := Nat.choose_le_choose 3 left
    have high := Nat.choose_le_choose 3 (show n+1≤2*M by omega)
    have step := tetra_step n
    have run : isRun M (n.choose 2-1) := by
      refine ⟨n.choose 3+1,by omega,by omega,?_⟩
      intro t ht ht'
      exact clean t (by omega) (by omega)
    have rr := run_le run
    have gr := triangle_growth (show n ≤ 2*M by omega)
    have mul := Nat.mul_le_mul_left (2*M) (show 2*M-n ≤ b+1 by omega)
    have total := triangle_double M
    nlinarith [Nat.sub_add_cancel (show 1≤n.choose 2 from
      (show 1=Nat.choose 2 2 by decide) ▸ Nat.choose_le_choose 2 (by omega : 2≤n))]
  · have mul := Nat.mul_le_mul_left (2*M) (show M≤b+3 by omega)
    nlinarith

#print axioms Singmaster.MultiplicityGaps.longest_upper
#print axioms Singmaster.MultiplicityGaps.longest_loss

end Singmaster.MultiplicityGaps
