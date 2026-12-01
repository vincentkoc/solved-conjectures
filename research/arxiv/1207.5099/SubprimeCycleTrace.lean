import SubprimeCyclePathWeights

/-! A positive returning state forces a unit sum of positive reciprocal products. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

def Transfer.det (u : Transfer) : ℚ := u.a*u.e-u.b*u.c

def Transfer.act (u : Transfer) (z : ℚ × ℚ) : ℚ × ℚ :=
  (u.a*z.1+u.b*z.2,u.c*z.1+u.e*z.2)

theorem transfer_det {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {s : List ι} (hs : s.Nodup) :
    (matrixOf d s).det = (-1:ℚ)^s.length * weight d s.toFinset := by
  induction s with
  | nil => simp [Transfer.det, matrixOf, paths, weight, mass]
  | cons i t ih =>
    have ⟨hi,ht⟩ := List.nodup_cons.mp hs
    specialize ih ht
    rw [matrix_cons d hi]
    simp only [Transfer.det] at ih ⊢
    rw [List.length_cons, pow_succ, List.toFinset_cons, weight_insert d (by simpa using hi)]
    linear_combination -(1/(d i:ℚ))*ih

theorem Transfer.trace_of_fixed (u : Transfer) {z : ℚ × ℚ} (hx : z.1 ≠ 0)
    (hz : u.act z=z) : u.a+u.e = 1+u.det := by
  have h := congrArg Prod.fst hz
  have g := congrArg Prod.snd hz
  change u.a*z.1+u.b*z.2=z.1 at h
  change u.c*z.1+u.e*z.2=z.2 at g
  have prod : (u.a+u.e-(1+u.det))*z.1=0 := by
    unfold Transfer.det
    linear_combination (1-u.e)*h+u.b*g
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hx)

theorem closedPaths_mass {ι : Type*} [DecidableEq ι] (d : ι → ℕ) {s : List ι} (hs : s.Nodup)
    {z : ℚ × ℚ} (hx : z.1 ≠ 0) (hz : (matrixOf d s).act z=z) : mass d (closedPaths s) = 1 := by
  have h := Transfer.trace_of_fixed _ hx hz
  rw [transfer_det d hs] at h
  change mass d (paths s).a+(mass d (paths s).rest+weight d s.toFinset)=_ at h
  unfold closedPaths
  rw [mass_append,mass_append]
  split
  · rename_i he
    rw [he.neg_one_pow] at h
    change mass d (paths s).a + mass d (paths s).rest + 0 = 1
    linarith only [h]
  · rename_i he
    rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at h
    change mass d (paths s).a+mass d (paths s).rest+
      (weight d s.toFinset+(weight d s.toFinset+0))=1
    linarith only [h]

#print axioms Arxiv.«1207.5099».CycleHeight.transfer_det
#print axioms Arxiv.«1207.5099».CycleHeight.closedPaths_mass

end Arxiv.«1207.5099».CycleHeight
