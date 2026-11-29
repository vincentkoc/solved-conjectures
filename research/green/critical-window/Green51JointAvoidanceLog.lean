import Green51BoundedDirectionSpan
import Green51LogTileProbability

/-! # Uniform joint missing-direction probability for all ranks -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51DirectionCounts Finset Real
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]

def slopeBudget (r : ℕ) := r*2^r + tileConstant r
def logBudget (r : ℕ) := tileConstant r + 2*(slopeBudget r)^2

theorem joint_log_bound (S : Finset V) (nz : 0∉S) (non : S.Nonempty)
    {p : ℝ} (lo : 0≤p) (hi : p<1) (small : (slopeBudget S.card:ℝ)*p^2≤1/2) :
    0<survival S p ∧
    |Real.log (survival S p)+(S.card:ℝ)*(Fintype.card V:ℝ)*p^2/2| ≤
      (logBudget S.card:ℝ)*(Fintype.card V:ℝ)*p^3 := by
  obtain ⟨u,w,up,uc,ord,z,z₀,z₁,surv,err⟩ := bounded_tile S nz non lo hi
  let e : ℝ := (S.card:ℝ)*u/2
  have nonneg : 0≤(S.card:ℝ)*(u:ℝ) := by positivity
  have upper : e+tileConstant S.card≤(slopeBudget S.card:ℝ) := by
    have b := Nat.mul_le_mul_left S.card uc
    have c : (S.card:ℝ)*(u:ℝ)≤((S.card*2^S.card:ℕ):ℝ) := by exact_mod_cast b
    dsimp [e,slopeBudget]
    push_cast at *
    linarith
  have h := log_tile (e:=e) lo hi.le (Nat.cast_nonneg (tileConstant S.card)) z₁ upper small
    (by convert err using 2 <;> dsimp [e] <;> ring)
  have zp : 0<z := by linarith [h.1]
  refine ⟨surv ▸ pow_pos zp _,?_⟩
  have count : w≤Fintype.card V := ord ▸ Nat.le_mul_of_pos_right w up
  have cr : (w:ℝ)≤Fintype.card V := by exact_mod_cast count
  have lpos : 0≤(logBudget S.card:ℝ)*p^3 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg lo _)
  calc
    _ = |(w:ℝ)*(Real.log z+e*p^2)| := by rw [surv,Real.log_pow,ord]; dsimp [e]; push_cast; ring_nf
    _ = (w:ℝ)*|Real.log z+e*p^2| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg w)]
    _ ≤ (w:ℝ)*((logBudget S.card:ℝ)*p^3) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [logBudget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using h.2
    _ ≤ (Fintype.card V:ℝ)*((logBudget S.card:ℝ)*p^3) := mul_le_mul_of_nonneg_right cr lpos
    _ = _ := by ring

end Green51PoissonRows

#print axioms Green51PoissonRows.slopeBudget
#print axioms Green51PoissonRows.logBudget
#print axioms Green51PoissonRows.joint_log_bound
