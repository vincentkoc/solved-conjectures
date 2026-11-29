import Green51SparseRootCountBounds
import Green51SparseBinomialLogs
import Green51SubexponentialRootBudget

/-! # Logarithmic upper and lower bounds for counts of rows admitting nonmaximum roots -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Real Green51OneHoleRoots Green51ExceptionalRoots Green51SparseRootExamples
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem cast_log_upper {a b : ℕ} (ha : 0< a) (h : a≤ b) : Real.log a ≤ Real.log b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

theorem cast_log_lower {a b : ℕ} (ha : 0< a) (h : a≤ b) : 0< b ∧ Real.log a ≤ Real.log b :=
  ⟨ha.trans_le h,cast_log_upper ha h⟩

theorem sparse_size_budget {d m : ℕ} (hd : 0 < d) (valid : d ≤ m) (ord : Fintype.card V=8*m) :
    (irregularRows V (4*d)).card ≤ Green51RootScarcity.overhead (4*d)*(8*m).choose d := by
  let k := 4*d
  have big : 1 < Fintype.card V := by omega
  by_cases ne : (irregularRows V k).Nonempty
  · obtain ⟨B,hB⟩ := ne
    have kb : 0 < k := by dsimp [k]; omega
    have hg := Green51RootScarcity.ambient_bound kb big (mem_filter.mp hB).1
    have hh : Fintype.card V ≤ (k+1)^2 := by nlinarith
    have sk := Nat.sqrt_le_self k
    have dk : d≤ k := by dsimp [k]; omega
    have bound := sparse_count_upper (V:=V) kb big (show k/4≤ Fintype.card V/2 by dsimp [k]; omega)
    have div : k/4=d := by dsimp [k]; omega
    rw [div] at bound
    have pref : (k.sqrt+1)*(Fintype.card V)^k.sqrt*(d+1) ≤ Green51RootScarcity.overhead k := calc
      _ ≤ (k+1)*((k+1)^2)^k.sqrt*(k+1) := Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hh _)) (by omega)
      _ = (k+1)^(2*k.sqrt+2) := by rw [←pow_mul,pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    rw [←ord]
    exact bound.trans (Nat.mul_le_mul_right _ pref)
  · change (irregularRows V k).card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ne]; simp

private theorem log_cap_of_budget {A O n d : ℕ} (a : 0 < A) (o : 0 < O) (hd : 0 < d) (valid : d ≤ n)
    (cap : A ≤ O*n.choose d) :
    Real.log A ≤ Real.log O+((d:ℝ)*Real.log ((n:ℝ)/d)+d) := by
  have h := cast_log_upper a cap
  rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast o.ne') (by exact_mod_cast (Nat.choose_pos valid).ne')] at h
  exact h.trans (add_le_add le_rfl (choose_log_cap hd valid))

theorem log_irregular_upper {d m : ℕ} (hd : 0 < d) (valid : d≤ m) (ord : Fintype.card V=8*m)
    (pos : 0 < (irregularRows V (4*d)).card) :
    Real.log (irregularRows V (4*d)).card ≤ Real.log (Green51RootScarcity.overhead (4*d))+
      ((d:ℝ)*Real.log ((8*m:ℕ)/(d:ℝ))+d) := by
  apply log_cap_of_budget pos _ hd (by omega) (sparse_size_budget (V:=V) hd valid ord)
  exact pow_pos (Nat.succ_pos _) _

theorem log_attaining_lower {n d s : ℕ} (seed : s< d) (small : 4*d≤2^n)
    (bound : (2^n-s).choose (d-s) ≤ (attainingRows V d).card) :
    (d-s:ℕ)*Real.log ((2^n:ℕ)/(4*(d:ℝ))) ≤ Real.log (attainingRows V d).card := by
  let m := 2^n
  have pos : 0< d-s := by omega
  have near : 2*(d-s) ≤ m-s := by dsimp [m]; omega
  have avail : 0 < (m-s).choose (d-s) := Nat.choose_pos (by omega)
  have flo := choose_log_floor pos near
  have dp : (0:ℝ)< d := by exact_mod_cast (show 0< d by omega)
  have sp : (0:ℝ)<(d-s:ℕ) := by exact_mod_cast pos
  have mp : (0:ℝ)< m := by dsimp [m]; positivity
  have msmall : 4*d≤ m := small
  have half : (m:ℝ)≤2*(m-s:ℕ) := by exact_mod_cast (show m≤2*(m-s) by omega)
  have f : ((d-s:ℕ):ℝ)≤ d := by exact_mod_cast Nat.sub_le d s
  have rat : (m:ℝ)/(4*d) ≤ (m-s:ℕ)/(2*(d-s:ℕ):ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right half dp.le,mul_le_mul_of_nonneg_left f mp.le]
  have h := Real.log_le_log (by positivity) rat
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (flo.trans (cast_log_upper avail bound))

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.cast_log_upper
#print axioms Green51SparseRootEntropy.cast_log_lower
#print axioms Green51SparseRootEntropy.sparse_size_budget
#print axioms Green51SparseRootEntropy.log_irregular_upper
#print axioms Green51SparseRootEntropy.log_attaining_lower
