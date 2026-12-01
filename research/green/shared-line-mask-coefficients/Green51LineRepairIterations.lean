import Green51FiniteParallelLineRepair

/-! # An exact repair after finitely many parallel-line contractions -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem fill_rows {A B : Finset K} (full : A+B=univ) (Y : Finset Q) (D : Finset (Q × K))
    (two : ∀ v : Q,v+v=0) (safe : ∀ d ∈ D,d.1≠0)
    (h k : ℕ) (kp : 0 < k) (fib : ∀ j ∈ Y,(D.filter fun d => d.1=j).card ≤ h)
    (room : (2*D.card*(Fintype.card Kˣ*B.card)+h*((A-A).card+(B-B).card)*Fintype.card K)*(2*k)
      ≤ Fintype.card Kˣ*Fintype.card K) (n : ℕ) :
    ∀ T Z : Finset (Q × K),Disjoint (T+T) D → (∀ z ∈ Z,z.1 ∈ Y) → Disjoint Z D →
      2*D.card*(T.card+n*(A.card+Y.card*B.card))*(2*k) ≤ Fintype.card (Q × K) →
      Z.card < k^n → ∃ W : Finset (Q × K),T ⊆ W ∧ W.card ≤ T.card+n*(A.card+Y.card*B.card) ∧
        Disjoint (W+W) D ∧ Z ⊆ W+W := by
  classical
  let L := A.card+Y.card*B.card
  induction n with
  | zero =>
    intro T Z clean _ _ _ small
    have card : Z.card=0 := by simpa using small
    exact ⟨T,Subset.rfl,by simp,clean,by simp [card_eq_zero.mp card]⟩
  | succ n ih =>
    intro T Z clean rows allow cap small
    have base : 2*D.card*T.card*(2*k) ≤ Fintype.card (Q × K) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))).trans cap
    obtain ⟨C,inc,sz,sc,cut⟩ := finite_step full Y D T Z two safe clean rows allow h k kp fib room base
    let M := Z.filter fun z => z ∉ C+C
    have next : M.card < k^n := by
      exact Nat.lt_of_mul_lt_mul_right ((lt_of_le_of_lt cut small).trans_eq (pow_succ k n))
    have cc : C.card+n*L ≤ T.card+(n+1)*L := by
      change C.card ≤ T.card+L at sz
      rw [Nat.add_mul,one_mul]
      omega
    obtain ⟨W,cw,budget,ss,cover⟩ := ih C M sc (fun z hz => rows z (mem_filter.mp hz).1)
      (allow.mono_left (filter_subset _ _))
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cc)).trans cap) next
    refine ⟨W,inc.trans cw,budget.trans cc,ss,?_⟩
    intro z hz
    by_cases known : z ∈ C+C
    · exact add_subset_add cw cw known
    · exact cover (mem_filter.mpr ⟨hz,known⟩)

end Green51SharedLines

#print axioms Green51SharedLines.fill_rows
