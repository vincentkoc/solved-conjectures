import Mathlib

/-! Exponential-polynomial coefficients are unique at nonzero frequencies. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def shift : Module.End K (ℕ → K) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharZero K] in
private theorem shifted (a : K) (f : K → K) (k n : ℕ) :
    (((shift - a • 1)^k : Module.End K (ℕ → K)) (fun j : ℕ => a^j*f j)) n =
      a^(n+k) * (fwdDiff 1)^[k] f (n:K) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    let g := ((shift - a • 1)^k : Module.End K (ℕ → K)) (fun j : ℕ => a^j*f j)
    change g (n+1) - a*g n = _
    dsimp only [g]
    rw [ih,ih,Function.iterate_succ_apply']
    simp only [fwdDiff,Nat.cast_add,Nat.cast_one]
    rw [show n+1+k=n+k+1 by omega,pow_succ,show n+(k+1)=n+k+1 by omega,pow_succ]
    ring

omit [CharZero K] in
private theorem generalized (a : K) (p : K[X]) :
    (fun n : ℕ => a^n*p.eval (n:K)) ∈ shift.genEigenspace a ⊤ := by
  apply Module.End.mem_genEigenspace_top.mpr
  refine ⟨p.natDegree+1,?_⟩
  apply LinearMap.mem_ker.mpr
  ext n
  rw [shifted a (fun x : K => p.eval x) (p.natDegree+1) n,p.fwdDiff_iter_degree_add_one_eq_zero]
  simp

omit [CharZero K] in
private theorem isolate {M : Type*} [AddCommGroup M] [Module K M] (V : K → Submodule K M)
    (indep : iSupIndep V) {s : Finset K} (g : K → M) (mem : ∀ x, g x∈V x)
    (zero : ∑ x ∈ s, g x=0) {a : K} (ha : a∈s) : g a=0 := by
  classical
  let T := ⨆ (j : K) (_ : j≠a), V j
  have rest : (∑ x ∈ s.erase a, g x) ∈ T := by
    apply Submodule.sum_mem
    intro j hj
    have incl : V j ≤ T := le_iSup_of_le j (le_iSup_of_le (Finset.mem_erase.mp hj).1 le_rfl)
    exact incl (mem j)
  have neg : g a= -(∑ x ∈ s.erase a, g x) := by
    rw [←Finset.sum_erase_add _ _ ha] at zero
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have other : g a ∈ T := by rw [neg]; exact T.neg_mem rest
  exact Submodule.disjoint_def.mp (indep a) (g a) (mem a) other

/-- In a finite vanishing sum of polynomial multiples of geometric sequences, the
coefficient at every nonzero frequency vanishes as a polynomial. -/
theorem polynomial_coefficient {s : Finset K} {p : K → K[X]}
    (zero : ∀ n : ℕ, ∑ x ∈ s, x^n*(p x).eval (n:K) = 0) {a : K} (ha : a∈s) (nz : a≠0) :
    p a=0 := by
  classical
  let g (x : K) : ℕ → K := fun n => x^n*(p x).eval (n:K)
  have allzero : ∑ x ∈ s, g x = 0 := by ext n; simpa [g] using zero n
  let V (x : K) : Submodule K (ℕ → K) := (shift (K:=K)).genEigenspace x ⊤
  have ind : iSupIndep V := Module.End.independent_genEigenspace (shift (K:=K)) ⊤
  have atzero : g a=0 := isolate (M:=ℕ → K) V ind g (fun x => generalized x (p x)) allzero ha
  apply (p a).eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=K))).mono
  rintro _ ⟨n,rfl⟩
  exact (mul_eq_zero.mp (congrFun atzero n)).resolve_left (pow_ne_zero n nz)

#print axioms polynomial_coefficient
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
