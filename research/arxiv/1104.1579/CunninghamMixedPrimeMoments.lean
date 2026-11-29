import CunninghamJointMomentResidues

/-! Mixed raw moments of residue counts at prime inputs, compared with
independent uniform unit classes at distinct primes. Each position in
the product may request a different collection of residues. -/
namespace CunninghamChain.OrbitMoments
open Finset PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def score (S : Finset ℕ) (B : (q : ℕ)→Finset (ZMod q)) (p : ℕ) : ℝ :=
  ∑ q∈S,if (p:ZMod q)∈B q then 1 else 0

theorem mixed_moment_error (x k y C : ℕ) (S : Finset ℕ) (hy : 1≤y) (cp : 1≤C)
    (pr : ∀ q∈S,q.Prime) (small : ∀ q∈S,q≤y)
    (B : Fin k→(q : ℕ)→Finset (ZMod q))
    (unit : ∀ i,∀ q∈S,∀ a∈B i q,IsUnit a) (size : ∀ i,∀ q∈S,(B i q).card≤C) :
    |(∑ p∈x.primesLE,∏ i,score S (B i) p)-
        x.primeCounting*(∑ u∈Fintype.piFinset (fun _ : Fin k => S),jointWeight u B)| ≤
      ((C:ℝ)^k*(k:ℝ)^k)*∑ m∈Icc 1 (y^k),E x m := by
  let V := Fintype.piFinset (fun _ : Fin k => S)
  let n (u : Fin k→ℕ) := (x.primesLE.filter fun p : ℕ => ∀ i,(p:ZMod (u i))∈B i (u i)).card
  have expand (p : ℕ) : (∏ i,score S (B i) p) =
      ∑ u∈V,if ∀ i,(p:ZMod (u i))∈B i (u i) then (1:ℝ) else 0 := by
    unfold score
    rw [←sum_prod_piFinset]
    apply sum_congr rfl
    intro u _
    by_cases all : ∀ i,(p:ZMod (u i))∈B i (u i)
    · simp [all]
    · push Not at all
      obtain ⟨j,no⟩ := all
      rw [if_neg (fun h => no (h j))]
      exact prod_eq_zero (mem_univ j) (if_neg no)
  have eq : (∑ p∈x.primesLE,∏ i,score S (B i) p) = ∑ u∈V,(n u:ℝ) := by
    simp_rw [expand]
    rw [sum_comm]
    simp [n,sum_boole]
  rw [eq,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ u∈V,(C:ℝ)^k*E x (squarefreeModulus u) := by
      apply sum_le_sum
      intro u hu
      have mem (i : Fin k) := (Fintype.mem_piFinset.mp hu) i
      exact tuple_discrepancy x k C cp u B (fun i => pr _ (mem i)) (fun i => unit i _ (mem i))
        (fun i => size i _ (mem i))
    _ = _ := by rw [←mul_sum]
    _ ≤ (C:ℝ)^k*((k:ℝ)^k*∑ m∈Icc 1 (y^k),E x m) := mul_le_mul_of_nonneg_left
      (tuple_modulus_budget S k y hy pr small (E x) (E_nonneg x)) (by positivity)
    _ = _ := by ring

#print axioms mixed_moment_error
end
end CunninghamChain.OrbitMoments
