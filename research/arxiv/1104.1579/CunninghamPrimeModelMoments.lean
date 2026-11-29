import CunninghamMixedPrimeMoments
import CunninghamUnitTupleLaw

/-! Uncentered mixed moments on the actual prime sample and on the
product space of independent unit residues. -/
namespace CunninghamChain.OrbitMoments
open Finset PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def unitScore (S : Finset ℕ) (B : (q : ℕ)→Finset (ZMod q)) (ω : UnitDraw S) : ℝ :=
  ∑ q : S,if (ω q:ZMod (q:ℕ))∈B q then 1 else 0

theorem model_mixed_moment (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)] {k : ℕ}
    (B : Fin k→(q : ℕ)→Finset (ZMod q)) (unit : ∀ i,∀ q∈S,∀ a∈B i q,IsUnit a) :
    unitAverage S (fun ω => ∏ i,unitScore S (B i) ω) =
      ∑ u∈Fintype.piFinset (fun _ : Fin k => S),jointWeight u B := by
  let hit (ω : UnitDraw S) (i : Fin k) (q : S) : ℝ := if (ω q:ZMod (q:ℕ))∈B i q then 1 else 0
  have eq (ω : UnitDraw S) : (∏ i,unitScore S (B i) ω)=∑ u : Fin k→S, ∏ i, hit ω i (u i) :=
    Fintype.prod_sum (hit ω)
  have avg : unitAverage S (fun ω => ∏ i,unitScore S (B i) ω) =
      ∑ u : Fin k→S,unitAverage S (fun ω => ∏ i,hit ω i (u i)) := by
    simp only [unitAverage,productAverage,eq,mul_sum]
    rw [sum_comm]
  rw [avg]
  calc
    _ = ∑ u : Fin k→S,jointWeight (fun i => (u i:ℕ)) B := sum_congr rfl fun u _ =>
      unit_tuple S u B (fun i => unit i _ (u i).2)
    _ = _ := by
      apply sum_bij (fun (u : Fin k→S) _ (i : Fin k) => (u i:ℕ))
      · intro u _
        exact Fintype.mem_piFinset.mpr fun i => (u i).2
      · intro u _ v _ eq
        funext i
        exact Subtype.ext (congrFun eq i)
      · intro u hu
        exact ⟨fun i => ⟨u i,(Fintype.mem_piFinset.mp hu) i⟩,mem_univ _,rfl⟩
      · intros;rfl

theorem prime_model_error (x k y C : ℕ) (S : Finset ℕ) [∀ q : S,NeZero (q:ℕ)]
    (hy : 1≤y) (cp : 1≤C) (pr : ∀ q∈S,q.Prime) (small : ∀ q∈S,q≤y)
    (B : Fin k→(q : ℕ)→Finset (ZMod q))
    (unit : ∀ i,∀ q∈S,∀ a∈B i q,IsUnit a) (size : ∀ i,∀ q∈S,(B i q).card≤C) :
    |(∑ p∈x.primesLE,∏ i,score S (B i) p)-
        x.primeCounting*unitAverage S (fun ω => ∏ i,unitScore S (B i) ω)| ≤
      ((C:ℝ)^k*(k:ℝ)^k)*∑ m∈Icc 1 (y^k),E x m := by
  rw [model_mixed_moment S B unit]
  exact mixed_moment_error x k y C S hy cp pr small B unit size

#print axioms model_mixed_moment
#print axioms prime_model_error
end
end CunninghamChain.OrbitMoments
