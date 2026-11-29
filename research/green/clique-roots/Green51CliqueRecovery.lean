import Green51NearLargestFibres

/-! # Two exact size queries or one approximate root -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical

theorem two_size_queries (m n : ℕ) (hm : 2 ≤ m) (room : m+2 ≤ n)
    (R : Finset (Cube m)) (zero : 0 ∈ R) :
    ∃ P : Finset (Cube n × Cube m), ∃ Q : Finset (Cube (n+1) × Cube m),
      Exact R P ∧ (∀ A : Finset (Cube n × Cube m), Exact R A → A.card ≤ P.card) ∧
      Exact R Q ∧ (∀ A : Finset (Cube (n+1) × Cube m), Exact R A → A.card ≤ Q.card) ∧
      Q.card = P.card + 2^n * (SimpleGraph.addCayley (R : Set (Cube m))).cliqueNum := by
  classical
  obtain ⟨T,C,good,cap,_,_,_,all⟩ := sharp_cube_maximum m (by omega) R zero
  obtain ⟨P,repP,sizeP,topP⟩ := all n ((min_le_right _ _).trans room)
  obtain ⟨Q,repQ,sizeQ,topQ⟩ := all (n+1) ((min_le_right _ _).trans (by omega))
  have double : 2^(n+1)*T.card = 2*(2^n*T.card) := by rw [pow_succ]; ring
  rw [double] at sizeQ
  refine ⟨P,Q,repP,topP,repQ,topQ,?_⟩
  rw [cayley_maximum zero good cap]
  omega

theorem find_clique (m n : ℕ) (hm : 2 ≤ m) (room : m+2 ≤ n)
    (R : Finset (Cube m)) (zero : 0 ∈ R) :
    ∃ P : Finset (Cube n × Cube m), Exact R P ∧
      (∀ A : Finset (Cube n × Cube m), Exact R A → A.card ≤ P.card) ∧
      ∀ A : Finset (Cube n × Cube m), Exact R A → R.card + (P.card - A.card) < 2^n →
        ∃ w, let Γ := SimpleGraph.addCayley (R : Set (Cube m))
             Γ.IsNClique Γ.cliqueNum (rows A w) := by
  classical
  let Γ := SimpleGraph.addCayley (R : Set (Cube m))
  obtain ⟨P, rep, top, small⟩ := recover_clique m n hm room R zero
  refine ⟨P, rep, top, fun A hA gap => ?_⟩
  have safe (w : Cube n) : Γ.IsClique (rows A w) := by
    apply (cayley_clique_iff R (rows A w) zero).2
    intro v hv
    exact ((hA 0 v).1 ((vertical _ _).2 ⟨w,hv⟩)).resolve_left (not_not.mpr rfl)
  by_contra! none
  have short (w : Cube n) : (rows A w).card < Γ.cliqueNum := by
    refine lt_of_le_of_ne (safe w).card_le_cliqueNum ?_
    exact fun eq => none w ⟨safe w,eq⟩
  have full : (univ.filter fun w => (rows A w).card < Γ.cliqueNum) = univ := by simp [short]
  have few := small A hA
  change (univ.filter fun w => (rows A w).card < Γ.cliqueNum).card ≤ _ at few
  rw [full] at few
  have total : (univ : Finset (Cube n)).card = 2^n := by simp [Cube,Fintype.card_fun,F]
  omega

end Green51FibreGraphs

#print axioms Green51FibreGraphs.two_size_queries
#print axioms Green51FibreGraphs.find_clique
