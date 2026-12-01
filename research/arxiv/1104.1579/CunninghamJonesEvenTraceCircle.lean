import CunninghamJonesEvenTraceFamily
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A uniform bound on the integral obstruction that depends only on the degree and trace polynomial. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset
open scoped Classical
noncomputable section
variable {I L : Type*} [Fintype I] [Field L]

theorem numbered_roots (p : L[X]) (mon : p.Monic) (split : p.Splits)
    (degree : Fintype.card I=p.natDegree) : ∃ a : I → L, p=rootPolynomial a := by
  let l:=p.roots.toList
  have len : Fintype.card I=l.length := by simp [l,degree,split.natDegree_eq_card_roots]
  let e:=Fintype.equivFinOfCardEq len
  refine ⟨fun i => l.get (e i),?_⟩
  calc
    p = (p.roots.map (fun x => X-C x)).prod := split.eq_prod_roots_of_monic mon
    _ = (l.map (fun x => X-C x)).prod := by
      rw [←Multiset.prod_coe]
      change (Multiset.map _ p.roots).prod=(Multiset.map _ (l:Multiset L)).prod
      rw [show (l:Multiset L)=p.roots from Multiset.coe_toList _]
    _ = ∏ j : Fin l.length,(X-C (l.get j)) := by
      rw [←Fin.prod_ofFn]
      exact congrArg List.prod (List.ofFn_getElem_eq_map l (fun x => X-C x)).symm
    _ = rootPolynomial (fun i => l.get (e i)) := (e.prod_comp _).symm

theorem numbered_isRoot (a : I → L) (i : I) : (rootPolynomial a).IsRoot (a i) := by
  rw [IsRoot.def,rootPolynomial,eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

def obstructionBound (n : ℕ) (A : ℤ[X]) : ℕ := (max 1 (n*valueBound A))^(n.choose (n/2))

theorem unit_obstruction_bound (A : ℤ[X]) (s : Finset I) {n : ℕ} (degree : Fintype.card I=n)
    (hn : 0<n) {c : ℂ} (unit : ‖c‖=1) :
    ‖atValue (parameterPolynomial n A s) c‖ ≤ obstructionBound n A := by
  obtain ⟨a,fac⟩:=numbered_roots (I:=I) _ (shifted_shape hn c).1 (IsAlgClosed.splits _)
    (degree.trans (shifted_shape hn c).2.symm)
  have radius (i : I) : ‖a i‖ ≤ 2 :=
    unit_fibre_radius hn unit (fac.symm ▸ numbered_isRoot a i)
  let B:=max 1 (n*valueBound A)
  have sum_bound (t : Finset I) : ‖∑ i ∈ t, atValue A (a i)‖ ≤ (B:ℝ) := by
    calc
      _ ≤ ∑ _i ∈ t,(valueBound A:ℝ) := norm_sum_le_of_le _ (fun i _ => atValue_norm_bound A (radius i))
      _ = t.card*(valueBound A:ℝ) := by simp
      _ ≤ n*(valueBound A:ℝ) := by gcongr; exact_mod_cast t.card_le_univ.trans_eq degree
      _ ≤ _ := by exact_mod_cast le_max_right 1 (n*valueBound A)
  rw [parameter_eval,fac,obstruction_roots,norm_prod]
  calc
    _ ≤ ∏ _t ∈ (univ : Finset I).powersetCard s.card,(B:ℝ) :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun t _ => sum_bound t)
    _ = (B:ℝ)^(n.choose s.card) := by simp [Finset.card_powersetCard,degree]
    _ ≤ (B:ℝ)^(n.choose (n/2)) := by
      apply pow_le_pow_right₀ (by exact_mod_cast le_max_left 1 (n*valueBound A))
      exact Nat.choose_le_middle _ _
    _ = _ := by simp [B,obstructionBound]

theorem parameter_root_lt_bound (A : ℤ[X]) (s : Finset I) {n : ℕ} (degree : Fintype.card I=n)
    (hn : 0<n) (nonzero : parameterPolynomial n A s≠0) {m : ℕ}
    (root : obstruction A s (shifted n (m:ℤ))=0) : m<obstructionBound n A+1 := by
  apply integer_root_bound _ nonzero (fun _ => unit_obstruction_bound A s degree hn)
  simpa [atValue] using (parameter_eval n A s (m:ℤ)).trans root

#print axioms parameter_root_lt_bound
end
end CunninghamChain.JonesEvenTrace
