import Green39IndependentHitting
import Green39RegularReadFamilies

/-! # The regular Bernoulli hitting bound used in Bollobás–Janson–Riordan, Remark 4.3 -/

open Finset Real Green39IndependentHitting Green39RegularReadFamilies Green39WeightedSubsetAverage
open scoped Classical

namespace Green39NewmanHittingBound

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]

theorem hitting (B : J → Finset X) {m t : ℕ} (size : ∀ j, (B j).card=m)
    (degree : ∀ x, (univ.filter fun j => x∈B j).card=t) (tp : 0<t)
    {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1) :
    avg p q univ (fun A => mark (∀ j, ¬Disjoint A (B j))) ≤
      (1-q^m)^((Fintype.card J:ℝ)/t) := by
  let D := fun x => univ.filter fun j => x∈B j
  let F := fun j (A : Finset X) => mark (¬Disjoint A (B j))
  let w := (t:ℝ)⁻¹
  have tr : (0:ℝ)<t := by exact_mod_cast tp
  have wp : 0<w := inv_pos.mpr tr
  have regular (x : X) : ((D x).card:ℝ)*w=1 := by change ((univ.filter fun j => x∈B j).card:ℝ)*((t:ℝ)⁻¹)=1;rw [degree,mul_inv_cancel₀ tr.ne']
  have reads (x : X) (j : J) (skip : j∉D x) (A : Finset X) : F j (insert x A)=F j A := by
    have out : x∉B j := fun h => skip (mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [F,disjoint_insert_left,out]
  have point (A : Finset X) : mark (∀ j, ¬Disjoint A (B j))=∏ j, (F j A)^w := by
    by_cases all : ∀ j, ¬Disjoint A (B j)
    · simp [F,mark,all]
    · obtain ⟨j,hj⟩ := not_forall.mp all
      rw [prod_eq_zero (mem_univ j) (by simp [F,mark,hj,zero_rpow wp.ne'])]
      simp [mark,all]
  have localhit (j : J) : avg p q univ (F j)=1-q^m := by simpa [F,size] using hit norm (univ : Finset X) (B j)
  have bn : 0≤1-q^m := sub_nonneg.mpr (pow_le_one₀ qp.le (by linarith only [norm,pp]))
  calc
    _ = avg p q univ (fun A => ∏ j, (F j A)^w) := congrArg (avg p q univ) (funext point)
    _ ≤ ∏ j, (avg p q univ (F j))^w := product_bound D pp qp norm wp regular univ F (fun j A => nonneg_mark _) reads
    _ = ((1-q^m)^w)^(Fintype.card J) := by simp only [localhit,prod_const,card_univ]
    _ = _ := by rw [←rpow_natCast,←rpow_mul bn];congr 1;dsimp [w];ring

#print axioms hitting

end Green39NewmanHittingBound
