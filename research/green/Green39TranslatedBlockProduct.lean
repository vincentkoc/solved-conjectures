import Green39NewmanHittingBound

/-! # Covering a finite group by covering every translated test block -/

open Finset Real Green39IndependentHitting Green39RegularReadFamilies Green39WeightedSubsetAverage
open scoped Classical Pointwise

namespace Green39TranslatedBlockProduct

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

/-- A translated test block reads a translate of the same finite coordinate set. -/
theorem product (W : Finset G) (nonempty : W.Nonempty) (P : G → Finset G → Prop)
    (reads : ∀ x j : G, j-x∉W → ∀ A, P j (insert x A) ↔ P j A)
    {s q u : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) (up : 0≤u)
    (localBound : ∀ j, avg s q univ (fun A => mark (P j A))≤u) :
    avg s q univ (fun A => mark (∀ j, P j A))≤u^((Fintype.card G:ℝ)/W.card) := by
  let w := (W.card:ℝ)⁻¹
  have dim : (0:ℝ)<W.card := by exact_mod_cast card_pos.mpr nonempty
  have wp : 0<w := inv_pos.mpr dim
  let D := fun x : G => W.image (fun z => x+z)
  have regular (x : G) : ((D x).card:ℝ)*w=1 := by
    change ((W.image (fun z => x+z)).card:ℝ)*(W.card:ℝ)⁻¹=1
    rw [card_image_of_injective _ (add_right_injective _),mul_inv_cancel₀ dim.ne']
  let F := fun j (A : Finset G) => mark (P j A)
  have localRead (x j : G) (out : j∉D x) (A : Finset G) : F j (insert x A)=F j A := by
    apply congrArg mark
    apply propext
    apply reads
    exact fun h => out (mem_image.mpr ⟨j-x,h,by abel⟩)
  have point (A : Finset G) : mark (∀ j, P j A)=∏ j, (F j A)^w := by
    by_cases all : ∀ j, P j A
    · simp [F,mark,all]
    · obtain ⟨j,hj⟩ := not_forall.mp all
      rw [prod_eq_zero (mem_univ j) (by simp [F,mark,hj,zero_rpow wp.ne'])]
      simp [mark,all]
  calc
    _ = avg s q univ (fun A => ∏ j,(F j A)^w) := congrArg (avg s q univ) (funext point)
    _ ≤ ∏ j, (avg s q univ (F j))^w := product_bound D sp qp sq wp regular univ F (fun j A => nonneg_mark _) localRead
    _ ≤ ∏ _j : G, u^w := by
      apply prod_le_prod
      · intro j _
        apply rpow_nonneg
        unfold avg
        exact sum_nonneg fun A _ => mul_nonneg (mul_nonneg (pow_nonneg sp.le _) (pow_nonneg qp.le _)) (nonneg_mark _)
      · intro j _
        apply rpow_le_rpow _ (localBound j) wp.le
        unfold avg
        exact sum_nonneg fun A _ => mul_nonneg (mul_nonneg (pow_nonneg sp.le _) (pow_nonneg qp.le _)) (nonneg_mark _)
    _ = _ := by
      rw [prod_const,card_univ,←rpow_natCast,←rpow_mul up]
      congr 1
      dsimp [w]
      ring

/-- The block may be any nonempty shape; translations are tested simultaneously. -/
theorem covering (B E : Finset G) (bn : B.Nonempty) (en : E.Nonempty)
    {s q u : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) (up : 0≤u)
    (bound : ∀ j : G, avg s q univ (fun A : Finset G => mark (∀ b∈B,j+b∈A+E))≤u) :
    avg s q univ (fun A : Finset G => mark (A+E=univ))≤u^((Fintype.card G:ℝ)/(E-B).card) := by
  let P := fun (j : G) (A : Finset G) => ∀ b∈B,j+b∈A+E
  have reads (x j : G) (out : j-x∉E-B) (A : Finset G) : P j (insert x A) ↔ P j A := by
    constructor
    · intro win b hb
      obtain ⟨a,ha,e,he,eq⟩ := mem_add.mp (win b hb)
      rcases mem_insert.mp ha with hx|ha
      · subst a
        exact False.elim (out (mem_sub.mpr ⟨e,he,b,hb,by calc e-b = (x+e)-(x+b) := by abel
                                                         _ = (j+b)-(x+b) := by rw [eq]
                                                         _ = j-x := by abel⟩))
      · exact mem_add.mpr ⟨a,ha,e,he,eq⟩
    · intro win b hb
      obtain ⟨a,ha,e,he,eq⟩ := mem_add.mp (win b hb)
      exact mem_add.mpr ⟨a,mem_insert_of_mem ha,e,he,eq⟩
  have iffAll (A : Finset G) : A+E=univ ↔ ∀ j,P j A := by
    constructor
    · intro win j b hb;rw [win];exact mem_univ _
    · intro all
      obtain ⟨b,hb⟩ := bn
      apply eq_univ_of_forall
      intro x
      simpa using all (x-b) b hb
  rw [show (fun A : Finset G => mark (A+E=univ))=(fun A => mark (∀ j,P j A)) from funext fun A => congrArg mark (propext (iffAll A))]
  exact product (E-B) (en.sub bn) P reads sp qp sq up bound

#print axioms product
#print axioms covering

end Green39TranslatedBlockProduct
