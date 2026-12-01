import Green75LocalRayImbalance

/-! Restricting a plane polynomial to affine lines in a fixed sheared coordinate system. -/
noncomputable section
namespace Green75AlgebraicLineCarriers
open MvPolynomial Finset Green75AffineSlopeCoordinates Green75LocalRayImbalance

abbrev Plane := MvPolynomial (Fin 2) ℝ
def graph (L : Point) : Polynomial ℝ := Polynomial.C L.1 * Polynomial.X + Polynomial.C L.2
def coord (a : ℝ) : Plane := X 0+C a*X 1
def equation (a : ℝ) (L : Point) : Plane := X 1-(C L.1*coord a+C L.2)
def restrictTo (a : ℝ) (L : Point) : Plane →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C ![Polynomial.X - Polynomial.C a*graph L, graph L]
def embedAxis (a : ℝ) : Polynomial ℝ →+* Plane := Polynomial.eval₂RingHom C (coord a)

theorem restriction_remainder (a : ℝ) (L : Point) (F : Plane) :
    equation a L ∣ F-embedAxis a (restrictTo a L F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [restrictTo,embedAxis]
  | add P Q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P i hp =>
    have hx : equation a L ∣ X i-embedAxis a (restrictTo a L (X i)) := by
      fin_cases i
      · refine ⟨-C a,?_⟩
        simp [restrictTo,embedAxis,graph,coord,equation]
        ring
      · refine ⟨1,?_⟩
        simp [restrictTo,embedAxis,graph,equation]
    rw [map_mul,map_mul]
    have h := dvd_add (dvd_mul_of_dvd_left hp (X i))
      (dvd_mul_of_dvd_right hx (embedAxis a (restrictTo a L P)))
    convert h using 1
    ring

theorem eval_equation (a : ℝ) (L : Point) (t : ℝ) :
    eval ![-a*t,t] (equation a L) = t-L.2 := by
  simp [equation,coord]

theorem equation_positive (a : ℝ) (L : Point) : 0 < (equation a L).totalDegree := by
  by_contra! zero
  have eqn := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero zero)
  have h := eval_equation a L 0
  have g := eval_equation a L 1
  rw [eqn] at h g
  simp only [eval_C] at h g
  linarith

theorem other_factor {a : ℝ} {L M : Point} (ne : L≠M) : restrictTo a M (equation a L) ≠ 0 := by
  intro eqn
  have form : restrictTo a M (equation a L) =
      (Polynomial.C M.1*Polynomial.X+Polynomial.C M.2)-
      (Polynomial.C L.1*Polynomial.X+Polynomial.C L.2) := by
    simp [equation,coord,restrictTo,graph]
  rw [form] at eqn
  have h := congrArg (Polynomial.eval (0:ℝ)) eqn
  have g := congrArg (Polynomial.eval (1:ℝ)) eqn
  simp at h g
  exact ne (Prod.ext (by linarith) (by linarith))

theorem degree_cost (a : ℝ) (S : Finset Point) (F : Plane) (nz : F≠0)
    (zero : ∀ L∈S, restrictTo a L F=0) : S.card ≤ F.totalDegree := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert L S hL ih =>
    have divi := restriction_remainder a L F
    rw [zero L (mem_insert_self L S),map_zero,sub_zero] at divi
    obtain ⟨G,eqn⟩ := divi
    have gn : G≠0 := by intro h;apply nz;simp [eqn,h]
    have pos := equation_positive a L
    have en : equation a L≠0 := by intro h;simp [h] at pos
    have van (M : Point) (hM : M∈S) : restrictTo a M G=0 := by
      have h := zero M (mem_insert_of_mem hM)
      rw [eqn,map_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (other_factor (fun he => hL (he ▸ hM)))
    rw [card_insert_of_notMem hL,eqn,totalDegree_mul_of_isDomain en gn]
    have := ih G gn van
    omega

theorem restricted_degree (a : ℝ) (L : Point) (F : Plane) : (restrictTo a L F).natDegree ≤ F.totalDegree := by
  classical
  let g : Fin 2 → Polynomial ℝ := ![Polynomial.X-Polynomial.C a*graph L,graph L]
  have line : (graph L).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_mul_le.trans
      simp
    · simp
  have gd (i : Fin 2) : (g i).natDegree ≤ 1 := by
    fin_cases i
    · change (Polynomial.X-Polynomial.C a*graph L).natDegree ≤ 1
      apply le_trans (Polynomial.natDegree_sub_le_of_le (m := 1) (n := 1) ?_ ?_) (by decide)
      · simp
      · apply Polynomial.natDegree_mul_le.trans
        simpa using line
    · exact line
  conv_lhs => rw [F.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  change (eval₂ Polynomial.C g (monomial m (coeff m F))).natDegree ≤ _
  rw [eval₂_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C,zero_add]
  change (∏ i ∈ m.support, g i ^ m i).natDegree ≤ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (m i) (gd i))

theorem eval_restrict (a : ℝ) {L p : Point} (hp : lies a L p) (F : Plane) :
    (restrictTo a L F).eval (abscissa a p) = eval ![p.1,p.2] F := by
  unfold lies at hp
  induction F using MvPolynomial.induction_on with
  | C c => simp [restrictTo]
  | add P Q h g => simp [h,g]
  | mul_X P i h =>
    rw [map_mul,Polynomial.eval_mul,h,map_mul]
    congr 1
    fin_cases i <;> simp [restrictTo,graph]
    · rw [← hp]
      simp [abscissa]
    · exact hp.symm

theorem rich_vanishing (a : ℝ) (X : Finset Point) (inj : Set.InjOn (abscissa a) (X : Set Point))
    {F : Plane} (van : ∀ p∈X, eval ![p.1,p.2] F=0) (L : Point)
    (many : F.totalDegree < (linePoints X a L).card) : restrictTo a L F=0 := by
  classical
  let P := linePoints X a L
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (restrictTo a L F)
    (f := fun p : P => abscissa a p.val)
  · intro p q h
    exact Subtype.ext (inj (mem_filter.mp p.property).1 (mem_filter.mp q.property).1 h)
  · intro p
    rw [eval_restrict a (mem_filter.mp p.property).2]
    exact van _ (mem_filter.mp p.property).1
  · simpa [P] using (restricted_degree a L F).trans_lt many

#print axioms Green75AlgebraicLineCarriers.Plane
#print axioms Green75AlgebraicLineCarriers.graph
#print axioms Green75AlgebraicLineCarriers.coord
#print axioms Green75AlgebraicLineCarriers.equation
#print axioms Green75AlgebraicLineCarriers.restrictTo
#print axioms Green75AlgebraicLineCarriers.embedAxis
#print axioms Green75AlgebraicLineCarriers.restriction_remainder
#print axioms Green75AlgebraicLineCarriers.eval_equation
#print axioms Green75AlgebraicLineCarriers.equation_positive
#print axioms Green75AlgebraicLineCarriers.other_factor
#print axioms Green75AlgebraicLineCarriers.degree_cost
#print axioms Green75AlgebraicLineCarriers.restricted_degree
#print axioms Green75AlgebraicLineCarriers.eval_restrict
#print axioms Green75AlgebraicLineCarriers.rich_vanishing
end Green75AlgebraicLineCarriers
