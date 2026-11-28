import Green33KernelSingletons
open Finset Green33SlideFloor Green33SlideProfile Green33LayerSlides
open scoped Pointwise BigOperators
namespace Green33KernelLaw

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

/-- Number of distinct-label cells that supply the translated target y. -/
def cellHits (π : H →+ ZMod m) (T : Finset H) (y : H) (h : ZMod m → π.ker) : ℕ :=
  ((lowerLabels (π y)).filter fun i => 0-(h i+h (π y-i)) ∈ block π T y i).card

theorem cell_hits_pgf (π : H →+ ZMod m) (T : Finset H) (y : H) (z : ℝ) :
    (𝔼 h, z^(cellHits π T y h)) = ∏ i, (1+cellDensity π T (π y) i*(z-1)) := by
  let L := lowerLabels (π y)
  have sep (i : ZMod m) (hi : i ∈ L) : π y-i ∉ L := by
    intro hi'; have rev := (mem_filter.mp hi').2
    rw [sub_sub_cancel] at rev
    exact lt_asymm (mem_filter.mp hi).2 rev
  have count (i : ZMod m) : ((block π T y i).card : ℝ) / Fintype.card π.ker = cellDensity π T (π y) i := by
    by_cases hi : i ∈ L
    · rw [block,if_pos hi,cellDensity,if_pos hi,rowSupport_card _ _ _ _ _ (by abel)]
    · simp [block,cellDensity,show i ∉ lowerLabels (π y) from hi]
  have eq := matching_pgf L (fun i => π y-i) sep (0 : π.ker) (block π T y) (fun i hi => by rw [block,if_neg hi]) z
  simpa only [count,cellHits,L] using eq

/-- For singleton layers the row count has the exact binomial generating
polynomial for the actual number of occupied label pairs. -/
theorem singles_pgf (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) (y : H) (z : ℝ) :
    (𝔼 h, z^(cellHits π B y h)) =
      (1+(z-1)/Fintype.card π.ker)^(singlesRow π B (π y)).card := by
  rw [cell_hits_pgf]
  have term (i : ZMod m) : 1 + cellDensity π B (π y) i*(z-1) = if i ∈ singlesRow π B (π y) then 1+(z-1)/Fintype.card π.ker else 1 := by
    rw [cell_single π B one]
    split <;> ring
  simp_rw [term]
  simp only [prod_ite_mem,univ_inter,prod_const]
#print axioms cell_hits_pgf
#print axioms singles_pgf

private theorem pgf_derivative {α : Type*} [Fintype α] (R : α → ℕ) :
    HasDerivAt (fun z : ℝ => 𝔼 a, z^(R a)) (𝔼 a, (R a : ℝ)) 1 := by
  simp_rw [expect_eq_sum_div_card]
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro a _
  simpa using hasDerivAt_pow (R a) (1 : ℝ)

/-- The expected number of hit cells is the slot count divided by the
kernel size. This also follows by differentiating the exact polynomial. -/
theorem single_hits_mean (π : H →+ ZMod m) (B : Finset H) (one : Set.InjOn π B) (y : H) :
    (𝔼 h, (cellHits π B y h : ℝ)) = (singlesRow π B (π y)).card / (Fintype.card π.ker : ℝ) := by
  let K : ℝ := Fintype.card π.ker
  let r := (singlesRow π B (π y)).card
  have der := pgf_derivative (cellHits π B y)
  have eq := funext (singles_pgf π B one y)
  rw [eq] at der
  have linear := (((hasDerivAt_id (1 : ℝ)).sub_const 1).div_const K).const_add 1
  have h := linear.fun_pow r
  have exactDer : HasDerivAt (fun z : ℝ => (1+(z-1)/K)^r) ((r : ℝ)/K) 1 := by
    simpa [div_eq_mul_inv] using! h
  exact der.unique exactDer
#print axioms single_hits_mean

end Green33KernelLaw
