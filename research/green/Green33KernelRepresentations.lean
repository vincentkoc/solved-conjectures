import Green33KernelHitPolynomial
import Green33SidonProfile
import Green33KernelCoverageError
open Finset Green33LayerSlides Green33SlideFloor Green33SidonProfile
open scoped Pointwise BigOperators
namespace Green33KernelLaw
variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

/-- Each distinct hit cell supplies a different ordinary unordered
representation of the shifted target, including in the presence of larger layers. -/
theorem hits_le_unordered (π : H →+ ZMod m) (T B : Finset H) (sub : B ⊆ T) (y : H) (h : ZMod m → π.ker) :
    cellHits π B y h ≤ unorderedReps (displaced π T h) y := by
  classical
  let I := (lowerLabels (π y)).filter fun i => 0-(h i+h (π y-i)) ∈ block π B y i
  let A := displaced π T h
  have keep (a : H) : π (a+(h (π a) : H)) = π a :=
    (π.map_add ..).trans (by rw [AddMonoidHom.mem_ker.mp (h _).property,add_zero])
  have w (i : ZMod m) (hi : i ∈ I) :
      ∃ a ∈ A, ∃ b ∈ A, π a = i ∧ (π a).val < (π b).val ∧ a+b=y := by
    obtain ⟨lo,hit⟩ := mem_filter.mp hi
    rw [block,if_pos lo] at hit
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp (mem_filter.mp hit).2
    obtain ⟨hu,ui⟩ := mem_filter.mp hu
    obtain ⟨hv,vi⟩ := mem_filter.mp hv
    refine ⟨_,mem_image_of_mem _ (sub hu),_,mem_image_of_mem _ (sub hv),?_,?_,?_⟩
    · exact (keep u).trans ui
    · rw [keep,keep,ui,vi]
      exact (mem_filter.mp lo).2
    · change (u+(h (π u) : H))+(v+(h (π v) : H))=y
      rw [ui,vi]
      rw [zero_sub,AddSubgroup.coe_neg,AddSubgroup.coe_add] at eq
      linear_combination (norm := abel) eq
  choose a ha b hb lab order hit using w
  change I.card ≤ (A.sym2.filter (fun v => Sym2.lift ⟨(·+·),add_comm⟩ v=y)).card
  apply card_le_card_of_injOn (fun i => if hi : i ∈ I then Sym2.mk (a i hi) (b i hi) else Sym2.mk 0 0)
  · intro i hi
    change i ∈ I at hi
    simp only [dif_pos hi]
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha i hi,hb i hi⟩,hit i hi⟩
  · intro i hi j hj eq
    change i ∈ I at hi
    change j ∈ I at hj
    simp only [dif_pos hi,dif_pos hj] at eq
    rcases Sym2.eq_iff.mp eq with ⟨aa,_⟩|⟨ab,ba⟩
    · exact (lab i hi).symm.trans ((congrArg π aa).trans (lab j hj))
    · have t := order i hi
      rw [ab,ba] at t
      exact (lt_asymm (order j hj) t).elim
#print axioms hits_le_unordered

theorem total_unordered (T : Finset H) : ∑ y : H, unorderedReps T y = (T.card+1).choose 2 := by
  simpa [unorderedReps,card_sym2] using
    sum_card_fiberwise_eq_card_filter T.sym2 (univ : Finset H) (Sym2.lift ⟨(·+·), add_comm⟩)

theorem mean_unordered (π : H →+ ZMod m) (T : Finset H) :
    (𝔼 y : H, 𝔼 h, (unorderedReps (displaced π T h) y : ℝ)) =
      (((T.card+1).choose 2 : ℕ) : ℝ)/Fintype.card H := by
  rw [expect_comm]
  have eq (h : ZMod m → π.ker) : (𝔼 y : H, (unorderedReps (displaced π T h) y : ℝ)) =
      (((T.card+1).choose 2 : ℕ) : ℝ)/Fintype.card H := by
    rw [expect_eq_sum_div_card,card_univ,← Nat.cast_sum,total_unordered,displaced_card]
  simp_rw [eq]
  exact Fintype.expect_const _
#print axioms mean_unordered

theorem mean_cell_hits (π : H →+ ZMod m) (onto : Function.Surjective π)
    (B : Finset H) (one : Set.InjOn π B) :
    (𝔼 y : H, 𝔼 h, (cellHits π B y h : ℝ)) = (B.card.choose 2 : ℝ)/Fintype.card H := by
  simp_rw [single_hits_mean π B one]
  have row := expect_projection π onto (fun c => ((singlesRow π B c).card : ℝ)/Fintype.card π.ker)
  rw [row,expect_eq_sum_div_card,← sum_div,card_univ,ZMod.card,div_div,mul_comm]
  have mass : (m.val : ℝ) * Fintype.card π.ker = Fintype.card H := by exact_mod_cast (order_product π onto).symm
  rw [mass]
  congr 1
  have budget := singles_slot_total π B one
  rw [Nat.cast_choose_two]
  linarith
#print axioms mean_cell_hits

noncomputable def repPGF (π : H →+ ZMod m) (T : Finset H) (z : ℝ) : ℝ :=
  𝔼 y : H, 𝔼 h, z^(unorderedReps (displaced π T h) y)

noncomputable def cellPGF (π : H →+ ZMod m) (T : Finset H) (z : ℝ) : ℝ :=
  𝔼 y : H, 𝔼 h, z^(cellHits π T y h)

theorem generating_difference (π : H →+ ZMod m) (onto : Function.Surjective π)
    (T B : Finset H) (sub : B ⊆ T) (one : Set.InjOn π B) (z : ℝ) (zp : 0 ≤ z) (zc : z ≤ 1) :
    |repPGF π T z - cellPGF π B z| ≤ omittedPairs T B/Fintype.card H := by
  let R (y : H) (h : ZMod m → π.ker) := unorderedReps (displaced π T h) y
  let U (y : H) (h : ZMod m → π.ker) := cellHits π B y h
  have diff (y : H) (h : ZMod m → π.ker) : |z^(R y h)-z^(U y h)| ≤ (R y h : ℝ)-U y h := by
    have pos : (U y h : ℝ) ≤ R y h := by exact_mod_cast hits_le_unordered π T B sub y h
    have b := trial_error z zp zc (R y h) (U y h)
    rw [abs_of_nonneg (sub_nonneg.mpr pos)] at b
    exact b.trans (mul_le_of_le_one_right (sub_nonneg.mpr pos) (by linarith))
  have eq : repPGF π T z-cellPGF π B z = 𝔼 y, 𝔼 h, (z^(R y h)-z^(U y h)) := by
    simp only [repPGF,cellPGF,R,U,expect_sub_distrib]
  rw [eq]
  calc
    _ ≤ 𝔼 y, |𝔼 h, (z^(R y h)-z^(U y h))| := abs_expect_le _ _
    _ ≤ 𝔼 y, 𝔼 h, ((R y h : ℝ)-U y h) := by
      apply expect_le_expect
      intro y _
      exact (abs_expect_le _ _).trans (expect_le_expect fun h _ => diff y h)
    _ = _ := by
      simp_rw [expect_sub_distrib]
      dsimp only [R,U]
      rw [mean_unordered,mean_cell_hits π onto B one,← sub_div]
      rfl
#print axioms generating_difference

end Green33KernelLaw
