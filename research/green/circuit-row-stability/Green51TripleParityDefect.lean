import Green51TripleParityMap
import Green51ColumnIncidenceStability

/-! # Triple checks attain the optimal asymptotic column-defect ratio -/

open scoped Pointwise

open Finset Filter Green51CircuitMatching
open scoped BigOperators Classical Topology symmDiff
namespace Green51RowPacking

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem triple_gain (m : ℕ) (dim : Fintype.card I=4*m) (P : Finset I) :
    12*m^2*P.card≤(bits (fun i : I => tripleCode {i}) P).card := by
  rw [triple_word,triple_size]
  have count := card_sdiff_add_card_eq_card (subset_univ P)
  rw [card_univ,dim] at count
  let b := P.card
  let a := (univ\P).card
  change a+b=4*m at count
  change 12*m^2*b≤b^3+3*b*a^2
  have square_bound : 12*m^2≤b^2+3*a^2 := by
    zify at count ⊢
    nlinarith only [congrArg (·^2) count,sq_nonneg ((b:ℤ)-3*(a:ℤ))]
  nlinarith only [Nat.mul_le_mul_right b square_bound]

theorem nonprivate_count :
    (univ\privateColumns (fun i : I => tripleCode {i}) univ univ).card+
      3*(Fintype.card I)^2≥(Fintype.card I)^3 := by
  classical
  let Z : Finset (I × I × I) := univ
  let U := privateColumns (fun i : I => tripleCode {i}) univ Z
  let B : Finset (I × I) := univ
  let f (a : I × I) : I × I × I := (a.1,a.1,a.2)
  let g (a : I × I) : I × I × I := (a.1,a.2,a.1)
  let h (a : I × I) : I × I × I := (a.1,a.2,a.2)
  have inside : U⊆(B.image f∪B.image g)∪B.image h := by
    rintro ⟨x,y,z⟩ hv
    by_cases xy : x=y
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(x,z),mem_univ _,by simp [f,xy]⟩))
    by_cases xz : x=z
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(x,y),mem_univ _,by simp [g,xz]⟩))
    by_cases yz : y=z
    · exact mem_union_right _ (mem_image.mpr ⟨(x,y),mem_univ _,by simp [h,yz]⟩)
    have single := (mem_filter.mp hv).2
    have support : incident (fun i : I => tripleCode {i}) univ (x,y,z)={x,y,z} := by
      ext i
      by_cases ix : i=x <;> by_cases iy : i=y <;> by_cases iz : i=z <;>
        simp_all [incident,tripleCode,mem_symmDiff]
    rw [support] at single
    simp [xy,xz,yz] at single
  have cap := (card_le_card inside).trans (card_union_le _ _)
  have two := card_union_le (B.image f) (B.image g)
  have fcap : (B.image f).card≤B.card := card_image_le
  have gcap : (B.image g).card≤B.card := card_image_le
  have hcap : (B.image h).card≤B.card := card_image_le
  have total := card_sdiff_add_card_eq_card (show U⊆Z from filter_subset _ _)
  have count : B.card=(Fintype.card I)^2 := by simp [B,pow_two]
  have zcount : Z.card=(Fintype.card I)^3 := by simp [Z,pow_succ,mul_assoc]
  change (Z\U).card+3*(Fintype.card I)^2≥(Fintype.card I)^3
  omega

def nonprivate (m : ℕ) : ℕ :=
  (univ\privateColumns (fun i : Fin (4*m) => tripleCode {i}) univ univ).card

theorem ratio_limit : Tendsto (fun m : ℕ => (nonprivate m:ℝ)/(16*(m:ℝ)^3)) atTop (𝓝 4) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop (3/ε),eventually_ge_atTop (1:ℕ)] with m hm pos
  have upper := card_le_card (sdiff_subset : univ\privateColumns (fun i : Fin (4*m) => tripleCode {i}) univ univ⊆univ)
  have lower := nonprivate_count (I:=Fin (4*m))
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at upper lower
  change nonprivate m≤_ at upper
  change nonprivate m+3*(4*m)^2≥(4*m)^3 at lower
  have a : (nonprivate m:ℝ)≤(4*(m:ℝ))^3 := by exact_mod_cast (by nlinarith only [upper] : nonprivate m≤(4*m)^3)
  have b : (4*(m:ℝ))^3≤(nonprivate m:ℝ)+3*(4*m)^2 := by exact_mod_cast lower
  have mpos : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have scale : 0<(16:ℝ)*(m:ℝ)^3 := by positivity
  have slack := (div_lt_iff₀ hp).mp hm
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ scale]
    nlinarith only [b,mul_lt_mul_of_pos_right slack (show 0<(16:ℝ)*(m:ℝ)^2 by positivity)]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ scale]
    nlinarith only [a,mul_pos hp scale]

end Green51RowPacking

#print axioms Green51RowPacking.triple_gain
#print axioms Green51RowPacking.nonprivate_count
#print axioms Green51RowPacking.ratio_limit
