import Green51NestedDeletionSlices
import Green51HereditaryRemovalWindow

/-! # Testing the derivative against nested samples of fixed sizes -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem nested_witness {n s t H : ℕ} {lam mu ε : ℝ} (ts : t≤ s) (room : s≤2^n)
    (budget : s-t≤H)
    (small : ((deletion_failures n s H lam ε).card:ℝ)/((2^n).choose s:ℝ)+
      (sumset_failures n s lam ε).card/((2^n).choose s:ℝ)+(sumset_failures n t mu ε).card/((2^n).choose t:ℝ)<1) :
    ∃ A B : Finset (Cube n), A.card=s ∧ B.card=t ∧ B⊆A ∧
      |((A+A).card:ℝ)/(2:ℝ)^n-(1-exp (-lam))|<ε ∧
      |((B+B).card:ℝ)/(2:ℝ)^n-(1-exp (-mu))|<ε ∧
      deletion_deviation A B (exp (-lam))≤ε*(s-t:ℕ)*s := by
  classical
  let D := sumset_failures n t mu ε
  let E := deletion_failures n s H lam ε
  let F := sumset_failures n s lam ε
  let J := forced_slices n s t D
  have inc : D⊆slice n t := filter_subset ..
  have nest := nested_fraction n s t ts room D inc
  let M : ℝ := (2^n).choose s
  have mp : 0<M := by dsimp [M];exact_mod_cast Nat.choose_pos room
  change (J.card:ℝ)/M≤D.card/((2^n).choose t:ℝ) at nest
  change (E.card:ℝ)/M+F.card/M+D.card/((2^n).choose t:ℝ)<1 at small
  have sz : (E.card:ℝ)+F.card+J.card<M := by
    apply lt_of_lt_of_eq ((div_lt_iff₀ mp).mp ?_) (one_mul _)
    rw [add_div,add_div]
    linarith
  have full : (slice n s).card=(2^n).choose s := by simp [Green51UniformSliceSpectrum.slice,Cube,Fintype.card_pi]
  have notall : ¬slice n s ⊆ (E∪F)∪J := by
    intro h
    have b := (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le E F) _))
    rw [full] at b
    exact (not_le_of_gt sz) (by dsimp [M];exact_mod_cast b)
  obtain ⟨A,am,no⟩ := Finset.not_subset.mp notall
  have aj : A∉J := fun h => no (mem_union_right _ h)
  have bmissing : ¬ A.powersetCard t ⊆ D := fun h => aj (mem_filter.mpr ⟨am,h⟩)
  obtain ⟨B,bm,bgood⟩ := Finset.not_subset.mp bmissing
  obtain ⟨sub,bs⟩ := mem_powersetCard.mp bm
  have az := (mem_powersetCard.mp am).2
  have del : (A\B).card=s-t := by rw [card_sdiff_of_subset sub,az,bs]
  refine ⟨A,B,az,bs,sub,?_,?_,?_⟩
  · by_contra! h
    exact no (mem_union_left _ (mem_union_right _ (show A∈F from mem_filter.mpr ⟨am,h⟩)))
  · by_contra! h
    exact bgood (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,bs⟩,h⟩)
  · by_contra! h
    exact no (mem_union_left _ (mem_union_left _ (show A∈E from mem_filter.mpr ⟨am,B,sub,del ▸ budget,del ▸ h⟩)))

theorem normalized_test {n s t H : ℕ} {lam mu ε : ℝ} (ts : t≤ s) (room : s≤2^n)
    (budget : s-t≤H)
    (small : ((deletion_failures n s H lam ε).card:ℝ)/((2^n).choose s:ℝ)+
      (sumset_failures n s lam ε).card/((2^n).choose s:ℝ)+(sumset_failures n t mu ε).card/((2^n).choose t:ℝ)<1) :
    let q := ((s-t:ℕ):ℝ)*s/(2:ℝ)^n
    |exp (-mu)-exp (-lam)-q*exp (-lam)| ≤ ε+ε+ε*q := by
  obtain ⟨A,B,az,bz,sub,a,b,err⟩ := nested_witness ts room budget small
  let N := (2:ℝ)^n
  have np : 0<N := by dsimp [N];positivity
  let h : ℝ := (s-t:ℕ)
  have del : (A\B).card=s-t := by rw [card_sdiff_of_subset sub,az,bz]
  unfold deletion_deviation at err
  rw [az,del] at err
  have dr := div_le_div_of_nonneg_right err np.le
  conv_lhs at dr => rw [←abs_of_nonneg np.le]
  rw [←abs_div,sub_div,sub_div] at dr
  have prod : h*s*exp (-lam)/N=(h*s/N)*exp (-lam) := by ring
  have ep : ε*h*s/N=ε*(h*s/N) := by ring
  change |((A+A).card:ℝ)/N-(B+B).card/N-h*s*exp (-lam)/N|≤ε*h*s/N at dr
  rw [prod,ep] at dr
  change |((A+A).card:ℝ)/N-(1-exp (-lam))|<ε at a
  change |((B+B).card:ℝ)/N-(1-exp (-mu))|<ε at b
  change |exp (-mu)-exp (-lam)-(h*s/N)*exp (-lam)| ≤ ε+ε+ε*(h*s/N)
  rw [abs_le] at dr ⊢
  rw [abs_lt] at a b
  constructor <;> linarith only [a.1,a.2,b.1,b.2,dr.1,dr.2]

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.nested_witness
#print axioms Green51HereditaryEditRadius.normalized_test
