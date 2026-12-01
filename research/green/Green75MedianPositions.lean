import Green75LocalRayImbalance

/-! Central pivots on a real line, ordered by the separating coordinate. -/
noncomputable section
namespace Green75MedianPositions
open Finset Green75AffineSlopeCoordinates Green75LocalRayImbalance

def scalarBias (S : Finset ℝ) (u : ℝ) : ℤ := ∑ y ∈ S, sgn (y-u)

theorem bias_at_index (S : Finset ℝ) (i : Fin S.card) :
    scalarBias S (S.orderEmbOfFin rfl i) = (S.card : ℤ)-1-2*i.val := by
  classical
  let e := S.orderEmbOfFin rfl
  have reindex : scalarBias S (e i) = ∑ j : Fin S.card, sgn (e j-e i) := by
    unfold scalarBias
    have h := sum_image (s := (univ : Finset (Fin S.card))) (f := fun y => sgn (y-e i))
      (g := e) e.injective.injOn
    simpa [e] using h
  have score (j : Fin S.card) : sgn (e j-e i) =
      (if i < j then (1:ℤ) else 0)-(if j < i then 1 else 0) := by
    rw [sgn_difference]
    simp only [OrderEmbedding.lt_iff_lt]
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.not_gt]
    · simp
    · simp [h,h.not_gt]
  rw [reindex]
  simp_rw [score,sum_sub_distrib]
  have high : (univ.filter fun j : Fin S.card => i < j) = Ioi i := by ext;simp
  have low : (univ.filter fun j : Fin S.card => j < i) = Iio i := by ext;simp
  simp [high,low]
  omega

theorem central_count (S : Finset ℝ) {D : ℕ} (hd : D ≤ S.card) :
    D ≤ (S.filter fun u => |scalarBias S u| ≤ D).card := by
  classical
  let idx (i : Fin D) : Fin S.card := ⟨(S.card-D)/2+i.val,by have hi:=i.isLt;omega⟩
  let embed (i : Fin D) := S.orderEmbOfFin rfl (idx i)
  have inj : Function.Injective embed := by
    intro i j eqn
    have h := (S.orderEmbOfFin rfl).injective eqn
    have := congrArg Fin.val h
    dsimp [idx] at this
    exact Fin.ext (by omega)
  have subset : (univ.image embed) ⊆ (S.filter fun u => |scalarBias S u| ≤ D) := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    refine mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _,?_⟩
    rw [show embed i=S.orderEmbOfFin rfl (idx i) from rfl,bias_at_index,abs_le]
    have hi:=i.isLt
    dsimp [idx]
    omega
  simpa [card_image_of_injective _ inj] using card_le_card subset

theorem ray_eq (X : Finset Point) (a : ℝ) (inj : Set.InjOn (abscissa a) (X : Set Point))
    (L p : Point) : rayBias X a L p =
      scalarBias ((linePoints X a L).image (abscissa a)) (abscissa a p) := by
  classical
  symm
  apply sum_image
  exact inj.mono (fun _ hx => (mem_filter.mp hx).1)

theorem central_pivots (X : Finset Point) (a : ℝ) (inj : Set.InjOn (abscissa a) (X : Set Point))
    (L : Point) {D : ℕ} (hd : D ≤ (linePoints X a L).card) :
    D ≤ ((linePoints X a L).filter fun p => |rayBias X a L p| ≤ D).card := by
  classical
  let P := linePoints X a L
  let S := P.image (abscissa a)
  have hcard : S.card=P.card := card_image_of_injOn (inj.mono (fun _ hx => (mem_filter.mp hx).1))
  have cnt := central_count S (hcard.symm ▸ hd)
  let good := P.filter fun p => |rayBias X a L p| ≤ D
  have cover : (S.filter fun u => |scalarBias S u| ≤ D) ⊆ good.image (abscissa a) := by
    intro u hu
    obtain ⟨hs,hb⟩ := mem_filter.mp hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by rwa [ray_eq X a inj]⟩,rfl⟩
  exact le_trans cnt ((card_le_card cover).trans card_image_le)

theorem ray_bound (X : Finset Point) (a : ℝ) (L p : Point) (hp : p ∈ linePoints X a L) :
    |rayBias X a L p| ≤ ((linePoints X a L).card : ℤ)-1 := by
  classical
  let P := linePoints X a L
  have bound : ∀ r : ℝ, |sgn r| ≤ 1 := by
    intro r
    by_cases h : r=0
    · simp [h,sgn]
    · exact (abs_sgn h).le
  unfold rayBias
  rw [← sum_erase_add _ _ hp]
  simp only [sub_self,sgn,lt_self_iff_false,if_false,add_zero]
  change |∑ x ∈ P.erase p, sgn (abscissa a x-abscissa a p)| ≤ _
  calc
    _ ≤ ∑ x ∈ P.erase p, |sgn (abscissa a x-abscissa a p)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ P.erase p, (1:ℤ) := sum_le_sum fun x _ => bound _
    _ = _ := by
      change (∑ _x ∈ P.erase p, (1:ℤ)) = (P.card : ℤ)-1
      have hmem : p ∈ P := hp
      simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hmem]
      have pos := card_pos.mpr ⟨p,hmem⟩
      omega

#print axioms Green75MedianPositions.scalarBias
#print axioms Green75MedianPositions.bias_at_index
#print axioms Green75MedianPositions.central_count
#print axioms Green75MedianPositions.ray_eq
#print axioms Green75MedianPositions.central_pivots
#print axioms Green75MedianPositions.ray_bound
end Green75MedianPositions
