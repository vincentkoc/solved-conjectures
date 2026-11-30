import Green24EndpointProgressions

/-! # All equality cases of the residue-compatible endpoint bound -/

namespace Green24EndpointEquality

open Finset Green24AffineEndpointCount Green24EndpointProgressions

theorem primitive_saturates {u d : ℤ} {n : ℕ} (unit : d%3 ≠ 0) :
    (copies (progression u d n)).card = (endpoints (progression u d n)).card := by
  apply (saturates_iff _).mpr
  intro x hx z hz congr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  have diff : u+(j:ℤ)*d-(u+(i:ℤ)*d) = ((j:ℤ)-i)*d := by ring
  rw [diff] at congr
  have div := (show Prime (3:ℤ) by norm_num).dvd_mul.mp (Int.dvd_iff_emod_eq_zero.mpr congr)
  obtain ⟨t,ht⟩ := div.resolve_right (fun h => unit (Int.dvd_iff_emod_eq_zero.mp h))
  have eq : ((j:ℤ)-i)*d = 3*(t*d) := by rw [ht]; ring
  have val : third (u+(i:ℤ)*d) (u+(j:ℤ)*d) = u+((i:ℤ)+t)*d := by
    unfold third
    rw [diff,eq,Int.mul_ediv_cancel_left _ (by decide : (3:ℤ) ≠ 0)]
    ring
  have ir := mem_range.mp hi
  have jr := mem_range.mp hj
  have pos : 0 ≤ (i:ℤ)+t := by omega
  have top : ((i:ℤ)+t).toNat < n := by omega
  refine mem_image.mpr ⟨((i:ℤ)+t).toNat,mem_range.mpr top,?_⟩
  simpa only [Int.toNat_of_nonneg pos] using val.symm

/-- For four or more points, the compatible-endpoint bound is attained exactly
by arithmetic progressions whose common difference is a unit modulo three. -/
theorem equality_iff {A : Finset ℤ} (size : 4 ≤ A.card) :
    (copies A).card=(endpoints A).card ↔
    ∃ u d : ℤ, 0 < d ∧ d%3 ≠ 0 ∧ A=progression u d A.card := by
  refine ⟨of_saturation size,?_⟩
  rintro ⟨u,d,_,unit,rep⟩
  simpa only [← rep] using (primitive_saturates (u:=u) (n:=A.card) unit)

end Green24EndpointEquality

#print axioms Green24EndpointEquality.primitive_saturates
#print axioms Green24EndpointEquality.equality_iff
