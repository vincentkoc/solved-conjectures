import Green51CubicPowerSubgroupBias

/-! # the gcd multiplicity of every nonzero power value -/

open scoped Pointwise

open Finset Green51FibreBalance Green51FrobeniusCubicOrbit
open scoped Classical

namespace Green51PowerOrbitOptima

variable (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def orbit (j : ℕ) : Finset K := (univ : Finset Kˣ).image (fun h : Kˣ => h.val^j)

theorem kernel_size {j : ℕ} (pj : 0 < j) :
    (univ.filter (fun h : Kˣ => (h:K)^j=1)).card=j.gcd (Fintype.card K-1) := by
  classical
  let d := j.gcd (Fintype.card K-1)
  have upper := unit_fibres (K := K) pj (1:K) one_ne_zero 1
  refine le_antisymm (by simpa only [one_mul] using upper) ?_
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units] at hg
  have non : orderOf g≠0 := by rw [hg];have := Fintype.one_lt_card (α := K);omega
  have divisor : d ∣ orderOf g := by rw [hg];exact Nat.gcd_dvd_right _ _
  let b := g^(orderOf g/d)
  have ob : orderOf b=d := orderOf_pow_orderOf_div non divisor
  have bj : b^j=1 := orderOf_dvd_iff_pow_eq_one.mp (ob ▸ Nat.gcd_dvd_left _ _)
  have mono : Function.Injective (fun i : Fin d => b^i.val) := by
    intro x y eq
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (by change x.val<orderOf b;rw [ob];exact x.isLt) (by change y.val<orderOf b;rw [ob];exact y.isLt) eq
  have bound := Fintype.card_le_of_injective
    (fun i : Fin d => (⟨b^i.val,Finset.mem_filter.mpr ⟨mem_univ _,by
      have eq : (b^i.val)^j=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,bj,one_pow]
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val eq⟩⟩ :
      {h : Kˣ // h∈(univ.filter (fun h : Kˣ => (h:K)^j=1))}))
    (fun i h eq => mono (congrArg Subtype.val eq))
  rw [Fintype.card_fin,Fintype.card_coe] at bound
  exact bound

theorem orbit_fibres {j : ℕ} (pj : 0 < j) {y : K} (hy : y∈orbit K j) :
    (univ.filter (fun h : Kˣ => (h:K)^j=y)).card=j.gcd (Fintype.card K-1) := by
  classical
  let f : Kˣ →* K := (Units.coeHom K).comp (powMonoidHom j)
  have eq (h : Kˣ) : f h=(h:K)^j := by simp [f]
  change y∈(univ : Finset Kˣ).image (fun h : Kˣ => h.val^j) at hy
  have witness : ∃ h : Kˣ,h∈(univ : Finset Kˣ) ∧ h.val^j=y := Finset.mem_image.mp hy
  obtain ⟨h,_,hh⟩ := witness
  have here : y∈Set.range f := ⟨h,(eq h).trans hh⟩
  have one : (1:K)∈Set.range f := ⟨1,f.map_one⟩
  have same := MonoidHom.card_fiber_eq_of_mem_range f here one
  simp_rw [eq] at same
  exact same.trans (kernel_size K pj)

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.kernel_size
#print axioms Green51PowerOrbitOptima.orbit_fibres
