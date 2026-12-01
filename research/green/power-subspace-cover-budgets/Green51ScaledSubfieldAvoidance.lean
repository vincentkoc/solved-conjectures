import Green51PowerOrbitCoverRealization

/-! # scaling a subfield to avoid every nonzero power in a prescribed subgroup -/

open scoped Pointwise

open Green51FibreBalance

namespace Green51PowerSubspaceCovers

theorem proper_character {K : Type*} [Field K] [Fintype K] {a : ℕ} (pos : 0 < a)
    (small : a < Fintype.card K-1) : ∃ g : K,g≠0 ∧ g^a≠1 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  refine ⟨(g:K),g.ne_zero,fun eq => ?_⟩
  have unit_eq : g^a=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using eq)
  have dvd := orderOf_dvd_of_pow_eq_one unit_eq
  rw [hg,Nat.card_eq_fintype_card,Fintype.card_units] at dvd
  exact (Nat.not_le_of_lt small) (Nat.le_of_dvd pos dvd)

theorem scaled_subfield {k K : Type*} [Field k] [Field K] [Algebra F k] [Algebra F K]
    [Fintype k] [Fintype K] (ι : k →ₐ[F] K) {a j : ℕ} (pos : 0 < a) (small : a < Fintype.card K-1)
    (inner : Fintype.card k-1 ∣ a) (outer : Fintype.card K-1 ∣ j*a) :
    ∃ U : Submodule F K,Module.finrank F U=Module.finrank F k ∧ ∀ h : K,h≠0 → h^j∉U := by
  obtain ⟨g,ng,shift⟩ := proper_character (K := K) pos small
  let M := (LinearMap.mulLeft F g).comp ι.toLinearMap
  have inj : Function.Injective M := fun x y eq => ι.injective (mul_left_cancel₀ ng eq)
  refine ⟨M.range,LinearMap.finrank_range_of_inj inj,?_⟩
  intro h nh ins
  obtain ⟨x,hx⟩ := ins
  change g*ι x=h^j at hx
  have nx : x≠0 := by
    intro z
    rw [z,map_zero,mul_zero] at hx
    exact pow_ne_zero _ nh hx.symm
  have xi : (ι x)^a=1 := by
    obtain ⟨n,rfl⟩ := inner
    rw [←map_pow,pow_mul,FiniteField.pow_card_sub_one_eq_one x nx,one_pow,map_one]
  have hi : (h^j)^a=1 := by
    obtain ⟨n,eq⟩ := outer
    rw [←pow_mul,eq,pow_mul,FiniteField.pow_card_sub_one_eq_one h nh,one_pow]
  rw [←hx,mul_pow,xi,mul_one] at hi
  exact shift hi

end Green51PowerSubspaceCovers

#print axioms Green51PowerSubspaceCovers.proper_character
#print axioms Green51PowerSubspaceCovers.scaled_subfield
