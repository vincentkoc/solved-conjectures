import Green53HorizontalPolarDescent

/-! # An affine flat of equal-value differences of codimension at most the squared output dimension -/

open scoped Pointwise

open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
universe u v

theorem horizontal_square (d : ℕ) :
    ∀ {U : Type u} {V : Type v} [AddCommGroup U] [Module F U] [Fintype U]
      [AddCommGroup V] [Module F V] [Fintype V]
      (f : U → V) (B : U →ₗ[F] U →ₗ[F] V), Module.finrank F V = d →
      (∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) → HasHorizontalFlat f (d^2) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U V _ _ _ _ _ _ f B hd quad
    classical
    rcases polar_rank_alternative B with ⟨a,sur⟩ | ⟨l,hl,low⟩
    · simpa only [hd] using horizontal_of_surjective f B quad a sur
    have drop := Module.Dual.finrank_ker_add_one_of_ne_zero hl
    obtain ⟨H,g,C,cost,hg,pres⟩ := reduce_polar_coordinate f B quad l hl
    obtain ⟨a,K,count,good⟩ := ih (Module.finrank F l.ker) (by omega) g C rfl hg
    refine ⟨a.val,K.map H.subtype,?_,?_⟩
    · have dim := Submodule.finrank_map_subtype_eq H K
      have one : Module.finrank F (Green50QuadraticGraphs.component B l).range + 1 ≤ d := by omega
      have eq' : d = Module.finrank F l.ker + 1 := by omega
      nlinarith
    · rintro _ ⟨h,hh,rfl⟩
      obtain ⟨x,hx⟩ := good h hh
      exact ⟨x.val,pres _ _ hx⟩

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.horizontal_square
