import Green51OddCubicPhase

/-! # Counting common failures by a binary linear kernel -/

open scoped Pointwise

open Finset Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51CubicOmissions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def phase (u b a : K) : K×K →ₗ[F] F where
  toFun p := Algebra.trace F K ((p.2+b*p.1+a*p.1^2)/u)
  map_add' x y := by
    rw [←map_add];congr 1
    change ((x.2+y.2)+b*(x.1+y.1)+a*(x.1+y.1)^2)/u=_
    rw [←add_div];congr 1;ring_nf;reduce_mod_char!
  map_smul' r x := by
    have either : ∀ z : F,z=0 ∨ z=1 := by decide
    rcases either r with rfl|rfl <;> simp

variable {I : Type*}

noncomputable def missed (f : I → K → K) : Finset (K×K) := by
  classical
  exact univ.filter (fun p => p.1 ≠ 0 ∧ ∀ i,¬∃ x,f i x+f i (x+p.1)=p.2)

theorem mem_missed (f : I → K → K) (h v : K) :
    (h,v) ∈ missed f ↔ h ≠ 0 ∧ ∀ i,¬∃ x,f i x+f i (x+h)=v := by
  classical
  simp only [missed,mem_filter,mem_univ,true_and]

noncomputable def coordinates (p : K×K) : K×K := by
  classical
  exact if p.1=0 then p else (p.1⁻¹,p.2/p.1^3)

theorem involution : Function.Involutive (coordinates (K := K)) := by
  classical
  rintro ⟨h,v⟩
  by_cases hz : h=0
  · simp [coordinates,hz]
  · simp [coordinates,hz,div_div_eq_mul_div]

noncomputable def phases (u b a : I → K) : K×K →ₗ[F] (I → F) := LinearMap.pi (fun i => phase (u i) (b i) (a i))

theorem missed_coordinates (u b a z : I → K) (non : ∀ i,u i≠0)
    (odd : Algebra.trace F K 1=1) :
    (missed (fun i => cubic (u i) (b i) (a i) (z i))).card =
      (univ.filter (fun p : K×K => p.1 ≠ 0 ∧ phases u b a p=0)).card := by
  classical
  have flip (p : K×K) :
      p ∈ missed (fun i => cubic (u i) (b i) (a i) (z i)) ↔
        (coordinates p).1 ≠ 0 ∧ phases u b a (coordinates p)=0 := by
    obtain ⟨h,v⟩ := p
    by_cases zero : h=0
    · simp [missed,coordinates,zero]
    · have co : coordinates (h,v)=(h⁻¹,v/h^3) := by simp [coordinates,zero]
      rw [co]
      have ph (i : I) : (phases u b a (h⁻¹,v/h^3)) i =
          Algebra.trace F K ((v/h^3+b i*h⁻¹+a i*(h⁻¹)^2)/u i) := rfl
      have bit : ∀ w : F,w ≠ 1 ↔ w=0 := by decide
      constructor
      · intro hp
        have avoiding := (mem_filter.mp hp).2.2
        refine ⟨inv_ne_zero zero,funext (fun i => ?_)⟩
        change _ = (0:F)
        rw [ph]
        exact (bit _).mp (fun e => avoiding i ((trace_hit_iff (u i) (b i) (a i) (z i) h v (non i) zero odd).mpr e))
      · rintro ⟨_,all⟩
        refine mem_filter.mpr ⟨mem_univ _,zero,fun i => ?_⟩
        intro rep
        have trace_one := (trace_hit_iff (u i) (b i) (a i) (z i) h v (non i) zero odd).mp rep
        have trace_zero : (phases u b a (h⁻¹,v/h^3)) i=0 := congrFun all i
        exact zero_ne_one (trace_zero.symm.trans ((ph i).trans trace_one))
  apply card_bij' (fun p _ => coordinates p) (fun p _ => coordinates p)
  · intro p _;exact involution p
  · intro p _;exact involution p
  · intro p hp;simpa using (flip p).mp hp
  · intro p hp;apply (flip _).mpr;rw [involution p];simpa using hp

end Green51CubicOmissions

#print axioms Green51CubicOmissions.mem_missed
#print axioms Green51CubicOmissions.involution
#print axioms Green51CubicOmissions.missed_coordinates
