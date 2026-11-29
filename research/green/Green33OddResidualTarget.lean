import Green33OddResidualMass

/-! A reflection-invariant target built from the largest sum fibers of the core. -/
namespace Green33OddResidual
open Finset Green33LongShift Green33AsymmetricGap Green33Multiplicity Green33TranslateOverlap
open Green33BipartiteEnergy Green33ReflectionRigidity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def target (A : Finset G) (c:G) := (univ.erase c).filter fun s =>
  63*unpaired A c≤64*reps (reflectedPart A c) s

private theorem opposite_diff (B : Finset G) (t:G) : diffReps B (-t)=diffReps B t := by
  unfold diffReps
  refine card_bij' (fun p _ => p.swap) (fun p _=>p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,by change a-b= -t at e;change b-a=t;linear_combination (norm:=abel) -e⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,by change a-b=t at e;change b-a= -t;linear_combination (norm:=abel) -e⟩
  · intro p _;rfl
  · intro p _;rfl

theorem target_stable (A : Finset G) (c s:G) (hs:s∈target A c) : c+c-s∈target A c := by
  obtain ⟨m,h⟩ := mem_filter.mp hs
  have ns := (mem_erase.mp m).1
  apply mem_filter.mpr
  refine ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
  · intro eq
    apply ns
    linear_combination (norm:=abel) -eq
  · rw [translated_core,show c+c-s-c= -(s-c) by abel,opposite_diff,←translated_core]
    exact h

/-- Paying for every representation inside the symmetric target bounds its size
after subtracting the ordered residual pairs that land there. -/
theorem target_cost (A : Finset G) (full : A+A=univ) (c:G) :
    let C := reflectedPart A c
    let U := A\C
    let Y := target A c
    ((63:ℝ)/64*U.card-2)*Y.card + (U.card:ℝ)^2-(∑ b∈U,(misses U Y b:ℝ)) ≤ gap A+U.card+2 := by
  let C := reflectedPart A c
  let U := A\C
  let Y := target A c
  have cs : C⊆A := filter_subset ..
  have point (s:G) (hs:s∈Y) : ((63:ℝ)/64*U.card-2)+(reps U s:ℝ)≤waste A s := by
    have ht : 63*U.card≤64*reps C s := (mem_filter.mp hs).2
    have d := disjoint_reps A C cs s
    have w := twice_unordered A s
    have z : 63*U.card+64*reps U s≤64*(waste A s+2) := by
      dsimp only [waste];change reps C s+reps U s≤_ at d;omega
    have zr : 63*(U.card:ℝ)+64*reps U s≤64*((waste A s:ℝ)+2) := by exact_mod_cast z
    linarith
  have a := (sum_le_sum point).trans (sum_le_sum_of_subset_of_nonneg
    (show Y⊆univ.erase c from filter_subset ..) (fun s _ _ => Nat.cast_nonneg (α:=ℝ) (waste A s)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at a
  have m : (∑ s∈Y,(reps U s:ℝ))+(∑ b∈U,(misses U Y b:ℝ))=(U.card:ℝ)^2 := by
    exact_mod_cast count_split U Y
  have b := a.trans (off_waste A full c)
  change _≤gap A+(U.card:ℝ)+2 at b
  change ((63:ℝ)/64*U.card-2)*Y.card+(U.card:ℝ)^2-(∑ b∈U,(misses U Y b:ℝ))≤gap A+U.card+2
  nlinarith only [b,m]

theorem core_unpaired (A : Finset G) (c:G) {x:G} (hx:x∈A\reflectedPart A c) :
    c-x∉A\reflectedPart A c := by
  intro hy
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)

#print axioms target_stable
#print axioms target_cost
#print axioms core_unpaired
end Green33OddResidual
