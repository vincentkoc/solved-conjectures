import Green33CoreDefect

/-! A single unmatched label supplies only boundedly many defects when the
reflected core is at the square-root size bound. -/
namespace Green33CoreDefect
open Finset Green33LongShift Green33AsymmetricGap Green33Multiplicity
open Green33ReflectionRigidity Green33SidonProfile Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The shift singled out by the unpaired label simultaneously bounds core
holes and consumes surplus. -/
theorem one_defect (A : Finset G) (full:A+A=univ) (c:G) (one:unpaired A c=1) :
    let C := reflectedPart A c
    let h := (univ\(C+C)).card
    ∃ t:G,t≠0 ∧ h≤diffReps C t+2 ∧
      2*(2*(Fintype.card G:ℝ)-(C.card:ℝ)^2)+((diffReps C t:ℝ)-3)^2≤21 := by
  let C := reflectedPart A c
  let U := A\C
  let holes := (univ\(C+C)).card
  obtain ⟨b,eq⟩:=card_eq_one.mp (show U.card=1 from one)
  have hb : b∈U := eq ▸ mem_singleton_self b
  have tne : b+b-c≠0 := by
    intro z
    have e:=sub_eq_zero.mp z
    apply (mem_sdiff.mp hb).2
    have ba: b∈A := (mem_sdiff.mp hb).1
    apply mem_filter.mpr
    exact ⟨ba,by rw [←e];simpa using ba⟩
  have stable : reflectedPart C c=C := by
    ext z
    exact mem_filter.trans (and_iff_left_of_imp (reflect_mem_iff A c z).mpr)
  have rep (s:G) : reps U s=if b+b=s then 1 else 0 := by
    rw [eq]
    by_cases p:b+b=s <;> simp [reps,p,filter_singleton]
  have alloc := weighted_holes A full c
  change holes≤2*U.card^2+∑ s,reps U s*reps C s at alloc
  simp_rw [rep,ite_mul,one_mul,zero_mul] at alloc
  rw [sum_ite_eq,if_pos (mem_univ _),show U.card=1 from one] at alloc
  have hits : holes≤diffReps C (b+b-c)+2 := by
    rw [←translated_core A c (b+b)]
    change holes≤reps C (b+b)+2
    omega
  have nr : (holes:ℝ)≤(diffReps C (b+b-c):ℝ)+2 := by exact_mod_cast hits
  have cost:=partial_difference C c (b+b-c) stable tne
  change (diffReps C (b+b-c):ℝ)*((diffReps C (b+b-c):ℝ)-2)≤
    2*((C.card:ℝ)^2-2*Fintype.card G+2*holes+2) at cost
  exact ⟨b+b-c,tne,hits,by nlinarith only [nr,cost]⟩

/-- Every one-unmatched full basis, also at finite orders and in arbitrary
finite abelian groups, satisfies the square bound with constant ten. -/
theorem ten_bound (A : Finset G) (full:A+A=univ) (c:G) (one:unpaired A c=1) :
    2*Fintype.card G≤(A.card-1)^2+10 := by
  let C := reflectedPart A c
  obtain ⟨t,_,_,cost⟩:=one_defect A full c one
  have sz:=card_sdiff_add_card_eq_card (show C⊆A from filter_subset ..)
  change unpaired A c+C.card=A.card at sz
  have sz' : C.card=A.card-1 := by omega
  have finite : 2*(2*Fintype.card G)≤2*C.card^2+21 := by
    have rr : 2*(2*(Fintype.card G:ℝ))≤2*(C.card:ℝ)^2+21 := by
      change 2*(2*(Fintype.card G:ℝ)-(C.card:ℝ)^2)+((diffReps C t:ℝ)-3)^2≤21 at cost
      nlinarith only [cost,sq_nonneg ((diffReps C t:ℝ)-3)]
    exact_mod_cast rr
  rw [←sz'];omega

/-- At or below the square-root size for the core, at most nine group
elements lack a core sum. -/
theorem nine_holes (A : Finset G) (full:A+A=univ) (c:G) (one:unpaired A c=1)
    (small:(reflectedPart A c).card^2≤2*Fintype.card G) :
    let C:=reflectedPart A c
    (univ\(C+C)).card≤9 := by
  let C:=reflectedPart A c
  obtain ⟨t,_,holes,cost⟩:=one_defect A full c one
  have smallR : (C.card:ℝ)^2≤2*Fintype.card G := by exact_mod_cast small
  have d : diffReps C t≤7 := by
    by_contra! h
    have lo : (8:ℝ)≤diffReps C t := by exact_mod_cast h
    have sq:=sq_le_sq' (show -((diffReps C t:ℝ)-3)≤5 by linarith only [lo])
      (show 5≤(diffReps C t:ℝ)-3 by linarith only [lo])
    change 2*(2*(Fintype.card G:ℝ)-(C.card:ℝ)^2)+((diffReps C t:ℝ)-3)^2≤21 at cost
    nlinarith only [sq,smallR,cost]
  change (univ\(C+C)).card≤diffReps C t+2 at holes
  exact holes.trans (by omega)

#print axioms one_defect
#print axioms ten_bound
#print axioms nine_holes
end Green33CoreDefect
