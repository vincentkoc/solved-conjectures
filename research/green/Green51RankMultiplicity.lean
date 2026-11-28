import Green51AffineRankTest
import Green51WitnessIncidence
import Green51PairSupport

/-! # Counting affine three-spaces from the affine ranks of sixteen-label relations -/

open Finset Green51TenDimensions Green51PairedTypes Green51WitnessIncidence Green51AffineRankTest
open scoped Classical Pointwise
namespace Green51RankMultiplicity
local notation "F" => ZMod 2
variable {G:Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
private theorem below {A B:Finset G} (s:B⊆A) (free:¬FlatAt A 0) : ¬FlatAt B 0 :=
  fun ⟨W,d,sub⟩=>free ⟨W,d,fun _ h=>add_subset_add s s (sub h)⟩

private theorem common_flat {A B C:Finset G} (free:¬FlatAt A 0)
    (ab:B⊆A) (ac:C⊆A) (bc:B.card=16) (cc:C.card=16)
    {D:Set G} (db:D∈family B) (dc:D∈family C) : B=C := by
  obtain ⟨p,W,dim,rfl,inside⟩ := db
  obtain ⟨_,_,_,_,other⟩ := dc
  have nozero {x:G} (hx:x∈p +ᵥ (W:Set G)) : x≠0 := by
    intro e
    obtain ⟨w,hw,eq⟩ := hx
    have pw:p=w := add_right_cancel ((eq.trans e).trans (ZModModule.add_self w).symm)
    apply free
    refine (flat_zero A).mpr ⟨W,dim,fun v hv=>?_⟩
    apply add_subset_add ab ab
    apply inside
    exact ⟨p+v,W.add_mem (pw ▸ hw) hv,by change p+(p+v)=v;rw [←add_assoc,ZModModule.add_self,zero_add]⟩
  have keep : p +ᵥ (W:Set G)⊆↑((B∩C)+(B∩C)) := by
    intro x hx
    obtain ⟨b,hb,c,hc,sum⟩ := mem_add.mp (inside hx)
    obtain ⟨u,hu,v,hv,suv⟩ := mem_add.mp (other hx)
    have nz {i j:G} (s:i+j=x) : i≠j := fun h => nozero hx (s.symm.trans (h ▸ ZModModule.add_self j))
    have large : 5 ≤ A.card := by have bound := card_le_card ab; omega
    have pairs := Green51PairSupport.pair_eq large free (ab hb) (ab hc) (ac hu) (ac hv)
      (nz sum) (nz suv) (sum.trans suv.symm)
    have shared : ({b,c}:Finset G)⊆C := pairs ▸ insert_subset hu (singleton_subset_iff.mpr hv)
    exact sum ▸ add_mem_add
      (mem_inter.mpr ⟨hb, shared (mem_insert_self _ _)⟩)
      (mem_inter.mpr ⟨hc, shared (mem_insert_of_mem (mem_singleton_self _))⟩)
  have bad : ¬FlatAt (B∩C) 0 := below (inter_subset_left.trans ab) free
  have cost:=Green51AffineMatchings.affine_flat_cost (B∩C) (fun h=>bad ((flat_zero _).mpr h))
    W p keep dim.ge
  rw [dim] at cost
  exact (eq_of_subset_of_card_le inter_subset_left (by omega) : B∩C=B).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

/-- The sixteen-label zero-sum subconfigurations of a finite set. -/
noncomputable def sixteenRelations (A:Finset G) :=
  (A.powersetCard 16).filter fun T=>(∑x∈T,x)=0

private noncomputable def flats (A:Finset G) : Finset (Set G) := (family A).toFinset

theorem multiplicity (A:Finset G) (free:¬FlatAt A 0) :
    (family A).ncard=∑T∈sixteenRelations A,if Module.finrank F (directions T)=10 then 15
      else if Module.finrank F (directions T)=11 then 1 else 0 := by
  classical
  have union : (sixteenRelations A).biUnion flats=flats A := by
    ext D
    constructor
    · intro h
      obtain ⟨T,ht,hd⟩ := mem_biUnion.mp h
      have sub := (mem_powersetCard.mp (mem_filter.mp ht).1).1
      obtain ⟨p,W,d,eq,inside⟩ := (Set.mem_toFinset.mp hd : D∈family T)
      exact Set.mem_toFinset.mpr ⟨p,W,d,eq,fun x hx=>add_subset_add sub sub (inside hx)⟩
    · intro h
      obtain ⟨p,W,d,rfl,inside⟩ := (Set.mem_toFinset.mp h : D∈family A)
      obtain ⟨T,sub,sz,zero,rep⟩ := sixteen_relation_for free p W d inside
      exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,sz⟩,zero⟩,
        Set.mem_toFinset.mpr ⟨p,W,d,rfl,rep⟩⟩
  have dis:(sixteenRelations A:Set (Finset G)).PairwiseDisjoint flats := by
    intro T ht U hu diff
    have ⟨subT,t⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    have ⟨subU,u⟩ := mem_powersetCard.mp (mem_filter.mp hu).1
    exact disjoint_left.mpr fun _ hT hU=>diff (common_flat free subT subU t u
      (Set.mem_toFinset.mp hT) (Set.mem_toFinset.mp hU))
  rw [Set.ncard_eq_toFinset_card']
  change (flats A).card=_
  rw [←union,card_biUnion dis]
  apply sum_congr rfl
  intro T hT
  have rel := mem_filter.mp hT
  have ⟨sub,sz⟩ := mem_powersetCard.mp rel.1
  have avoid:=below sub free
  have flat_iff : (∃p,FlatAt T p) ↔ Module.finrank F (directions T)≤11 := by
    constructor
    · intro h
      have options := exact_count T ⟨sz,avoid,h⟩
      omega
    · exact of_sixteen T sz rel.2
  by_cases good:∃p,FlatAt T p
  · have options := exact_count T ⟨sz,avoid,good⟩
    change (family T).toFinset.card=_
    rw [←Set.ncard_eq_toFinset_card']
    rcases options with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]
  · have bigger := mt flat_iff.mpr good
    have empty:flats T=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D h
      obtain ⟨p,W,d,rfl,inside⟩ := (Set.mem_toFinset.mp h : D∈family T)
      exact good ⟨p,W,d,inside⟩
    simp [empty,show Module.finrank F (directions T)≠10 by omega,
      show Module.finrank F (directions T)≠11 by omega]

/-- Count the fibers by affine rank. -/
theorem affine_count (A:Finset G) (free:¬FlatAt A 0) :
    (family A).ncard =
      15*((sixteenRelations A).filter (fun T=>Module.finrank F (directions T)=10)).card +
      ((sixteenRelations A).filter (fun T=>Module.finrank F (directions T)=11)).card := by
  classical
  rw [multiplicity A free]
  let rank (T:Finset G) := Module.finrank F (directions T)
  have each (T:Finset G) :
      (if rank T=10 then 15 else if rank T=11 then 1 else 0 : ℕ)=
      (if rank T=10 then 15 else 0)+(if rank T=11 then 1 else 0) := by
    by_cases h:rank T=10
    · simp [h]
    · simp [h]
  change (∑T∈sixteenRelations A,if rank T=10 then 15 else if rank T=11 then 1 else 0)=_
  simp_rw [each]
  rw [sum_add_distrib,←sum_filter,←sum_filter]
  simp [Nat.mul_comm _ 15,rank]

end Green51RankMultiplicity
#print axioms Green51RankMultiplicity.affine_count
#print axioms Green51RankMultiplicity.multiplicity
