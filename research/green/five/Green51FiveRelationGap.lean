import Green51FourRelationSumsets
import Green51FiveObstructionElimination

/-! # The Fano criterion and the density gap at nullity five -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51Nullity Green51CriticalColours
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem five_iff (D:Finset G) (zero:0∉D) (bound:D.card≤rank D+5) :
    Colourable D ↔ ¬HasFano D := by
  refine ⟨fun h f => fano_not_colourable f h,?_⟩
  intro nf
  by_contra bad
  obtain ⟨E,ed,ce⟩ := critical_subset bad
  have ez : 0∉E := fun e => zero (ed e)
  have nb := restrict ed
  by_cases lower:E.card≤rank E+4
  · obtain ⟨U,dim,all⟩ := fano_of_bad ez lower ce.1
    exact nf ⟨U,dim,fun x hx h => ed (all x hx h)⟩
  · have d := Green51Nullity.dimension E
    exact no_five ez ce (by omega)

theorem small_budget (R:Finset G) (nz:0∉R) (small:R.card≤6) : R.card≤rank R+3 := by
  let U := Submodule.span F (R:Set G)
  letI : Fintype U := Fintype.ofFinite _
  let e:R ↪ U := ⟨fun r => ⟨r,Submodule.subset_span r.property⟩,fun _ _ h => Subtype.ext (congrArg (fun x:U => (x:G)) h)⟩
  have sub : univ.map e ⊆ univ.erase (0:U) := by
    rintro x hx
    obtain ⟨r,_,rfl⟩ := mem_map.mp hx
    exact mem_erase.mpr ⟨fun eq => nz ((show (r:G)=0 from congrArg Subtype.val eq) ▸ r.property),mem_univ _⟩
  have le := card_le_card sub
  rw [card_map,card_univ,Fintype.card_coe] at le
  have card := card_erase_add_one (s:=(univ:Finset U)) (mem_univ (0:U))
  rw [card_univ,Module.card_eq_pow_finrank (K:=F),ZMod.card] at card
  change (univ.erase (0:U)).card+1=2^rank R at card
  by_contra! large
  have lo : rank R≤2 := by omega
  interval_cases h:rank R <;> simp_all <;> omega

theorem three_coordinates_six (D:Finset G) (zero:0∉D) (bound:D.card≤rank D+6) :
    ∃ f:G →ₗ[F] F×Pair,∀ d∈D,f d≠0 := by
  classical
  obtain ⟨B,bd,card,_,ind⟩ := Submodule.exists_finset_span_eq_linearIndepOn F (D:Set G)
  obtain ⟨l,ones⟩ := Module.exists_dual_forall_apply_eq_one ind
  change ∀ x∈B,l x=1 at ones
  let R := D\B
  have nz : 0∉R := fun e => zero (mem_sdiff.mp e).1
  have few : R.card≤6 := by
    rw [show R=D\B from rfl,card_sdiff_of_subset (show B⊆D from bd),card]
    change D.card-rank D≤6
    omega
  obtain ⟨g,hit⟩ := Green51DirectionRetraction.two_coordinates R nz (small_budget R nz few)
  refine ⟨l.prod g,fun d hd e => ?_⟩
  by_cases hb:d∈B
  · exact one_ne_zero ((ones d hb).symm.trans (congrArg Prod.fst e))
  · exact hit _ (mem_sdiff.mpr ⟨hd,hb⟩) (congrArg Prod.snd e)

theorem dichotomy (D:Finset G) (zero:0∉D) (bound:D.card≤rank D+5) :
    (Colourable D ∧ ∃ A:Finset G,(∀ d∈D,d∉A+A) ∧ Fintype.card G≤4*A.card) ∨
    (HasFano D ∧ ∃ A:Finset G,(∀ d∈D,d∉A+A) ∧ 8*A.card=Fintype.card G ∧
      ∀ B:Finset G,(∀ d∈D,d∉B+B) → B.card≤A.card) := by
  by_cases good:Colourable D
  · left
    obtain ⟨l,hit⟩ := good
    obtain ⟨A,avoid,lo⟩ := kernel_density D l hit
    exact ⟨⟨l,hit⟩,A,avoid,by simpa only [show Fintype.card Pair=4 by decide] using lo⟩
  · right
    have fano : HasFano D := by by_contra no;exact good ((five_iff D zero bound).mpr no)
    obtain ⟨l,hit⟩ := three_coordinates_six D zero (by omega)
    obtain ⟨A,avoid,lo⟩ := kernel_density D l hit
    rw [show Fintype.card (F×Pair)=8 by decide] at lo
    have eq := le_antisymm (fano_density fano avoid) lo
    exact ⟨fano,A,avoid,eq,fun B hB => by have := fano_density fano hB;omega⟩
end Green51FiveColumns

#print axioms Green51FiveColumns.five_iff
#print axioms Green51FiveColumns.small_budget
#print axioms Green51FiveColumns.three_coordinates_six
#print axioms Green51FiveColumns.dichotomy
