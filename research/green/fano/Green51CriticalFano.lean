import Green51CriticalColumnCount

/-! # Recognition of the Fano obstruction -/

namespace Green51CriticalColours
open Finset Green53ParityThreshold Green51Nullity
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G] [Module.Finite F G] [Fintype G]
def HasFano (D : Finset G) : Prop :=
  ∃ U : Submodule F G, Module.finrank F U=3 ∧ ∀ x ∈ U, x ≠ 0 → x ∈ D

theorem fano_of_bad {D : Finset G} (zero : 0 ∉ D) (size : D.card ≤ rank D+4)
    (bad : ¬Colourable D) : HasFano D := by
  classical
  obtain ⟨E,sub,crit⟩ := critical_subset bad
  have nozero : 0 ∉ E := fun e => zero (sub e)
  have big : rank E + 3 < E.card := by
    by_contra! small
    exact crit.1 (Green51DirectionRetraction.two_coordinates E nozero small)
  have md := restrict sub
  have excess : E.card - rank E = 4 := by omega
  have bound := critical_size crit
  rw [excess] at bound
  have not_eight : E.card ≠ 8 := fun eq => full_columns_colourable crit (by rw [eq];decide) (by rw [excess,eq];decide)
  have small : E.card ≤ 7 := by
    have e : 2*E.card ≤ 16 := bound
    by_contra! anti
    exact not_eight (by omega)
  let U := Submodule.span F (E:Set G)
  let : Fintype U := Fintype.ofFinite _
  let i : E ↪ U := ⟨fun x => ⟨x,Submodule.subset_span x.property⟩, fun x y h => Subtype.ext (congrArg (fun u : U => (u:G)) h)⟩
  let B : Finset U := univ.map i
  have cb : B.card=E.card := by simp [B]
  have omit0 : B ⊆ univ.erase (0:U) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro h
    have hj : (j:G)=0 := congrArg (fun u:U => (u:G)) h
    exact nozero (hj ▸ j.property)
  have rest : (univ.erase (0:U)).card+1=2^rank E := by
    rw [card_erase_add_one (mem_univ _),card_univ,Module.card_eq_pow_finrank (K:=F),ZMod.card]
  have le := card_le_card omit0
  have dim3 : rank E=3 := by
    rw [cb] at le
    have up : rank E ≤ 3 := by omega
    interval_cases h : rank E <;> simp_all [rank] <;> omega
  have seven : E.card=7 := by omega
  have isfull : univ.erase (0:U)=B := by
    apply (eq_of_subset_of_card_le omit0 _).symm
    rw [cb,seven]
    rw [dim3] at rest
    omega
  refine ⟨U,dim3,?_⟩
  intro x hx nz
  have hxU : (⟨x,hx⟩:U) ∈ B := isfull ▸ mem_erase.mpr ⟨fun h => nz (congrArg Subtype.val h),mem_univ _⟩
  obtain ⟨j,_,heq⟩ := mem_map.mp hxU
  have hj : (j:G)=x := congrArg (fun u:U => (u:G)) heq
  exact sub (hj ▸ j.property)
end Green51CriticalColours

#print axioms Green51CriticalColours.HasFano
#print axioms Green51CriticalColours.fano_of_bad
