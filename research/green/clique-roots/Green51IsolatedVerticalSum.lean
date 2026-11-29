import Green51VerticalCoverCosts

/-! # The cost of covering an isolated sum -/

namespace Green51FibreDefect
open Finset
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G] [Fintype G]

theorem isolated_pair {R B:Finset G} {v:G} (good:Good R B) (hit:v∈B+B) (ne:v≠0)
    (isolated:∀ z∈R,z+v∈R → z=0 ∨ z=v) : B={0,v} := by
  have sub:B⊆R := by
    intro z hz
    exact good.2 (by simpa using add_mem_add hz good.1)
  obtain ⟨x,hx,y,hy,eq⟩ := mem_add.mp hit
  have xy : x+v=y := by rw [← eq,← add_assoc,ZModModule.add_self,zero_add]
  have member : v∈B := by
    rcases isolated _ (sub hx) (xy ▸ sub hy) with e|e
    · have ev : v=y := by simpa [e] using xy
      exact ev.symm ▸ hy
    · exact e ▸ hx
  apply Subset.antisymm
  · intro z hz
    simpa only [mem_insert,mem_singleton] using isolated _ (sub hz) (good.2 (add_mem_add hz member))
  · intro z hz
    rcases mem_insert.mp hz with rfl|e
    · exact good.1
    · exact (mem_singleton.mp e).symm ▸ member

theorem spike_cost {R L:Finset G} {v:G} (regular:Good R L) (many:2≤L.card) (ne:v≠0)
    (allowed:v∈R) (all:∀ x∈R,x∈L+L ∨ x=v)
    (isolated:∀ z∈R,z+v∈R → z=0 ∨ z=v) (absent:v∉L) :
    let C:Finset (Finset G):={L,{0,v}}
    Cover R C ∧ cost L.card C=L.card-2 ∧
      ∀ B,Cover R B → L.card-2≤cost L.card B := by
  classical
  let P:Finset G:={0,v}
  have zero:0∈R := regular.2 (by simpa using add_mem_add regular.1 regular.1)
  have vp:v∈P := by simp [P]
  have diff:L≠P := fun eq => absent (eq ▸ vp)
  have size:P.card=2 := by simp [P,ne.symm]
  have pg:Good R P := pair_good zero allowed
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro S h
    rcases mem_insert.mp h with rfl|h
    · exact regular
    · exact (mem_singleton.mp h).symm ▸ pg
  · intro x hx
    rcases all x hx with h|rfl
    · exact ⟨L,by simp,h⟩
    · exact ⟨P,by simp [P],by simpa using add_mem_add pg.1 vp⟩
  · change cost L.card {L,P}=_
    simp [cost,diff,size]
  · intro B cover
    obtain ⟨S,mem,hit⟩ := cover.2 v allowed
    have eq:S=P := isolated_pair (cover.1 S mem) hit ne isolated
    have m:P∈B := eq ▸ mem
    have le := single_le_sum (s:=B) (f:=fun A:Finset G => L.card-A.card) (fun i _ => Nat.zero_le _) m
    simpa [size,cost] using le
end Green51FibreDefect

#print axioms Green51FibreDefect.isolated_pair
#print axioms Green51FibreDefect.spike_cost
