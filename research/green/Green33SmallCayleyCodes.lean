import Mathlib

/-! Finite tests for a symmetric connection set and a bijection of Cayley
graphs. A vertex bijection can identify graphs on different abelian groups. -/
namespace Green33SmallCayley
open Finset
open scoped Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

def Valid [Fintype G] (S : Finset G) (d : ℕ) : Prop :=
  S.card=d ∧ 0∉S ∧ (∀ s∈S,-s∈S) ∧ insert 0 S + insert 0 S=univ

def Code (f : G → H) (S : Finset G) (T : Finset H) : Prop :=
  (∀ x y, f x=f y → x=y) ∧ ∀ x y,y-x∈S ↔ f y-f x∈T

def fourSet : Finset (ZMod 4) := {1,3}
def fiveSet : Finset (ZMod 5) := {1,4}
def twelveSet : Finset (ZMod 12) := {2,3,9,10}
def thirteenSet : Finset (ZMod 13) := {1,5,8,12}

theorem valid_map [Fintype G] [Fintype H] (e : G ≃+ H) (S : Finset G)
    (d : ℕ) (h : Valid S d) : Valid (S.map e.toEquiv.toEmbedding) d := by
  classical
  let T := S.map e.toEquiv.toEmbedding
  have belongs (x : G) : e x∈T ↔ x∈S := by
    change e.toEquiv x∈S.map e.toEquiv.toEmbedding ↔ x∈S
    rw [mem_map_equiv,e.toEquiv.symm_apply_apply]
  obtain ⟨size,zero,neg,full⟩ := h
  refine ⟨(card_map ..).trans size,fun h0 => zero ((belongs 0).mp ((map_zero e).symm ▸ h0)),?_,?_⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← map_neg]
    exact (belongs _).mpr (neg _ ((belongs _).mp hy))
  apply eq_univ_of_forall
  intro v
  obtain ⟨u,rfl⟩ := e.surjective v
  obtain ⟨a,ha,b,hb,ab⟩ := mem_add.mp (show u∈insert 0 S + insert 0 S from full ▸ mem_univ _)
  have incl (x:G) (hx:x∈insert 0 S) : e x∈insert 0 T := by
    rcases mem_insert.mp hx with rfl|mem
    · rw [map_zero];exact mem_insert_self ..
    exact mem_insert_of_mem ((belongs _).mpr mem)
  exact mem_add.mpr ⟨_,incl a ha,_,incl b hb,(map_add e a b).symm.trans (congrArg e ab)⟩

theorem code_transport (e : G ≃+ H) (S : Finset G) {K : Type*} [AddCommGroup K] [DecidableEq K]
    (T : Finset K) {f : H→K} (code : Code f (S.map e.toEquiv.toEmbedding) T) :
    Code (f ∘ e) S T := by
  refine ⟨fun _ _ h => e.injective (code.1 _ _ h),fun x y=>?_⟩
  have mem : e.toEquiv (y-x) ∈ S.map e.toEquiv.toEmbedding ↔ y-x∈S := by
    rw [mem_map_equiv,e.toEquiv.symm_apply_apply]
  have rel := code.2 (e x) (e y)
  rw [← map_sub] at rel
  exact mem.symm.trans rel

#print axioms valid_map
#print axioms code_transport
end Green33SmallCayley
