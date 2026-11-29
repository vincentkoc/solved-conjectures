import Green51SlopeRepresentationLift

/-! # Exact tail counts in a lift by distinct field slopes -/

open Finset
open scoped Classical
namespace Green51SlopeFibres
local notation "F" => ZMod 2
variable {I G K : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Module F G] [DecidableEq G]
  [Fintype G] [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

/-- Nonzero points on the lines used in the zero base row. -/
def spikes (s : I ↪ K) : Finset (G×K×K) :=
  (univ ×ˢ (univ.erase (0:K))).image (fun p : I×K => (0,p.2,s p.1*p.2))

omit [DecidableEq I] [Module F G] [Fintype G] [CharP K 2] in
theorem spike_mem (s : I ↪ K) (w : G) (u v : K) : (w,u,v) ∈ spikes s ↔
    w=0 ∧ u≠0 ∧ ∃ i, s i*u=v := by
  constructor
  · intro h
    obtain ⟨⟨i,x⟩,hx,eq⟩ := mem_image.mp h
    obtain rfl : (0:G)=w := congrArg Prod.fst eq
    obtain rfl : x=u := congrArg (fun z : G×K×K => z.2.1) eq
    exact ⟨rfl,(mem_erase.mp (mem_product.mp hx).2).1,i,congrArg (fun z : G×K×K => z.2.2) eq⟩
  · rintro ⟨rfl,hu,i,rfl⟩
    exact mem_image.mpr ⟨(i,u),mem_product.mpr ⟨mem_univ _,mem_erase.mpr ⟨hu,mem_univ _⟩⟩,rfl⟩

omit [DecidableEq I] [Module F G] [Fintype G] [CharP K 2] in
theorem spike_count (s : I ↪ K) :
    (spikes (G:=G) s).card=Fintype.card I*(Fintype.card K-1) := by
  unfold spikes
  rw [card_image_iff.mpr ?_,card_product,card_univ,card_erase_of_mem (mem_univ _),card_univ]
  rintro ⟨i,x⟩ hx ⟨j,y⟩ _ eq
  obtain rfl : x=y := congrArg (fun z : G×K×K => z.2.1) eq
  have h0 : x≠0 := (mem_erase.mp (mem_product.mp hx).2).1
  have ei := s.injective (mul_right_cancel₀ h0 (congrArg (fun z : G×K×K => z.2.2) eq))
  exact Prod.ext ei rfl

def tail {A V : Type*} [Fintype A] [DecidableEq A] [Add V] [Fintype V] [DecidableEq V]
    (f : A → V) (h : ℕ) : Finset V := univ.filter (fun w => 2 + h ≤ mass f w)

theorem tail_lift (f : I → G) (s : I ↪ K) (origin : mass f 0=2) (h : ℕ) (pos : 0<h) :
    (tail (lineLabel f s) h).card = (Fintype.card K)^2*(tail f h).card +
      if h≤Fintype.card K then Fintype.card I*(Fintype.card K-1) else 0 := by
  let old := tail f h ×ˢ (univ:Finset (K×K))
  let added := if h≤Fintype.card K then spikes (G:=G) s else ∅
  have exactSet : tail (lineLabel f s) h=old∪added := by
    ext ⟨w,u,v⟩
    simp only [tail,mem_filter,mem_univ,true_and,mass_lift,mem_union,old,mem_product,and_true]
    by_cases active : w=0 ∧ u≠0 ∧ ∃ i,s i*u=v
    · obtain ⟨rfl,hu,hl⟩ := active
      rw [if_pos ⟨rfl,hu,hl⟩,origin]
      by_cases cutoff : h≤Fintype.card K <;> simp [added,cutoff,spike_mem,hu,hl] <;> omega
    · rw [if_neg active]
      by_cases cutoff : h≤Fintype.card K <;> simp [added,cutoff,spike_mem,active]
  have apart : Disjoint old added := by
    apply disjoint_left.mpr
    rintro ⟨w,u,v⟩ ho he
    have hold : w ∈ (univ.filter (fun w => 2 + h ≤ mass f w)) := (mem_product.mp ho).1
    have bound := (mem_filter.mp hold).2
    by_cases cutoff : h≤Fintype.card K
    · have spk : (w,u,v) ∈ spikes s := by simpa [added,cutoff] using he
      rw [(spike_mem s w u v).mp spk |>.1,origin] at bound
      omega
    · simp [added,cutoff] at he
  rw [exactSet,card_union_of_disjoint apart]
  simp only [old,card_product,card_univ,Fintype.card_prod]
  by_cases cutoff : h≤Fintype.card K <;> simp [added,cutoff,spike_count,pow_two,Nat.mul_comm,Nat.mul_left_comm]

end Green51SlopeFibres
#print axioms Green51SlopeFibres.spike_count
#print axioms Green51SlopeFibres.tail_lift
