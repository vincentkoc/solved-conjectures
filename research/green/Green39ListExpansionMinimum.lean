import Green39ManySetCoverCatalogue

/-! # The minimum expansion over covers and all ordered lists of tests -/

open Finset Green39ManySetCoverCatalogue
open scoped Classical Pointwise

namespace Green39ListExpansionMinimum

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def minimum (k h : ℕ) (A : Finset G) : ℕ :=
  if ex : ∃ n,smallMany k h n A then Nat.find ex else Fintype.card G

theorem witness {k h : ℕ} {A : Finset G} (ne : A.Nonempty) (fit : k≤Fintype.card G) :
    smallMany k h (minimum k h A) A := by
  classical
  have ex : ∃ n,smallMany k h n A := by
    refine ⟨Fintype.card G,univ,List.replicate h univ,?_,List.length_replicate,?_,card_le_univ _⟩
    · obtain ⟨a,ha⟩ := ne
      exact eq_univ_of_forall fun x => mem_add.mpr ⟨a,ha,x-a,mem_univ _,by abel⟩
    · intro S hs
      have eq := (List.mem_replicate.mp hs).2
      subst S
      simpa using fit
  simpa only [minimum,dif_pos ex] using Nat.find_spec ex

theorem le_of_feasible {k h n : ℕ} {A : Finset G} (w : smallMany k h n A) :
    minimum k h A ≤ n := by
  classical
  have ex : ∃ m,smallMany k h m A := ⟨n,w⟩
  simpa only [minimum,dif_pos ex] using Nat.find_min' ex w

theorem cap (k h : ℕ) (A : Finset G) : minimum k h A≤Fintype.card G := by
  classical
  by_cases ex : ∃ n,smallMany k h n A
  · obtain ⟨n,T,Ss,full,len,sizes,_⟩ := ex
    exact le_of_feasible ⟨T,Ss,full,len,sizes,card_le_univ _⟩
  · simp [minimum,ex]

theorem monotone_order {k h r : ℕ} {A : Finset G} (kp : 0<k) (fit : k≤Fintype.card G)
    (ne : A.Nonempty) (hr : h≤r) : minimum k h A ≤ minimum k r A := by
  obtain ⟨T,Ss,full,len,sizes,card⟩ := witness (h:=r) ne fit
  let P := Ss.take h
  let Q := Ss.drop h
  have lens : P.length=h := by simp [P,len,hr]
  have tail : ∀ Y∈Q,Y.Nonempty := fun Y hy => card_pos.mp (kp.trans_le (sizes Y (List.mem_of_mem_drop hy)))
  have inc := card_le_card_add_right (s:=T+P.sum) (Green39TestListGrowth.sum_nonempty Q tail)
  have sum : P.sum+Q.sum=Ss.sum := by rw [←List.sum_append,List.take_append_drop]
  refine le_of_feasible ⟨T,P,full,lens,(fun S hs => sizes S (List.mem_of_mem_take hs)),?_⟩
  exact inc.trans (by rwa [add_assoc,sum])

theorem fixed_upper {k r : ℕ} {A T U : Finset G} (cov : A+T=univ) (sz : k≤U.card) :
    minimum k r A ≤ (T+r • U).card := by
  apply le_of_feasible
  refine ⟨T,List.replicate r U,cov,List.length_replicate,?_,?_⟩
  · intro S hs
    simpa only [(List.mem_replicate.mp hs).2] using sz
  · simp

theorem prime_tail {p k h r : ℕ} [NeZero p] (prime : p.Prime) (kp : 0<k) (fit : k≤p)
    {A : Finset (ZMod p)} (ne : A.Nonempty) (hr : h≤r) :
    min p (minimum k h A+(r-h)*(k-1)) ≤ minimum k r A := by
  obtain ⟨T,Ss,full,len,sizes,card⟩ := witness (h:=r) ne (by simpa using fit)
  let P := Ss.take h
  let Q := Ss.drop h
  have ts : T.Nonempty := by
    by_contra! empty
    have contains : (0:ZMod p)∈A+T := full.symm ▸ mem_univ _
    simp [empty] at contains
  have pos : ∀ S∈P,S.Nonempty := fun S hs => card_pos.mp (kp.trans_le (sizes S (List.mem_of_mem_take hs)))
  have init : minimum k h A ≤ (T+P.sum).card :=
    le_of_feasible ⟨T,P,full,by simp [P,len,hr],fun S hs => sizes S (List.mem_of_mem_take hs),le_rfl⟩
  have grow := Green39TestListGrowth.prime_growth prime kp (T+P.sum) (ts.add (Green39TestListGrowth.sum_nonempty P pos)) Q
    (fun S hs => sizes S (List.mem_of_mem_drop hs))
  have sum : P.sum+Q.sum=Ss.sum := by rw [←List.sum_append,List.take_append_drop]
  rw [add_assoc,sum] at grow
  have ln : Q.length=r-h := by simp [Q,len]
  rw [ln] at grow
  exact (min_le_min_left p (Nat.add_le_add_right init _)).trans (grow.trans card)

#print axioms witness
#print axioms le_of_feasible
#print axioms cap
#print axioms monotone_order
#print axioms fixed_upper
#print axioms prime_tail

end Green39ListExpansionMinimum
