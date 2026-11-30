import Green12RootedStarEmbedding

/-! # Fibres outside the all-star condition with four equal column labels -/

namespace Green12PuncturedStarFibres

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def common (d : G) : Finset G := A.filter fun v => v+d ∈ A

def incident (i : Fin 5) : Prop := 0 ∈ ({i,i+1,i+2} : Finset (Fin 5))

instance incidentDecidable (i : Fin 5) : Decidable (incident i) := inferInstanceAs (Decidable (0 ∈ (_ : Finset (Fin 5))))

def candidate (d : G) : Finset (Fin 5 → G) :=
  Fintype.piFinset fun i => if incident i then common A d else A

def full (d : G) : Finset (Fin 5 → G) := Fintype.piFinset fun _ => common A d

def outside (d : G) := candidate A d \ full A d

omit [Fintype G] in
theorem full_subset (d : G) : full A d ⊆ candidate A d := by
  intro v hv
  have h := Fintype.mem_piFinset.mp hv
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : incident i
  · simpa [hi] using h i
  · simpa [hi] using (mem_filter.mp (h i)).1

omit [Fintype G] in
theorem outside_card (d : G) : (outside A d).card =
    (common A d).card^3*A.card^2-(common A d).card^5 := by
  rw [outside,card_sdiff_of_subset (full_subset A d)]
  simp only [candidate,full,Fintype.card_piFinset]
  have pos : incident 0 ∧ incident 3 ∧ incident 4 := by decide
  have neg : ¬incident 1 ∧ ¬incident 2 := by decide
  simp [Fin.prod_univ_succ,pos.1,pos.2.1,pos.2.2,neg.1,neg.2]
  ring_nf

omit [Fintype G] in
theorem mem_candidate {v : Fin 5 → G} {d : G} (hv : v ∈ candidate A d) (i : Fin 5) :
    v i ∈ A ∧ (incident i → v i+d ∈ A) := by
  have h := Fintype.mem_piFinset.mp hv i
  by_cases hi : incident i
  · have c : v i ∈ common A d := by simpa [hi] using h
    exact ⟨(mem_filter.mp c).1,fun _ => (mem_filter.mp c).2⟩
  · exact ⟨by simpa [hi] using h,fun h' => (hi h').elim⟩

end Green12PuncturedStarFibres

#print axioms Green12PuncturedStarFibres.common
#print axioms Green12PuncturedStarFibres.incident
#print axioms Green12PuncturedStarFibres.incidentDecidable
#print axioms Green12PuncturedStarFibres.candidate
#print axioms Green12PuncturedStarFibres.full
#print axioms Green12PuncturedStarFibres.outside
#print axioms Green12PuncturedStarFibres.full_subset
#print axioms Green12PuncturedStarFibres.outside_card
#print axioms Green12PuncturedStarFibres.mem_candidate
