import Green51FourParityTests

/-! # A word-level coverage test for the singleton constraints -/

open scoped Pointwise

namespace Green51MatchingParityExtremum

theorem full_union (a b c d : Mask) (ad : admissible a b c d=true) :
    (a ||| b ||| c ||| d)=BitVec.allOnes 15 := by
  let K (i : ℕ) := keep1 (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) (d.getLsbD i)=true
  have take {i j k : ℕ} (h : frame a b c d i j k=true) : K i ∧ K j ∧ K k := by
    simp only [frame,Bool.and_eq_true,and_assoc] at h
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  simp only [admissible,Bool.and_eq_true,and_assoc] at ad
  obtain ⟨h0,_,_,_,_,_,_,h7,_,_,_,h11,_,h13,h14⟩ := ad
  obtain ⟨z0,z1,z2⟩ := take h0
  obtain ⟨z3,z4,z5⟩ := take h7
  obtain ⟨z6,z7,z8⟩ := take h11
  obtain ⟨z9,z10,z11⟩ := take h13
  obtain ⟨z12,z13,z14⟩ := take h14
  have all (i : Fin 15) : K i.val := by
    fin_cases i <;> assumption
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simpa only [K,keep1,BitVec.getLsbD_or,BitVec.getLsbD_allOnes,decide_eq_true hi] using all ⟨i,hi⟩

def screened (a b c d : Mask) : Bool :=
  ((a ||| b ||| c ||| d)==BitVec.allOnes 15) && admissible a b c d

theorem screened_false {a b c d : Mask} (h : screened a b c d=false) : admissible a b c d=false := by
  cases eq : admissible a b c d with
  | false => rfl
  | true => simp [screened,full_union _ _ _ _ eq,eq] at h

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.full_union
#print axioms Green51MatchingParityExtremum.screened_false
