import MinimalPrimeF19LargeFactors

/-! # Disjoint prime certificates on a common arithmetic progression -/

namespace MinimalPrime.F19Blocks

/-- For any finite collection of affine exponent sequences with positive slopes,
one may choose a different large prime for each sequence and a common
arithmetic progression of parameters on which all divisibilities hold. -/
theorem finite_patterns {ι : Type*} (I : Finset ι) (a d : ι → ℕ) (hd : ∀ i, 0<d i) (Y : ℕ) :
    ∃ b h : ℕ, 0<h ∧ ∃ P : ι → ℕ, Set.InjOn P (I:Set ι) ∧
      ∀ i∈I, (P i).Prime ∧ Y<P i ∧ ∀ t : ℕ, P i ∣ term (a i+d i*(b+h*t)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨0,1,by decide,fun _ => 0,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨b,h,hpos,P,inj,old⟩ := ih
    obtain ⟨u,v,q,vpos,hq,large,new⟩ :=
      stable_large_prime (max Y (I.sup P)) (a i+d i*b) (d i*h) (Nat.mul_pos (hd i) hpos)
    have fresh {j : ι} (hj : j∈I) : P j<q :=
      lt_of_le_of_lt ((Finset.le_sup hj).trans (le_max_right _ _)) large
    let P' := fun j => if j=i then q else P j
    refine ⟨b+h*u,h*v,Nat.mul_pos hpos vpos,P',?_,?_⟩
    · intro x hx y hy eq
      have hx' : x=i ∨ x∈I := Finset.mem_insert.mp hx
      have hy' : y=i ∨ y∈I := Finset.mem_insert.mp hy
      by_cases xi : x=i
      · by_cases yi : y=i
        · exact xi.trans yi.symm
        · have : q=P y := by simpa [P',xi,yi] using eq
          exact False.elim ((fresh (hy'.resolve_left yi)).ne this.symm)
      · by_cases yi : y=i
        · have : P x=q := by simpa [P',xi,yi] using eq
          exact False.elim ((fresh (hx'.resolve_left xi)).ne this)
        · exact inj (hx'.resolve_left xi) (hy'.resolve_left yi) (by simpa [P',xi,yi] using eq)
    · intro j hj
      by_cases ji : j=i
      · subst j
        simp only [P',if_pos rfl]
        refine ⟨hq,(le_max_left _ _).trans_lt large,fun t => ?_⟩
        convert new t using 2 <;> ring
      · obtain ⟨jp,jlarge,jdv⟩ := old j ((Finset.mem_insert.mp hj).resolve_left ji)
        simp only [P',if_neg ji]
        refine ⟨jp,jlarge,fun t => ?_⟩
        convert jdv (u+v*t) using 2 <;> ring

end MinimalPrime.F19Blocks

#print axioms MinimalPrime.F19Blocks.finite_patterns
