import Green51LeastAdmissibleDivisor

/-! # Exceptional cardinalities are prime multiples with a bounded comparable-pair remainder -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Green51PossibleRootFibres

theorem large_exception {k : ℕ} (big : cutoff<k) (exc : Exceptional k) :
    (∃ s∈small, ∃ p : ℕ, p.Prime ∧ k=s*p) ∨
    (∃ s∈small, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≤q ∧ q^2≤40*k ∧ k=s*p*q) := by
  have ten : 10≤k := by unfold cutoff at big; omega
  obtain ⟨p,prime,lp,pk,least⟩ := least_prime big exc dvd_rfl (Or.inr (Or.inr ten))
  obtain ⟨n,eq⟩ := pk
  have pos : 0<n := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at eq; omega)
  rcases admissible_or_small pos with an|sm
  · right
    have nk : n∣k := ⟨_,eq.trans (mul_comm ..)⟩
    obtain ⟨q,pq,lq,qn,_⟩ := least_prime big exc nk an
    obtain ⟨s,qs⟩ := qn
    have sp : 0<s := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at qs; omega)
    have qk := dvd_trans (show q∣n from ⟨_,qs⟩) nk
    have order := least q qk (Or.inr (Or.inr (by omega)))
    have bound := obstruct_factor exc (show p∣k from ⟨_,eq⟩) (Or.inr (Or.inr (by omega)))
    have limit : n<40*p := by
      apply Nat.lt_of_mul_lt_mul_left (a:=p)
      nlinarith [eq]
    have qle : q≤n := Nat.le_of_dvd pos ⟨_,qs⟩
    have sb : s∈small := by
      rcases admissible_or_small sp with good|done
      · have sk : s∣k := ⟨p*q,by rw [eq,qs]; ring⟩
        have ps := least s sk good
        have bad := Nat.mul_le_mul order ps
        rw [←qs] at bad
        nlinarith
      · exact done
    have qlim : q^2≤40*k := by
      have comp := Nat.mul_le_mul (show q≤40*p by omega) qle
      rw [eq]; nlinarith
    exact ⟨s,sb,p,q,prime,pq,order,qlim,by rw [eq,qs]; ring⟩
  · exact Or.inl ⟨n,sm,p,prime,eq.trans (mul_comm ..)⟩

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.large_exception
