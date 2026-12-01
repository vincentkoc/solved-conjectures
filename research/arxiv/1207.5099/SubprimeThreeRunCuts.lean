import SubprimeTwoRunRotation

/-! Three even entries in an original return cut the cycle into three runs. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

theorem three_places {P : ℕ × ℕ} {L : ℕ} (h : (evenPlaces P L).card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ k < L ∧
      ∀ t < L, Even (term P t) ↔ t = i ∨ t = j ∨ t = k := by
  obtain ⟨x,y,z,hxy,hxz,hyz,e⟩ := Finset.card_eq_three.mp h
  have mem (t : ℕ) : t < L ∧ Even (term P t) ↔ t = x ∨ t = y ∨ t = z := by
    have hh : t ∈ evenPlaces P L ↔ t ∈ ({x,y,z} : Finset ℕ) := e ▸ Iff.rfl
    simpa [evenPlaces] using hh
  have X := ((mem x).mpr (Or.inl rfl)).1
  have Y := ((mem y).mpr (Or.inr (Or.inl rfl))).1
  have Z := ((mem z).mpr (Or.inr (Or.inr rfl))).1
  have order (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < L)
      (eq : ∀ t, (t = x ∨ t = y ∨ t = z) ↔ (t = a ∨ t = b ∨ t = c)) :
      ∃ i j k, i < j ∧ j < k ∧ k < L ∧
        ∀ t < L, Even (term P t) ↔ t = i ∨ t = j ∨ t = k := by
    refine ⟨a,b,c,hab,hbc,hc,?_⟩
    intro t ht
    simpa [ht] using (mem t).trans (eq t)
  rcases lt_or_gt_of_ne hxy with a | a <;> rcases lt_or_gt_of_ne hxz with b | b <;>
    rcases lt_or_gt_of_ne hyz with c | c
  all_goals first
    | omega
    | apply order x y z <;> first | omega | tauto
    | apply order x z y <;> first | omega | tauto
    | apply order y x z <;> first | omega | tauto
    | apply order y z x <;> first | omega | tauto
    | apply order z x y <;> first | omega | tauto
    | apply order z y x <;> omega

def Segment (A B : ℕ × ℕ) (d : ℕ) : Prop :=
  ∃ n p q, d = n+2 ∧ ActualRun A B n p q

theorem three_cuts {P : ℕ × ℕ} {L : ℕ} (hp : PositiveState P) (hne : P.1 ≠ P.2)
    (hL : 0 < L) (hr : Function.IsPeriodicPt step L P) (h : (evenPlaces P L).card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ k < L ∧
      Segment (atState P i) (atState P j) (j-i) ∧
      Segment (atState P j) (atState P k) (k-j) ∧
      Segment (atState P k) (atState P i) (L+i-k) := by
  obtain ⟨i,j,k,hij,hjk,hk,places⟩ := three_places h
  have oddFirst (a : ℕ) (ha : a < L) (ev : Even (term P a)) : Odd (atState P a).1 := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hd : 2 ∣ pairGcd (atState P a) := Nat.dvd_gcd he.two_dvd ev.two_dvd
    rw [gcd_period P hr ha.le, show pairGcd P = 1 from periodic_coprime P hp hne hL hr] at hd
    omega
  have period (a : ℕ) : atState P (L+a) = atState P a := by
    rw [Nat.add_comm,atState,Function.iterate_add_apply,hr.eq]
  have segment (a b : ℕ) (hab : a < b) (ha : a < L)
      (ea : Even (term P a)) (eb : Even (term P b))
      (no : ∀ t, a < t → t < b → ¬ Even (term P t)) :
      Segment (atState P a) (atState P b) (b-a) := by
    have endpoint : atState (atState P a) (b-a) = atState P b := by
      rw [shift_state, show a+(b-a)=b by omega]
    have g := gap_run (P:=atState P a) (d:=b-a) (by omega) (iterate_positive P hp a)
      (fun t => period_two_le _ (iterate_positive _ (iterate_positive P hp a) t) hL
        ((hr.apply_iterate a).apply_iterate t)) (oddFirst a ha ea) ea
      (show Even (atState (atState P a) (b-a)).2 from endpoint.symm ▸ eb)
      (fun t ht ht' => Nat.not_even_iff_odd.mp (by
        change ¬ Even (atState (atState P a) t).2
        rw [shift_state]
        exact no (a+t) (by omega) (by omega)))
    rw [endpoint] at g
    exact ⟨_,_,_,by have := g.length_pos; omega,g⟩
  have ei := (places i (by omega)).mpr (Or.inl rfl)
  have ej := (places j (by omega)).mpr (Or.inr (Or.inl rfl))
  have ek := (places k hk).mpr (Or.inr (Or.inr rfl))
  refine ⟨i,j,k,hij,hjk,hk,segment i j hij (by omega) ei ej ?_,
    segment j k hjk (by omega) ej ek ?_,?_⟩
  · intro t ha hb he
    have := (places t (by omega)).mp he
    omega
  · intro t ha hb he
    have := (places t (by omega)).mp he
    omega
  · have ei' : Even (term P (L+i)) := by change Even (atState P (L+i)).2; rwa [period]
    have g := segment k (L+i) (by omega) hk ek ei' (by
      intro t ha hb he
      by_cases hsmall : t < L
      · have := (places t hsmall).mp he
        omega
      · change Even (atState P t).2 at he
        rw [show t=L+(t-L) by omega,period] at he
        have := (places (t-L) (by omega)).mp he
        omega)
    rwa [period] at g

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.three_places
#print axioms Arxiv.«1207.5099».ThreeRun.three_cuts
