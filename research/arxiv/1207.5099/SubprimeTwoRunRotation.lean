import SubprimeTwoRunParityGap

/-! Cutting a nonconstant original period at its two even entries gives two actual runs. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def evenPlaces (P : ℕ × ℕ) (L : ℕ) : Finset ℕ :=
  (Finset.range L).filter (fun i => Even (term P i))

theorem two_places {P : ℕ × ℕ} {L : ℕ} (hc : (evenPlaces P L).card=2) :
    ∃ i j, i<j ∧ j<L ∧ (∀ k < L, Even (term P k) ↔ k=i ∨ k=j) := by
  obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp hc
  have hm (k : ℕ) : k<L ∧ Even (term P k) ↔ k=x ∨ k=y := by
    have ht : k ∈ evenPlaces P L ↔ k ∈ ({x,y}:Finset ℕ) := by rw [he]
    simpa [evenPlaces] using ht
  have hx := ((hm x).mpr (Or.inl rfl)).1
  have hy := ((hm y).mpr (Or.inr rfl)).1
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x,y,h,hy,fun k hk => by simpa [hk] using hm k⟩
  · exact ⟨y,x,h,hx,fun k hk => by simpa [hk,or_comm] using hm k⟩

theorem shift_state (P : ℕ × ℕ) (i k : ℕ) : atState (atState P i) k = atState P (i+k) := by
  change (step^[k]) ((step^[i]) P) = (step^[i+k]) P
  rw [Nat.add_comm i k,Function.iterate_add_apply]

theorem rotate_even_pair (P : ℕ × ℕ) {L : ℕ} (hL : 0<L) (hr : Function.IsPeriodicPt step L P)
    (hpos : PositiveState P) (hne : P.1 ≠ P.2) (hc : (evenPlaces P L).card=2) :
    ∃ (A B : ℕ × ℕ) (a : Tags), A.1 ≠ A.2 ∧ ActualRun A B a.t a.p a.q ∧ ActualRun B A a.s a.u a.v := by
  obtain ⟨i,j,hij,hj,he⟩ := two_places hc
  have hi : i<L := by omega
  have hei := (he i hi).mpr (Or.inl rfl)
  have hej := (he j hj).mpr (Or.inr rfl)
  have hcop := periodic_coprime P hpos hne hL hr
  have hodd (k : ℕ) (hk : k<L) (heven : Even (term P k)) : Odd (atState P k).1 := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have hd : 2 ∣ pairGcd (atState P k) := Nat.dvd_gcd h.two_dvd heven.two_dvd
    rw [gcd_period P hr hk.le,show pairGcd P=1 from hcop] at hd
    omega
  have hi' := hodd i hi hei
  have hj' := hodd j hj hej
  have ha (x k : ℕ) : 2 ≤ (atState (atState P x) k).1 ∧ 2 ≤ term (atState P x) k :=
    period_two_le _ (iterate_positive _ (iterate_positive P hpos x) k) hL ((hr.apply_iterate x).apply_iterate k)
  have hs (k : ℕ) : atState P (L+k)=atState P k := by
    rw [Nat.add_comm,atState,Function.iterate_add_apply,hr.eq]
  have hfirst : atState (atState P i) (j-i) = atState P j := by
    rw [shift_state,show i+(j-i)=j by omega]
  have hsecond : atState (atState P j) (L+i-j) = atState P i := by
    rw [shift_state,show j+(L+i-j)=L+i by omega,hs]
  have hmiddle₁ (k : ℕ) (hk : 0<k) (hk' : k<j-i) : Odd (term (atState P i) k) := by
    apply Nat.not_even_iff_odd.mp
    intro h
    change Even (atState (atState P i) k).2 at h
    rw [shift_state] at h
    have := (he (i+k) (by omega)).mp h
    omega
  have hmiddle₂ (k : ℕ) (hk : 0<k) (hk' : k<L+i-j) : Odd (term (atState P j) k) := by
    apply Nat.not_even_iff_odd.mp
    intro h
    change Even (atState (atState P j) k).2 at h
    rw [shift_state] at h
    by_cases hsmall : j+k<L
    · have := (he (j+k) hsmall).mp h
      omega
    · have heq : j+k=L+(j+k-L) := by omega
      rw [heq,hs] at h
      have := (he (j+k-L) (by omega)).mp h
      omega
  have hA := gap_run (P:=atState P i) (d:=j-i) (by omega) (iterate_positive P hpos i) (ha i) hi' hei
    (show Even (atState (atState P i) (j-i)).2 from hfirst.symm ▸ hej) hmiddle₁
  have hB := gap_run (P:=atState P j) (d:=L+i-j) (by omega) (iterate_positive P hpos j) (ha j) hj' hej
    (show Even (atState (atState P j) (L+i-j)).2 from hsecond.symm ▸ hei) hmiddle₂
  rw [hfirst] at hA
  rw [hsecond] at hB
  refine ⟨_,_,⟨j-i-2,L+i-j-2,_,_,_,_⟩,?_,hA,hB⟩
  intro h
  exact (Nat.not_even_iff_odd.mpr hi') (h ▸ hei)

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.rotate_even_pair
