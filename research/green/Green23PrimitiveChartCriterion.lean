import Green23ResidueCharts

/-! A finite test for arbitrary predicates on the two ordered leg residues. -/

namespace Green23PrimitiveChartCriterion

open Green23ResidueCharts Green23CoprimeParameterLifts

theorem positive_parameters {M N B : ℕ} (hN : 0 < N) (hM : B+N < M) (co : M.Coprime N)
    (opp : M % 2 ≠ N % 2) :
    B < M^2-N^2 ∧ B < 2*M*N ∧ (M^2-N^2).Coprime (2*M*N) ∧
    IsSquare ((M^2-N^2)^2+(2*M*N)^2) := by
  have hle : N^2 ≤ M^2 := Nat.pow_le_pow_left (by omega) 2
  have eqx : ((M^2-N^2 : ℕ) : ℤ) = (M : ℤ)^2 - (N : ℤ)^2 := by simp [Int.natCast_sub hle]
  have he : ((M:ℤ) % 2 = 0 ∧ (N:ℤ) % 2 = 1) ∨ ((M:ℤ) % 2 = 1 ∧ (N:ℤ) % 2 = 0) := by omega
  have ht := PythagoreanTriple.coprime_classification.mpr
    (show ∃ a b : ℤ,
      ((((M : ℤ)^2-N^2) = a^2-b^2 ∧ 2*(M:ℤ)*N = 2*a*b) ∨
       (((M : ℤ)^2-N^2) = 2*a*b ∧ 2*(M:ℤ)*N = a^2-b^2)) ∧
      (((M:ℤ)^2+N^2 = a^2+b^2) ∨ ((M:ℤ)^2+N^2 = -(a^2+b^2))) ∧ a.gcd b = 1 ∧
      ((a%2=0 ∧ b%2=1) ∨ (a%2=1 ∧ b%2=0)) from
      ⟨M,N,Or.inl ⟨rfl,rfl⟩,Or.inl rfl,by simpa only [Int.gcd_natCast_natCast] using co.gcd_eq_one,he⟩)
  have ex := Nat.sub_add_cancel hle
  refine ⟨?_, ?_, ?_, M^2+N^2, ?_⟩
  · have hsq := Nat.pow_le_pow_left (show B+N+1 ≤ M by omega) 2
    nlinarith only [ex, hsq, hN, Nat.zero_le B]
  · nlinarith only [hM, hN, Nat.le_mul_of_pos_right M hN]
  · change (M^2-N^2).gcd (2*M*N) = 1
    rw [← Int.gcd_natCast_natCast, eqx]
    push_cast
    exact ht.2
  · have e := ht.1.eq
    rw [← eqx] at e
    exact_mod_cast (show ((M^2-N^2:ℕ):ℤ)^2+((2*M*N:ℕ):ℤ)^2 =
      ((M^2+N^2:ℕ):ℤ)*((M^2+N^2:ℕ):ℤ) by push_cast; simpa only [pow_two] using e)

theorem realize_chart {m : ℕ} (hm : 0 < m) {P : ZMod m → ZMod m → Prop} (h : Tested P) (B : ℕ) :
    Occurs P B := by
  obtain ⟨u,v,⟨hl,he⟩,hp⟩ := h
  obtain ⟨M,N,hN,hM,eu,ev,co⟩ := lift (by omega : 0 < 2*m) hl B
  have opp : M % 2 ≠ N % 2 := by
    have e₁ := eu.of_dvd (dvd_mul_right 2 m)
    have e₂ := ev.of_dvd (dvd_mul_right 2 m)
    change M % 2 = _ at e₁
    change N % 2 = _ at e₂
    exact fun eq ↦ he (e₁.symm.trans (eq.trans e₂))
  obtain ⟨hx,hy,hg,hs⟩ := positive_parameters hN hM co opp
  have um := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eu.of_dvd (dvd_mul_left m 2))
  have vm := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ev.of_dvd (dvd_mul_left m 2))
  have ex : ((M^2-N^2:ℕ):ZMod m) = (u.val : ZMod m)^2 - v.val^2 := by
    simp only [Nat.cast_sub (Nat.pow_le_pow_left (by omega : N ≤ M) 2), Nat.cast_pow, um, vm]
  have ey : ((2*M*N:ℕ):ZMod m) = 2*u.val*v.val := by push_cast; rw [um, vm]
  rw [← ex, ← ey] at hp
  rcases hp with h|h
  · exact ⟨_,_,hx,hy,hg,hs,h⟩
  · exact ⟨_,_,hy,hx,hg.symm,by simpa only [add_comm] using hs,h⟩

theorem finite_criterion {m : ℕ} (hm : 0 < m) (P : ZMod m → ZMod m → Prop) :
    (Occurs P 0 ↔ Tested P) ∧ (Tested P ↔ ∀ B, Occurs P B) := by
  exact ⟨⟨reduce_pair hm, fun h ↦ realize_chart hm h 0⟩,
    ⟨realize_chart hm, fun h ↦ reduce_pair hm (h 0)⟩⟩

end Green23PrimitiveChartCriterion
