import CunninghamJonesQuinticWindowHeights

/-! The qualitative even-product independence rules out a polynomial
square in the normalized bank. Its coefficient bounds then give one
effective threshold for every subbank. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset Filter JonesDiscriminantRank JonesEffectiveSquareGaps
open scoped Classical
noncomputable section

theorem bank_scaling {t H : ℕ} (odd : Odd t) (S : Finset ℕ) (inside : ∀ k∈S,k≤H)
    (even : Even S.card) : ∃ w : ℤ,w≠0 ∧
      (bank ℤ H S).eval (argument H t:ℤ)=(∏ k∈S,actualDisc 5 t k)*w^2 := by
  obtain ⟨b,card⟩ := even
  let w := (5:ℤ)^b*(∏ k∈S,multiplier (scale H k))
  have pos : 0<w := mul_pos (by positivity) (prod_pos (fun k _ => by unfold multiplier scale;positivity))
  refine ⟨w,pos.ne',?_⟩
  rw [bank,eval_prod,prod_congr rfl (fun k hk => atom_specialization odd (inside k hk))]
  simp only [prod_mul_distrib,prod_const,prod_pow,card,pow_add,w]
  ring

theorem scaling_square_iff {a w : ℤ} (wn : w≠0) : IsSquare (a*w^2) ↔ IsSquare a := by
  refine ⟨?_,fun ⟨v,h⟩ => ⟨v*w,by rw [h];ring⟩⟩
  rintro ⟨v,h⟩
  apply Rat.isSquare_intCast_iff.mp
  apply cancel_square_factor (a:=(w:ℚ)) (by exact_mod_cast wn)
  exact ⟨(v:ℚ),by exact_mod_cast h⟩

theorem no_even_bank_square {H : ℕ} {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k≤H) (even : Even S.card) : ¬IsSquare (bank ℤ H S) := by
  rintro ⟨P,hP⟩
  obtain ⟨T,h⟩ := eventually_atTop.mp (even_subbanks (n:=5) (by decide) S)
  let t := 2*T+1
  have odd : Odd t := ⟨T,rfl⟩
  have no := h t (by dsimp [t];omega) odd S le_rfl ne even
  obtain ⟨w,wn,eq⟩ := bank_scaling odd S inside even
  apply no ((scaling_square_iff wn).mp (eq ▸ ?_))
  exact ⟨P.eval (argument H t:ℤ),by rw [hP,eval_mul]⟩

theorem window_classes {H t : ℕ} (odd : Odd t) {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k≤H) (large : 331*(H+1)^2≤t) : ¬IsSquare (∏ k∈S,actualDisc 5 t k) := by
  rcases Nat.even_or_odd S.card with even|od
  · have cap := above_cutoff ne inside large
    have d : 2*(2*S.card)=4*S.card := by omega
    have no := bounded_square_values (bank ℤ H S) (m:=2*S.card) (B:=budget H S)
      (by have := card_pos.mpr ne;omega) cap.1 ((bank_shape ℤ H S).2.trans d.symm) (bank_shape ℤ H S).1
      (by rw [d];exact bank_four H S) (by rw [d];exact fun _ => coefficient_bound H S)
      (no_even_bank_square ne inside even) cap.2
    obtain ⟨w,wn,eq⟩ := bank_scaling odd S inside even
    rw [eq,scaling_square_iff wn] at no
    exact no
  · exact odd_nonsquare t od

#print axioms no_even_bank_square
#print axioms window_classes
end
end CunninghamChain.QuinticBanks
