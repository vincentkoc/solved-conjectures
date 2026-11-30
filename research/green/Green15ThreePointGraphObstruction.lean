import Green15IntegralGraphTriples

/-! An ordered midpoint is a three-element progression under the ENat.card
convention of the pinned Green 15 declaration. -/

namespace Green15ThreePointGraphObstruction

theorem violates {f : ℕ → ℤ} {i d : ℕ} (hd : 0 < d)
    (eq : f i + f (i + 2*d) = 2*f (i+d)) :
    ¬ Set.IsAPOfLengthFree {((n, f n) : ℤ × ℤ) | (n : ℕ)} 3 := by
  let p (n : ℕ) : ℤ × ℤ := (n, f n)
  let a := p i
  let b := p (i+d)
  let c := p (i+2*d)
  have ab : a ≠ b := by intro h; have := congrArg Prod.fst h; change (i:ℤ) = (i+d:ℕ) at this; omega
  have ac : a ≠ c := by intro h; have := congrArg Prod.fst h; change (i:ℤ) = (i+2*d:ℕ) at this; omega
  have bc : b ≠ c := by intro h; have := congrArg Prod.fst h; change ((i+d:ℕ):ℤ) = (i+2*d:ℕ) at this; omega
  have next : a + ((b-a) + (b-a)) = c := by
    ext
    · change (i:ℤ) + (((i+d:ℕ):ℤ)-i + (((i+d:ℕ):ℤ)-i)) = ((i+2*d:ℕ):ℤ); omega
    · change f i + (f (i+d)-f i + (f (i+d)-f i)) = f (i+2*d); omega
  have hs : ({a,b,c} : Set (ℤ × ℤ)).IsAPOfLength 3 := by
    refine ⟨a, b-a, ?_, ?_⟩
    · simp [ab, ac, bc, ENat.card_eq_coe_fintype_card]
    · ext x
      constructor
      · rintro (rfl | rfl | hx)
        · exact ⟨0, by decide, by simp⟩
        · exact ⟨1, by decide, by abel⟩
        · have hx' : x = c := hx
          exact ⟨2, by decide, by simpa only [two_nsmul, hx'] using next⟩
      · rintro ⟨m, hm, rfl⟩
        have hm' : m < 3 := by exact_mod_cast hm
        interval_cases m
        · exact Or.inl (by simp)
        · exact Or.inr (Or.inl (by simp only [one_nsmul]; abel))
        · exact Or.inr (Or.inr (by simpa only [Set.mem_singleton_iff, two_nsmul] using next))
  intro free
  apply (by decide : ¬ (3 : ℕ∞) ≤ 1)
  apply free _ ?_ hs
  intro x hx
  rcases hx with rfl | rfl | hx
  · exact ⟨i,rfl⟩
  · exact ⟨i+d,rfl⟩
  · exact ⟨i+2*d,(show x = c from hx).symm⟩

end Green15ThreePointGraphObstruction

#print axioms Green15ThreePointGraphObstruction.violates
