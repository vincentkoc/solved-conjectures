import Green21DyadicIntegerPalette

/-! # Rado and Milićević bounds for equations at arbitrary dyadic scales -/

namespace Green21DyadicScaleFamilies

open Green21 Green21ExactDyadicOrder Green21BoundedOddParts Green21DyadicIntegerPalette

def palette (k L : ℕ) := ((2^k)^2+1)*2^L

def Lifted {k r : ℕ} (B : ℕ) (a : Fin k → ZMod (2^r)) : Prop :=
  ∃ b : Fin k → ℤ, Bounded b B ∧ ∀ i,(b i : ZMod (2^r))=a i

theorem milicevic_bounded (k B : ℕ) : ∃ K : ℕ, K=palette k (bits k B) ∧
    ∀ r : ℕ, 0<r → ∀ a : Fin k → ZMod (2^r), Lifted B a →
      ∃ col : ZMod (2^r) → Fin K, ∀ x : Fin k → ZMod (2^r),
      (∀ i j,col (x i)=col (x j)) → ∑ i,a i*x i=0 →
      ∀ i,2^(r-maxDepth a) ∣ (x i).val := by
  refine ⟨_,rfl,?_⟩
  rintro r _ a ⟨b,hb,rep⟩
  have eq : (fun i => (b i : ZMod (2^r)))=a := funext rep
  subst a
  exact dyadic b hb (enough k B)

theorem rado_bounded (k B : ℕ) (a : Fin k → ℤ) (ha : Bounded a B)
    (h : ¬RadoCondition a) : minColours a ≤ palette k (bits k B) :=
  minColours_bounded a ha (enough k B) h

theorem powers_bounded {k : ℕ} (a : Fin k → ℤ)
    (h : ∀ i,∃ t : ℕ, a i=(2:ℤ)^t ∨ a i= -(2:ℤ)^t) : Bounded a 1 := by
  intro i
  obtain ⟨t,e|e⟩ := h i
  · rw [e,pow_order,abs_of_nonneg (by positivity)]
    simp
  · have neg : ord (-(2:ℤ)^t) = ord ((2:ℤ)^t) := by simp [ord,padicValInt]
    rw [e,neg,pow_order,abs_neg,abs_of_nonneg (by positivity)]
    simp

theorem bits_one {k : ℕ} (hk : 0<k) : 1*(1+1)^(k-1)<2^k := by
  simp only [one_mul]
  exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega)

theorem signed_dyadic {k r : ℕ} (hk : 0<k) (a : Fin k → ZMod (2^r))
    (h : ∀ i, ∃ t : ℕ, a i=(2:ZMod (2^r))^t ∨ a i= -(2:ZMod (2^r))^t) :
    ∃ col : ZMod (2^r) → Fin (palette k k), ∀ x : Fin k → ZMod (2^r),
      (∀ i j,col (x i)=col (x j)) → ∑ i,a i*x i=0 →
      ∀ i,2^(r-maxDepth a) ∣ (x i).val := by
  classical
  choose t ht using h
  let b : Fin k → ℤ := fun i => if a i=2^t i then 2^t i else -2^t i
  have rep : (fun i => (b i : ZMod (2^r)))=a := by
    funext i
    by_cases e : a i=2^(t i)
    · simp [b,e]
    · simp only [b,if_neg e,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
      exact ((ht i).resolve_left e).symm
  have hb := powers_bounded b (fun i => ⟨t i,by dsimp [b]; split <;> simp⟩)
  rw [←rep]
  exact dyadic b hb (bits_one hk)

theorem signed_integer {k : ℕ} (hk : 0<k) (a : Fin k → ℤ)
    (h : ∀ i,∃ t : ℕ, a i=(2:ℤ)^t ∨ a i= -(2:ℤ)^t) (hn : ¬RadoCondition a) :
    minColours a ≤ palette k k := minColours_bounded a (powers_bounded a h) (bits_one hk) hn

end Green21DyadicScaleFamilies

#print axioms Green21DyadicScaleFamilies.milicevic_bounded
#print axioms Green21DyadicScaleFamilies.signed_dyadic
#print axioms Green21DyadicScaleFamilies.signed_integer
