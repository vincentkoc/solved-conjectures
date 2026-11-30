import MinimalPrimeF19Blocks

/-! # A uniform interval count for simultaneous certificates -/

namespace MinimalPrime.F19Blocks

/-- Count parameters in the half-open convention `T < u ≤ T + N`. -/
noncomputable def certifiedStarts (r d e W K Y T N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc T (T+N)).filter fun u =>
    ∃ P : Fin W × Fin K → ℕ, Function.Injective P ∧
      ∀ x, (P x).Prime ∧ Y<P x ∧ P x ∣ term (6*(r+d*u+e*(x.1:ℕ))+3)

theorem uniform_block_count (r d e W K Y : ℕ) (hd : 0<d) :
    ∃ b h : ℕ, 0<h ∧ ∀ T≥b, ∀ N : ℕ,
      N/h≤(certifiedStarts r d e W K Y T N).card := by
  classical
  obtain ⟨b,h,pos,P,inj,all⟩ := surviving_blocks r d e W K Y hd
  refine ⟨b,h,pos,fun T hb N => ?_⟩
  let start := (T-b)/h
  let f := fun j => b+h*(start+(j+1))
  have interval : b+h*start≤T ∧ T<b+h*start+h := by
    have split := Nat.mod_add_div (T-b) h
    have remainder := Nat.mod_lt (T-b) pos
    dsimp [start]; omega
  have maps : Set.MapsTo f (Finset.range (N/h)) (certifiedStarts r d e W K Y T N) := by
    intro j hj
    have jj := Finset.mem_range.mp hj
    have step : (j+1)*h≤N := (Nat.le_div_iff_mul_le pos).mp jj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_,?_⟩,P,inj,fun x => ?_⟩
    · dsimp [f]
      rw [Nat.mul_add,Nat.mul_succ]
      omega
    · dsimp [f]
      rw [Nat.mul_add,Nat.mul_comm h (j+1)]
      omega
    · obtain ⟨prime,large,dv⟩ := all x
      exact ⟨prime,large,dv (start+(j+1))⟩
  have fi : Function.Injective f := by
    intro x y eq
    dsimp [f] at eq
    have hxy := Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f maps fi.injOn

theorem original_excluded_windows (r d e W : ℕ) (hd : 0<d) :
    ∃ b h : ℕ, 0<h ∧ ∀ (t : ℕ) (i : Fin W),
      ¬MinimalPrime.IsMinimalPrimeInBase 17 (term (6*(r+d*(b+h*t)+e*(i:ℕ))+3)) := by
  obtain ⟨b,h,pos,composite⟩ := composite_windows r d e W hd
  exact ⟨b,h,pos,fun t i hmin => composite t i hmin.2.1⟩

end MinimalPrime.F19Blocks

#print axioms MinimalPrime.F19Blocks.uniform_block_count
#print axioms MinimalPrime.F19Blocks.original_excluded_windows
