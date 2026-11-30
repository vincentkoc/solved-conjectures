import MinimalPrimeF19Simultaneous

/-! # Blocks with arbitrarily many large prime factors among surviving base-17 exponents -/

namespace MinimalPrime.F19Blocks

/-- Disjoint prime factors for an arbitrary block width and a prescribed stride
within each block. Starts are constrained to any given positive-step progression. -/
theorem factor_blocks (r d e W K Y : ℕ) (hd : 0<d) :
    ∃ b h : ℕ, 0<h ∧ ∃ P : Fin W × Fin K → ℕ, Function.Injective P ∧
      ∀ x : Fin W × Fin K, (P x).Prime ∧ Y<P x ∧ ∀ t : ℕ,
        P x ∣ term (r+d*(b+h*t)+e*(x.1:ℕ)) := by
  obtain ⟨b,h,pos,P,inj,all⟩ := finite_patterns (Finset.univ : Finset (Fin W × Fin K))
    (fun x => r+e*(x.1:ℕ)) (fun _ => d) (fun _ => hd) Y
  refine ⟨b,h,pos,P,fun _ _ eq => inj (by simp) (by simp) eq,fun x => ?_⟩
  obtain ⟨prime,large,dv⟩ := all x (Finset.mem_univ _)
  exact ⟨prime,large,fun t => by simpa only [Nat.add_right_comm r] using dv t⟩

/-- The same conclusion in the exponents `6t+3` retained by the digit reduction. -/
theorem surviving_blocks (r d e W K Y : ℕ) (hd : 0<d) :
    ∃ b h : ℕ, 0<h ∧ ∃ P : Fin W × Fin K → ℕ, Function.Injective P ∧
      ∀ x : Fin W × Fin K, (P x).Prime ∧ Y<P x ∧ ∀ t : ℕ,
        P x ∣ term (6*(r+d*(b+h*t)+e*(x.1:ℕ))+3) := by
  obtain ⟨b,h,pos,P,inj,all⟩ := factor_blocks (6*r+3) (6*d) (6*e) W K Y (by positivity)
  refine ⟨b,h,pos,P,inj,fun x => ?_⟩
  obtain ⟨prime,large,dv⟩ := all x
  refine ⟨prime,large,fun t => ?_⟩
  rw [show 6*(r+d*(b+h*t)+e*(x.1:ℕ))+3=6*r+3+6*d*(b+h*t)+6*e*(x.1:ℕ) by ring]
  exact dv t

theorem composite_windows (r d e W : ℕ) (hd : 0<d) :
    ∃ b h : ℕ, 0<h ∧ ∀ (t : ℕ) (i : Fin W),
      ¬(term (6*(r+d*(b+h*t)+e*(i:ℕ))+3)).Prime := by
  obtain ⟨b,h,pos,P,inj,all⟩ := surviving_blocks r d e W 2 0 hd
  refine ⟨b,h,pos,fun t i prime => ?_⟩
  have p0 := all (i,0)
  have p1 := all (i,1)
  have e0 := (Nat.prime_dvd_prime_iff_eq p0.1 prime).mp (p0.2.2 t)
  have e1 := (Nat.prime_dvd_prime_iff_eq p1.1 prime).mp (p1.2.2 t)
  have clash := congrArg Prod.snd (inj (e0.trans e1.symm))
  exact (by decide : (0:Fin 2)≠1) clash

end MinimalPrime.F19Blocks

#print axioms MinimalPrime.F19Blocks.factor_blocks
#print axioms MinimalPrime.F19Blocks.surviving_blocks
#print axioms MinimalPrime.F19Blocks.composite_windows
