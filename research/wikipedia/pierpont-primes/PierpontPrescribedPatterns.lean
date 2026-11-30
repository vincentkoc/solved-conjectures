import PierpontSimultaneousFactors

/-! Arbitrarily many distinct large factors in every cell of a finite exponent pattern. -/
namespace PierpontPrime.FactorWindows

theorem pattern {ι : Type*} [Fintype ι] (a b : ι → ℕ) (r B D : ℕ) (hd : 0<D) :
    ∃ (n L : ℕ) (p : ι × Fin r → ℕ), D ∣ n ∧ 0<L ∧ D ∣ L ∧ Function.Injective p ∧
      ∀ x, B < p x ∧ (p x).Prime ∧
        ∀ u v : ℕ, p x ∣ value (a x.1+1+n+L*u) (b x.1+1+n+L*v) := by
  classical
  let J := ι × Fin r
  let e := Fintype.equivFin J
  let A (i : ℕ) := if hi : i < Fintype.card J then a (e.symm ⟨i,hi⟩).1 else 0
  let C (i : ℕ) := if hi : i < Fintype.card J then b (e.symm ⟨i,hi⟩).1 else 0
  obtain ⟨n,L,q,dn,lp,dl,good⟩ := simultaneous_factors A C B D hd (Fintype.card J)
  have inc : StrictMono (fun j : Fin (Fintype.card J) => q j) :=
    fun i j hij => (good j j.isLt).2.2.1 i hij
  refine ⟨n,L,fun x => q (e x),dn,lp,dl,inc.injective.comp e.injective,?_⟩
  intro x
  obtain ⟨above,prime,_,div⟩ := good (e x) (e x).isLt
  exact ⟨above,prime,by simpa [A,C,(e x).isLt] using div⟩

theorem rectangular_blocks (H r B D : ℕ) (hd : 0<D) :
    ∃ (n L : ℕ) (p : (Fin H × Fin H) × Fin r → ℕ),
      D ∣ n ∧ 0<L ∧ D ∣ L ∧ Function.Injective p ∧
      ∀ x, B < p x ∧ (p x).Prime ∧ ∀ u v : ℕ,
        p x ∣ 2^((x.1.1:ℕ)+1+n+L*u)*3^((x.1.2:ℕ)+1+n+L*v)+1 :=
  pattern (fun x : Fin H × Fin H => (x.1:ℕ)) (fun x => (x.2:ℕ)) r B D hd

theorem consecutive_coprime_exponents (H r B D : ℕ) (hd : 0<D) :
    ∃ (n L : ℕ) (p : Fin H × Fin r → ℕ), D ∣ n ∧ 0<L ∧ D ∣ L ∧ Function.Injective p ∧
      ∀ x, B < p x ∧ (p x).Prime ∧ ∀ t : ℕ,
        let k := (x.1:ℕ)+1+n+L*t
        Nat.Coprime k (k+1) ∧ p x ∣ 2^k*3^(k+1)+1 := by
  obtain ⟨n,L,p,dn,lp,dl,inj,all⟩ := pattern (fun i : Fin H => (i:ℕ)) (fun i => (i:ℕ)+1) r B D hd
  refine ⟨n,L,p,dn,lp,dl,inj,?_⟩
  intro x
  obtain ⟨above,prime,div⟩ := all x
  refine ⟨above,prime,?_⟩
  intro t
  dsimp only
  constructor
  · exact Nat.coprime_self_add_right.mpr (by simp)
  · simpa only [value,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using div t t

#print axioms PierpontPrime.FactorWindows.pattern
#print axioms PierpontPrime.FactorWindows.rectangular_blocks
#print axioms PierpontPrime.FactorWindows.consecutive_coprime_exponents

end PierpontPrime.FactorWindows
