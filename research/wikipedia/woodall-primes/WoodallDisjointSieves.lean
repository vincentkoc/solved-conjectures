import WoodallThinModuli

/-! # A family of disjoint finite prime sieves -/

open Finset
namespace WoodallPrimes.ResidueDistribution

theorem disjoint_sieves (k : ℕ) (F : Finset Nat.Primes) {ε : ℝ} (he : 0 < ε) :
    ∃ W : Fin k → Finset Nat.Primes,
      (∀ i, Disjoint (W i) F ∧ ((modulus (W i)).totient:ℝ)/modulus (W i) < ε) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) := by
  induction k generalizing F with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨P,hP,hp⟩ := thin_modulus F he
    obtain ⟨W,hW,hdis⟩ := ih (F ∪ P)
    let V : Fin (k+1) → Finset Nat.Primes := Fin.cons P W
    have hV0 : V 0=P := rfl
    have hVs (i : Fin k) : V i.succ=W i := rfl
    refine ⟨V,?_,?_⟩
    · intro i
      refine Fin.cases ⟨hP,hp⟩ (fun j => ?_) i
      simpa only [hVs] using
        And.intro ((hW j).1.mono_right Finset.subset_union_left) (hW j).2
    · intro i j hne
      refine Fin.cases (motive:=fun i => ∀ j, i ≠ j →
        Disjoint (V i) (V j)) ?_ ?_ i j hne
      · intro j
        refine Fin.cases (motive:=fun j => (0:Fin (k+1)) ≠ j →
          Disjoint (V 0) (V j)) (fun h => (h rfl).elim)
          (fun u _ => ?_) j
        simpa only [hV0,hVs] using
          ((hW u).1.mono_right Finset.subset_union_right).symm
      · intro u j
        refine Fin.cases (motive:=fun j => u.succ ≠ j →
          Disjoint (V u.succ) (V j))
          (fun _ => ?_) (fun v h => ?_) j
        · simpa only [hV0,hVs] using
            (hW u).1.mono_right Finset.subset_union_right
        · simpa only [hVs] using hdis (fun huv => h (congrArg Fin.succ huv))

end WoodallPrimes.ResidueDistribution

#print axioms WoodallPrimes.ResidueDistribution.disjoint_sieves
