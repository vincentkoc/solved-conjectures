import Green93RootDifferenceDiscriminant

/-! Enumeration of all roots of monic divisors of a period polynomial over the integers. -/

open Polynomial Finset
open Green93RootDifferenceDiscriminant

namespace Green93PeriodRootEnumeration

theorem list_enum {d : ℕ} {s : Multiset ℂ} (h : s.card = d) :
    ∃ z : Fin d → ℂ, univ.val.map z = s := by
  classical
  let l := s.toList
  have hl : l.length = d := by simp [l, h]
  let z (i : Fin d) := l[i.val]'(by omega)
  have he : List.ofFn z = l := by
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hj
      simp [z]
  exact ⟨z, by simp [he, l]⟩

theorem enumerate {f : ℤ[X]} (hf : f.Monic) {m : ℕ} (hm : 0 < m) (hp : f ∣ X^m-1) :
    ∃ z : Fin f.natDegree → ℂ, Function.Injective z ∧
      (∀ i, (z i)^m=1) ∧ (∀ i, f.eval₂ (Int.castRingHom ℂ) (z i)=0) ∧
      f.map (Int.castRingHom ℂ) = rootPoly z := by
  classical
  let φ := Int.castRingHom ℂ
  let F := f.map φ
  have hF : F.Monic := hf.map _
  have hd : F.natDegree = f.natDegree := hf.natDegree_map _
  have hsplit : F.Splits := IsAlgClosed.splits _
  have hdiv : F ∣ X^m-1 := by simpa [F, φ] using (map_dvd (mapRingHom φ) hp)
  have hsep : F.Separable := (separable_X_pow_sub_C 1 (by exact_mod_cast hm.ne' : (m:ℂ)≠0)
    one_ne_zero).of_dvd (by simpa using hdiv)
  obtain ⟨z,he⟩ := list_enum (hsplit.natDegree_eq_card_roots.symm.trans hd)
  have hj : Function.Injective z := by
    have hh := Polynomial.nodup_roots hsep
    rw [← he, Multiset.nodup_map_iff_inj_on univ.nodup] at hh
    exact fun i j h => hh i (by simp) j (by simp) h
  have hz (i : Fin f.natDegree) : (z i) ∈ F.roots := by rw [← he]; simp
  have hr (i : Fin f.natDegree) : F.IsRoot (z i) := (mem_roots hF.ne_zero).mp (hz i)
  refine ⟨z, hj, fun i => ?_, fun i => ?_, ?_⟩
  · have ha := (hr i).dvd hdiv
    simpa [Polynomial.IsRoot, sub_eq_zero] using ha
  · simpa [F, φ, eval₂_eq_eval_map] using hr i
  · change F = rootPoly z
    rw [hsplit.eq_prod_roots_of_monic hF, ← he]
    simp only [rootPoly, Finset.prod, Multiset.map_map, Function.comp_def]

end Green93PeriodRootEnumeration
