import Erdos478ChosenWordPrime

/-! Use the degree of the selected orbit for the prime search, and the full word set for exclusions. -/
namespace Erdos478.ReflectedOrbit
open Finset Polynomial EffectiveResolvent
noncomputable section

theorem orbit_bounded_specialization {S : Type*} [CommRing S] [IsDomain S] [CharZero S]
    [Algebra.IsIntegral ℤ S] (j : S →+* ℂ) (hj : Function.Injective j)
    (method : RootPrimeBound) {n : ℕ} (hn : 0<n) (d : Fin n → ℕ)
    (f : Fin n → ℤ[X]) (a : (i : Fin n) → Fin (d i) ↪ S)
    (hf : ∀ i,(f i).map (Int.castRingHom S)=∏ l,(X-C (a i l))) (t : Word d)
    (U B E : ℕ) (hU : 0<U) (hB : 0<B) (hr : ∀ i l,‖j (a i l)‖≤U)
    (degree : ∀ M : ℕ,(minpoly ℤ (wordValue (M:S) (fun i => a i (t i)))).natDegree≤E) :
    let D := Fintype.card (Word d)
    let V := wordBound n D U
    ∃ e≤E,∃ p≤method.bound e V (B*(2*V)^(D^2)),p.Prime ∧ ¬p∣B ∧
      ∃ Q : Ideal S,Q.IsMaximal ∧ (p:S)∈Q ∧ ∀ i,∃ m : ℤ,a i (t i)-(m:S)∈Q := by
  classical
  let D := Fintype.card (Word d)
  let V := wordBound n D U
  let b (i : Fin n) := (a i).trans (⟨j,hj⟩ : S ↪ ℂ)
  obtain ⟨M,hM,hsep⟩ := word_separator hn d b
  let tag : Word d ↪ ℂ := ⟨fun u => wordValue (M:ℂ) (fun i => b i (u i)),hsep⟩
  let W := wordPolynomial n f d (M:ℤ)
  have roots : W.map (Int.castRingHom ℂ)=∏ u,(X-C (tag u)) := by
    have split (i : Fin n) : (f i).map (Int.castRingHom ℂ)=∏ l,(X-C (b i l)) := by
      change (f i).map (Int.castRingHom ℂ)=∏ l,(X-C (j (a i l)))
      simpa only [Polynomial.map_map,RingHom.ext_int (j.comp _) (Int.castRingHom ℂ),
        Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using congrArg (Polynomial.map j) (hf i)
    rw [show W=wordPolynomial n f d (M:ℤ) from rfl,wordPolynomial_map]
    simp_rw [split]
    simpa [tag] using wordPolynomial_factors d (fun i => b i) (M:ℂ)
  have radius (u : Word d) : ‖tag u‖≤V := by
    have bound := tag_norm (fun i => b i (u i)) (fun i => hr i (u i)) (M:=M) (Equiv.refl _)
    have norm : ‖tag u‖≤(n*U*(M+1)^n:ℕ) := by
      simpa [tag,EffectiveResolvent.tag,Polynomial.ofFn_eq_sum_monomial,eval_finsetSum,wordValue,mul_comm,Function.comp_def] using bound
    apply norm.trans
    exact_mod_cast (by dsimp [V,D,wordBound]; gcongr : n*U*(M+1)^n≤V)
  let x := wordValue (M:S) (fun i => a i (t i))
  let g := minpoly ℤ x
  have root : W.aeval x=0 := by
    apply hj
    change j (W.eval₂ (Int.castRingHom S) x)=j 0
    rw [hom_eval₂,RingHom.ext_int (j.comp _) (Int.castRingHom ℂ),map_zero,←eval_map,roots,eval_prod]
    apply Finset.prod_eq_zero (mem_univ t)
    simp only [eval_sub,eval_X,eval_C,sub_eq_zero]
    simp only [x,wordValue,map_sum,map_mul,map_pow,map_natCast]
    rfl
  have int := Algebra.IsIntegral.isIntegral (R:=ℤ) x
  have ⟨positive,height⟩ := bad_bound W tag roots V (by dsimp [V,wordBound]; positivity) radius
  obtain ⟨_,p,limit,prime,avoid,z,hit⟩ := bounded_factor_prime method W g tag roots (minpoly.monic int)
    (minpoly.natDegree_pos int) (minpoly.isIntegrallyClosed_dvd int root) V (B*(bad W).natAbs) (Nat.mul_pos hB positive) radius
  let : Fact p.Prime := ⟨prime⟩
  have nonzero : W≠0 := by
    intro eq
    have nz : (∏ u, (X-C (tag u)))≠0 := (monic_prod_of_monic _ _ (fun u _ => monic_X_sub_C (tag u))).ne_zero
    exact nz (by simpa only [eq,Polynomial.map_zero] using roots.symm)
  have posW : 0<W.natDegree := (minpoly.natDegree_pos int).trans_le (natDegree_le_of_dvd
    (minpoly.isIntegrallyClosed_dvd int root) nonzero)
  have sep := separable_at_good_prime W posW.ne' p (fun h => avoid (dvd_mul_of_dvd_right h B))
  exact ⟨g.natDegree,degree M,p,limit.trans (method.mono _ _ (Nat.mul_le_mul_left _ height)),
    prime,fun h => avoid (dvd_mul_of_dvd_left h _),chosen_word_reduction d f (fun i => a i) hf M t sep z hit⟩

#print axioms orbit_bounded_specialization
end
end Erdos478.ReflectedOrbit