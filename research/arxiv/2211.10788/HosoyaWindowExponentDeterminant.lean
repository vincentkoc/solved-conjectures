import HosoyaSignedValuationRows
import HosoyaValuationMatrix

/-! An explicit finite exceptional set of exponent primes for every late window.
The same integer controls every selection of signed exponents on its sites. -/
namespace Arxiv.«2211.10788».WindowValuations
open Finset HosoyaPowerIsolation
open scoped Matrix
noncomputable section

theorem exponent_height (u : Site) {p : ℕ} (pp : p.Prime) :
    (val u).factorization p≤u.2+3 := by
  have pos : 0<val u := by
    have low := u.1.supportBounds.lower u.2
    by_contra! z
    change u.1.value u.2≤0 at z
    simp [Nat.eq_zero_of_le_zero z] at low
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  exact (Nat.pow_le_pow_left pp.two_le _).trans ((Nat.le_of_dvd pos (Nat.ordProj_dvd _ _)).trans
    (u.1.supportBounds.upper u.2))

theorem window_determinant_outside {n H : ℕ} (S : Finset ℕ) (T : Finset Site) (sub : T⊆sites n H)
    (strong : ∀ u∈T, ∃ p : ℕ, p.Prime ∧ p∉S ∧
      (∑ v∈T.erase u,(val v).factorization p)<(val u).factorization p) :
    ∃ D : ℤ, D≠0 ∧ D.natAbs≤T.card.factorial*(n+H+3)^T.card ∧
      ∀ (e : Site → ℤ) (k : ℤ) (a z : ℚˣ), IsRationalSUnit S a → (∏ u∈T,siteUnit u^e u)=a*z^k →
        ∀ u∈T,k∣D*e u := by
  classical
  have choice (u : T) := strong u u.property
  choose p pp outside more using choice
  let v (i j : T) := (val j.val).factorization (p i)
  let A : Matrix T T ℤ := Matrix.of fun i j => (v i j:ℤ)
  have dom (i : T) : ∑ j∈univ.erase i,v i j < v i i := by
    have lhs := sum_erase_add (s:=univ) (f:=v i) (mem_univ i)
    have rhs := sum_erase_add (s:=T) (f:=fun j => (val j).factorization (p i)) i.property
    have tot : (∑ j : T, v i j)=∑ j∈T,(val j).factorization (p i) :=
      sum_coe_sort T (fun j => (val j).factorization (p i))
    have h := more i
    change _<(v i i) at h
    have diag : v i i=(val i.val).factorization (p i) := rfl
    omega
  have cap (i j : T) : v i j≤n+H+3 := by
    have hi := (mem_Icc.mp (mem_product.mp (sub j.property)).2).2
    exact (exponent_height j.val (pp i)).trans (by omega)
  refine ⟨A.det,dominant_det v dom,by simpa [A] using det_height v cap,?_⟩
  intro e k a z unit rel u hu
  have erel : (∏ j : T,siteUnit j.val^e j.val)=a*z^k := (prod_coe_sort T (fun j => siteUnit j^e j)).trans rel
  let g (j : T) := e j.val
  have hdiv (i : T) : k∣(A *ᵥ g) i := by
    have ha : primeCoordinate (p i) (pp i) a=1 := unit (p i) (pp i) (outside i)
    have hh := congrArg (primeCoordinate (p i) (pp i)) erel
    rw [map_prod,map_mul,ha,one_mul,map_zpow] at hh
    simp_rw [map_zpow] at hh
    have lifted := congrArg Multiplicative.toAdd hh
    rw [toAdd_prod,toAdd_zpow] at lifted
    simp only [toAdd_zpow,zsmul_eq_mul,coordinate_site] at lifted
    exact ⟨_,by simpa only [A,Matrix.mulVec,Matrix.of_apply,dotProduct,v,g,Int.cast_id,mul_comm] using lifted⟩
  exact divides_coordinates A g k hdiv ⟨u,hu⟩

theorem window_determinant_of_dominance {n H : ℕ} (T : Finset Site) (sub : T⊆sites n H)
    (strong : ∀ u∈T, ∃ p : ℕ, p.Prime ∧
      (∑ v∈T.erase u,(val v).factorization p)<(val u).factorization p) :
    ∃ D : ℤ, D≠0 ∧ D.natAbs≤T.card.factorial*(n+H+3)^T.card ∧
      ∀ (e : Site → ℤ) (k : ℤ) (z : ℚˣ), (∏ u∈T,siteUnit u^e u)=z^k →
        ∀ u∈T,k∣D*e u := by
  obtain ⟨D,nz,cap,rows⟩ := window_determinant_outside ∅ T sub (by simpa using strong)
  refine ⟨D,nz,cap,fun e k z rel => rows e k 1 z ?_ (by simpa using rel)⟩
  intro p hp _
  simp

theorem window_determinant {n H : ℕ} (room : 4*(H+1)*(H+10)<n) (T : Finset Site)
    (sub : T⊆sites n H) :
    ∃ D : ℤ, D≠0 ∧ D.natAbs≤T.card.factorial*(n+H+3)^T.card ∧
      ∀ (e : Site → ℤ) (k : ℤ) (z : ℚˣ), (∏ u∈T,siteUnit u^e u)=z^k →
        ∀ u∈T,k∣D*e u :=
  window_determinant_of_dominance T sub (window_dominance room T sub)

#print axioms window_determinant_outside
#print axioms window_determinant_of_dominance
#print axioms exponent_height
#print axioms window_determinant
end
end Arxiv.«2211.10788».WindowValuations
