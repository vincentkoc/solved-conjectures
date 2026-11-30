import Green39ErodedCoverCatalogue
import Green39PrescribedDirectionUnion

/-! # Summing over every cyclic thickening of every unrestricted complement -/

open Finset Real Green39WeightedSubsetAverage Green39IndependentHitting Green39ProgressionErosion
open Green39ErodedCoverCatalogue Green39PrescribedDirectionUnion
open scoped Classical Pointwise

namespace Green39AllIntervalThickenings

def wins {p : ℕ} [NeZero p] (k m : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ (d : ZMod p), d≠0 ∧ ∃ T : Finset (ZMod p), A+T=univ ∧ (T+interval d k).card ≤ m

theorem monotone {p : ℕ} [NeZero p] (k m : ℕ) {A B : Finset (ZMod p)}
    (sub : A⊆B) : wins k m A → wins k m B := by
  rintro ⟨d,nz,T,yes,md⟩
  refine ⟨d,nz,T,?_,md⟩
  exact eq_univ_of_forall (fun x => (add_subset_add sub (Subset.rfl : T⊆T)) (yes ▸ mem_univ x))

theorem bernoulli {p k m : ℕ} [Fact p.Prime] (kp : 0 < k) (fit : 2*m ≤ p)
    {s q : ℝ} (sp : 0 < s) (qp : 0 < q) (sq : s+q=1) (cost : 1/2 ≤ s*((k-1:ℕ):ℝ))
    (large : 192*log p ≤ (p:ℝ)*s*q^m) :
    avg s q univ (fun A : Finset (ZMod p) => mark (wins k m A)) ≤ (p+1:ℕ)*p*(2/(p:ℝ)^4) := by
  let D := (univ : Finset (ZMod p)).erase 0
  let P := fun (r : ℕ) (d : ZMod p) (A : Finset (ZMod p)) =>
    ∃ U∈family d k m r,A+erosion U d k=univ
  let R := fun (r : ℕ) (A : Finset (ZMod p)) => ∃ d∈D,P r d A
  have incl (A : Finset (ZMod p)) (win : wins k m A) : ∃ r∈range (p+1),R r A := by
    obtain ⟨d,nz,T,cov,dim⟩ := win
    let U := T+interval d k
    let r := (ends U d).card
    have rp : r ≤ p := by simpa [r,ZMod.card] using card_le_univ (ends U d)
    have mem : U∈family d k m r := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,dim,T,?_,rfl⟩
      by_contra! empty
      rw [empty,add_empty] at cov
      exact univ_nonempty.ne_empty cov.symm
    have bigger := add_subset_add (Subset.rfl : A⊆A) (subset T d kp)
    refine ⟨r,mem_range.mpr (by omega),d,mem_erase.mpr ⟨nz,mem_univ _⟩,U,mem,?_⟩
    exact eq_univ_of_forall fun x => bigger (cov ▸ mem_univ x)
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have per (r : ℕ) (d : ZMod p) (hd : d∈D) : avg s q univ (fun A => mark (P r d A)) ≤ 2/(p:ℝ)^4 := by
    have nz := (mem_erase.mp hd).1
    apply (union_bound (family d k m r) (fun U A => A+erosion U d k=univ) sp.le qp.le).trans
    have sum := sum_le_sum (s:=family d k m r) (fun U hu => member hu nz kp fit sp qp sq cost large)
    simp only [sum_const,nsmul_eq_mul] at sum
    have sz : ((family d k m r).card:ℝ) ≤ 2*(p:ℝ)^(2*r) := by exact_mod_cast size nz k m r
    apply sum.trans
    apply (mul_le_mul_of_nonneg_right sz (by positivity)).trans_eq
    rw [pow_add]
    field_simp
  have row (r : ℕ) : avg s q univ (fun A => mark (R r A)) ≤ p*(2/(p:ℝ)^4) := by
    apply (union_bound D (P r) sp.le qp.le).trans
    have h := sum_le_sum (s:=D) (per r)
    have dim : (D.card:ℝ) ≤ p := by exact_mod_cast (show D.card ≤ p by simpa [ZMod.card] using card_le_univ D)
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right dim (by positivity : 0 ≤ 2/(p:ℝ)^4))
  have cmp := avg_mono sp.le qp.le (univ : Finset (ZMod p)) (f:=fun A => mark (wins k m A))
    (g:=fun A => mark (∃ r∈range (p+1),R r A)) (fun A _ => by
      by_cases h : wins k m A
      · simp only [mark,if_pos h,if_pos (incl A h),le_refl]
      · simpa [mark,h] using nonneg_mark (∃ r∈range (p+1),R r A))
  have h := sum_le_sum (s:=range (p+1)) (fun r _ => row r)
  apply (cmp.trans ((union_bound (range (p+1)) R sp.le qp.le).trans h)).trans_eq
  simp [mul_assoc]

#print axioms monotone
#print axioms bernoulli

end Green39AllIntervalThickenings
