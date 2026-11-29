import HosoyaFrequencyEncoding
import HosoyaFrequencyProjection
import HosoyaProjectedFactors

/-! Positive exponential-polynomial frequencies in a factor of the Hosoya binomial. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem simultaneous_evaluation (F G : FrequencyAlgebra K) :
    ∃ z : K, (∀ a ∈ F.coeff.support, (F.coeff a).eval z ≠ 0) ∧
      (∀ b ∈ G.coeff.support, (G.coeff b).eval z ≠ 0) := by
  classical
  let product (T : FrequencyAlgebra K) := ∏ a ∈ T.coeff.support, T.coeff a
  have nz (T : FrequencyAlgebra K) : product T ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha => Finsupp.mem_support_iff.mp ha
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset ((product F * product G).roots.toFinset)
  have good : eval z (product F*product G)≠0 :=
    fun h => hz (Multiset.mem_toFinset.mpr ((mem_roots (mul_ne_zero (nz F) (nz G))).mpr h))
  simpa only [product,eval_mul,mul_ne_zero_iff,eval_prod,Finset.prod_ne_zero_iff] using
    (show ∃ z : K, eval z (product F*product G) ≠ 0 from ⟨z,good⟩)

/-- If a two-term product has irreducible binomials in both orientations at every dilation,
one of its positive-frequency factors has support of size at most one. -/
theorem singleton_spectrum (ι : K →+* ℝ) (F G : FrequencyAlgebra K)
    {u v A B : K} (hu : 0<ι u) (hv : 0<ι v) (diff : u≠v) (na : A≠0) (nb : B≠0)
    (pf : ∀ a ∈ F.coeff.support, 0<ι a) (pg : ∀ b ∈ G.coeff.support, 0<ι b)
    (bin : ∀ n : ℕ, 0<n → Irreducible (X^n-C (-(A/B))) ∧ Irreducible (X^n-C (-(B/A))))
    (prod : F*G = MonoidAlgebra.single u (C A) + MonoidAlgebra.single v (C B)) :
    (F.coeff.support : Set K).Subsingleton ∨ (G.coeff.support : Set K).Subsingleton := by
  classical
  let pairs := (F.coeff.support.product G.coeff.support).image (fun p => p.1*p.2)
  let s := insert u (insert v ((F.coeff.support ∪ G.coeff.support) ∪ pairs))
  have uin : u∈s := mem_insert_self ..
  have vin : v∈s := mem_insert_of_mem (mem_insert_self ..)
  have fin : F.coeff.support ⊆ s := fun a ha => by simp [s,ha]
  have gin : G.coeff.support ⊆ s := fun b hb => by simp [s,hb]
  have both {a b} (ha : a∈F.coeff.support) (hb : b∈G.coeff.support) : a*b ∈ s := by
    have h : a*b∈pairs := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
    simp [s,h]
  have positive : ∀ x ∈ s, 0 < ι x := by
    intro x hx
    simp only [s,pairs,mem_insert,mem_union,mem_image] at hx
    rcases hx with rfl|rfl|(hf|hg)|⟨⟨a,b⟩,hab,rfl⟩
    · exact hu
    · exact hv
    · exact pf _ hf
    · exact pg _ hg
    · obtain ⟨ha,hb⟩ := mem_product.mp hab
      simpa only [map_mul] using mul_pos (pf _ ha) (pg _ hb)
  obtain ⟨e,t,ie,it,add⟩ := positive_frequency_projection ι s positive
  obtain ⟨z,zf,zg⟩ := simultaneous_evaluation F G
  have eq := (encode_product F G e t z (fun a ha b hb =>
    add a (fin ha) b (gin hb) (both ha hb))).symm
  rw [prod,map_add,encode_single,encode_single,eval_C,eval_C] at eq
  have mon :
      (∃ k : ℕ, ∃ c : K, encode e z F=C c*X^k) ∨ (∃ k : ℕ, ∃ c : K, encode e z G=C c*X^k) := by
    rcases lt_or_gt_of_ne (it.ne uin vin diff) with h|h
    · exact monomial_of_two_terms nb h (bin _ (Nat.sub_pos_of_lt h)).1 eq
    · rw [add_comm (C A * _) (C B * _)] at eq
      exact monomial_of_two_terms na h (bin _ (Nat.sub_pos_of_lt h)).2 eq
  rcases mon with ⟨k,c,h⟩|⟨k,c,h⟩
  · left
    exact singleton_of_encoded_monomial F e z (ie.mono fin) zf h
  · right
    exact singleton_of_encoded_monomial G e z (ie.mono gin) zg h

#print axioms singleton_spectrum
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
