import FernandesDiagonalCount

/-! Ordered-pair generation probabilities in the original equal-sign subgroup. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv.Perm Subgroup

noncomputable def likelihood (G : Type*) [Group G] : ℝ :=
  (Nat.card (GenPair G):ℝ) / (Nat.card G:ℝ)^2

theorem likelihood_mem {G : Type*} [Group G] [Finite G] :
    0 ≤ likelihood G ∧ likelihood G ≤ 1 := by
  have hc := Nat.card_le_card_of_injective (fun p : GenPair G => p.val) Subtype.val_injective
  rw [Nat.card_prod] at hc
  constructor
  · unfold likelihood
    positivity
  · apply (div_le_one (by exact_mod_cast (pow_pos (Nat.card_pos (α:=G)) 2))).mpr
    exact_mod_cast (by simpa [pow_two] using hc : Nat.card (GenPair G) ≤ Nat.card G^2)

theorem gamma_card {m n : ℕ} (hm : 2 ≤ m) :
    Nat.card (gammaSubgroup m n)*2 = Nat.card (Sym m)*Nat.card (Sym n) := by
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hs : Function.Surjective (signDiffHom m n) := by
    intro z
    obtain ⟨p,hp⟩ := sign_surjective (Fin m) z
    exact ⟨(p,1),by simp [signDiffHom,hp]⟩
  have hi : (gammaSubgroup m n).index=2 := by
    rw [gammaSubgroup,index_ker,MonoidHom.range_eq_top.mpr hs]
    simp_rw [mem_top,Nat.card_eq_fintype_card,Fintype.card_subtype_true,Fintype.card_units_int]
  rw [← hi,card_mul_index,Nat.card_prod]

theorem unequal_likelihood {m n : ℕ} (hm : 5 ≤ m) (hn : 2 ≤ n) (hlt : n < m) :
    likelihood (gammaSubgroup m n)=4/3*likelihood (Sym m)*likelihood (Sym n) := by
  have hc : (Nat.card (gammaSubgroup m n):ℝ)=Nat.card (Sym m)*Nat.card (Sym n)/2 := by
    have h : (Nat.card (gammaSubgroup m n):ℝ)*2=Nat.card (Sym m)*Nat.card (Sym n) := by
      exact_mod_cast gamma_card (n:=n) (by omega : 2 ≤ m)
    linarith
  have hg : (Nat.card (GenPair (gammaSubgroup m n)):ℝ)=
      Nat.card (GenPair (Sym m))*Nat.card (GenPair (Sym n))/3 := by
    have h : 3*(Nat.card (GenPair (gammaSubgroup m n)):ℝ)=
        Nat.card (GenPair (Sym m))*Nat.card (GenPair (Sym n)) := by exact_mod_cast unequal_count hm hn hlt
    linarith
  simp only [likelihood,hg,hc]
  ring

theorem diagonal_likelihood {n : ℕ} (hn : 5 ≤ n) :
    likelihood (gammaSubgroup n n)=4/3*likelihood (Sym n)^2-
      4*((Nat.card (Sym n ≃* Sym n):ℝ)/(Nat.card (Sym n):ℝ)^2)*likelihood (Sym n) := by
  have hc : (Nat.card (gammaSubgroup n n):ℝ)=Nat.card (Sym n)*Nat.card (Sym n)/2 := by
    have h : (Nat.card (gammaSubgroup n n):ℝ)*2=Nat.card (Sym n)*Nat.card (Sym n) := by
      exact_mod_cast gamma_card (n:=n) (by omega : 2 ≤ n)
    linarith
  have hg : (Nat.card (GenPair (gammaSubgroup n n)):ℝ)=
      (Nat.card (GenPair (Sym n)):ℝ)^2/3-Nat.card (Sym n ≃* Sym n)*Nat.card (GenPair (Sym n)) := by
    have h : 3*(Nat.card (GenPair (gammaSubgroup n n)):ℝ)+
        3*Nat.card (Sym n ≃* Sym n)*Nat.card (GenPair (Sym n))=(Nat.card (GenPair (Sym n)):ℝ)^2 := by
      exact_mod_cast diagonal_count hn
    linarith
  simp only [likelihood,hg,hc]
  ring

#print axioms Arxiv.«2605.12342».GeneratingPairs.gamma_card
#print axioms Arxiv.«2605.12342».GeneratingPairs.unequal_likelihood
#print axioms Arxiv.«2605.12342».GeneratingPairs.diagonal_likelihood

end Arxiv.«2605.12342».GeneratingPairs
