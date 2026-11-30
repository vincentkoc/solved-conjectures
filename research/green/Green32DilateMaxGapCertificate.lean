import Green32GreedyGapDirections
import Green32DisjointArcTiling
import Green32WindowSliceVariance

/-! # An exact-size certificate for a gap in some prescribed direction -/

namespace Green32DilateMaxGapCertificate

open Finset Green32ShortRatioCatalogue Green32DilateGapArcs Green32DisjointArcTiling
open Green32GreedyGapDirections Green32WindowSliceVariance
open scoped Classical Pointwise

variable {p : ℕ} [Fact p.Prime]

noncomputable def event (I : Finset (ZMod p)) (L : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ d∈I,∃ a : ZMod p,Disjoint A (arc d a L)

noncomputable def successes (I : Finset (ZMod p)) (L k : ℕ) :=
  ((univ : Finset (ZMod p)).powersetCard k).filter (event I L)

noncomputable def chance (I : Finset (ZMod p)) (L k : ℕ) : ℝ :=
  (successes I L k).card/(p.choose k : ℝ)

noncomputable def test (L : ℕ) (v : ZMod p × ℕ) := tile v.1 L L v.2

theorem good_tests (I : Finset (ZMod p)) (nz : ∀ d∈I,d≠0) {L D s : ℕ}
    (small : 2*s^2 < p) (cut : D<p) :
    ∃ J⊆I,I.card ≤ J.card*((2*D+1)^2+1) ∧
      ∀ x∈J ×ˢ range (p/L),∀ y∈J ×ˢ range (p/L),x≠y →
        (test L x ∩ test L y).card ≤ (L/(s+1)+1)^2*(s/(D+1)+1) := by
  obtain ⟨J,sub,degree,ok⟩ := directions I D nz
  refine ⟨J,sub,degree,?_⟩
  rintro ⟨d,i⟩ hx ⟨e,j⟩ hy ne
  obtain ⟨hd,hi⟩ := mem_product.mp hx
  obtain ⟨he,hj⟩ := mem_product.mp hy
  have dn := nz d (sub hd)
  have en := nz e (sub he)
  by_cases eq : d=e
  · subst e
    have ij : i≠j := fun ij => ne (by rw [ij])
    have dis := Green32DisjointArcTiling.disjoint d dn (mem_range.mp hi) (mem_range.mp hj) ij
    simp [test,disjoint_iff_inter_eq_empty.mp dis]
  · rcases ok d hd e he eq with rev|fwd
    · rw [inter_comm];exact Green32DilateGapArcs.overlap _ _ _ _ dn small cut rev
    · exact Green32DilateGapArcs.overlap _ _ _ _ en small cut fwd

theorem subset {I J : Finset (ZMod p)} (sub : J⊆I) (L k : ℕ) :
    hit univ k (J ×ˢ range (p/L)) (test L) ⊆ successes I L k := by
  intro A h
  obtain ⟨⟨d,i⟩,di,avo⟩ := mem_biUnion.mp h
  obtain ⟨ss,sz,dis⟩ := (membership ..).mp avo
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ss,sz⟩,d,sub (mem_product.mp di).1,_,dis⟩

theorem lower (I : Finset (ZMod p)) (nz : ∀ d∈I,d≠0) (exists_dir : I.Nonempty)
    {L k D s : ℕ} (lp : 0<L) (room : L+k≤p) (small : 2*s^2<p) (cut : D<p) :
    let H := (L/(s+1)+1)^2*(s/(D+1)+1)
    let q : ℝ := ((p-L).choose k : ℝ)/(p.choose k)
    let z : ℝ := ((p-(2*L-H)).choose k : ℝ)/(p.choose k)
    1 ≤ chance I L k*(((2*D+1)^2+1:ℕ)/(I.card*(p/L:ℕ)*q) + z/q^2) := by
  intro H q z
  obtain ⟨J,sub,degree,ok⟩ := good_tests I nz small cut (L := L)
  let T := J ×ˢ range (p/L)
  have jp : 0<J.card := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_mul] at degree
    exact (not_le_of_gt (card_pos.mpr exists_dir)) degree
  have bn : 0<p/L := Nat.div_pos (by omega) lp
  have ts : T.card = J.card*(p/L) := by simp [T]
  have tn : T.Nonempty := card_pos.mp (ts ▸ Nat.mul_pos jp bn)
  have un : (univ : Finset (ZMod p)).card=p := by simp
  have len (i : ZMod p × ℕ) (hi : i∈T) : (test L i).card=L :=
    size _ _ (nz _ (sub (mem_product.mp hi).1)) (by omega)
  have base := relative (univ : Finset (ZMod p)) k T (test L)
    (H := H) (by simpa only [un] using room) tn (fun _ _ => subset_univ _) len ok
  simp only [un] at base
  have mon : proportion univ k T (test L) ≤ chance I L k := by
    unfold proportion chance
    rw [un]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (subset sub L k))) (by positivity)
  have qp : 0<q := div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have zp : 0≤z := by dsimp [z];positivity
  have tp : 0<(T.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr tn)
  have bp : 0<((p/L:ℕ):ℝ) := Nat.cast_pos.mpr bn
  have ip : 0<(I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr exists_dir)
  have rate : 1/((T.card:ℝ)*q) ≤ (((2*D+1)^2+1:ℕ):ℝ)/(I.card*((p/L:ℕ):ℝ)*q) := by
    apply (div_le_div_iff₀ (mul_pos tp qp) (mul_pos (mul_pos ip bp) qp)).mpr
    have d : (I.card:ℝ) ≤ (J.card:ℝ)*(((2*D+1)^2+1:ℕ):ℝ) := by exact_mod_cast degree
    rw [ts,Nat.cast_mul];nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d bp.le) qp.le]
  change 1 ≤ proportion univ k T (test L)*(1/((T.card:ℝ)*q)+z/q^2) at base
  apply base.trans
  exact mul_le_mul mon (add_le_add rate (le_refl (z/q^2))) (by positivity) (by unfold chance;positivity)

end Green32DilateMaxGapCertificate

#print axioms Green32DilateMaxGapCertificate.lower
