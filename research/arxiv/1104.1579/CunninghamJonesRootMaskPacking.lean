import CunninghamJonesDyadicRootMasks

/-! Count reducible specializations in a fixed degree using their dyadic root partition and parameter band. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical

noncomputable def exceptional (j T : ℕ) := (range (T+1)).filter (fun t => bad t j)

private def width (j : ℕ) := 4*(j+1)
private def box (j t : ℕ) := width j*t/2^(Nat.log 2 t)
private noncomputable def labelAt (j e t : ℕ) : ℕ×Finset Dyadic :=
  if h : Nonempty (FactorPair t j) then
    ((Classical.choice h).left.natDegree,(Classical.choice h).mask e) else (0,∅)

private theorem box_lt (j t : ℕ) : box j t<2*width j := by
  unfold box
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  have bound := Nat.lt_pow_succ_log_self (by decide : 1<2) t
  rw [pow_succ] at bound
  have scaled := Nat.mul_lt_mul_of_pos_left bound (by unfold width;omega : 0<width j)
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using scaled

private theorem gap_in_box {j t u : ℕ} (tp : 0<t) (lt : t<u) (band : Nat.log 2 t=Nat.log 2 u)
    (eq : box j t=box j u) : width j*(u-t)<t := by
  let b := 2^(Nat.log 2 t)
  have bp : 0<b := Nat.two_pow_pos _
  have bt : b≤t := Nat.pow_log_le_self 2 tp.ne'
  unfold box at eq
  rw [← band] at eq
  change width j*t/b=width j*u/b at eq
  have divlt : width j*u/b<width j*t/b+1 := by omega
  have top := (Nat.div_lt_iff_lt_mul bp).mp divlt
  have low := Nat.div_mul_le_self (width j*t) b
  rw [Nat.add_mul,one_mul] at top
  have sum : width j*u=width j*t+width j*(u-t) := by rw [← Nat.mul_add];congr 1;omega
  omega

theorem mask_family_count {j e : ℕ} (hj : 0<j) (good : ¬(2:ℤ)^e∣limitDiscriminant j) (T : ℕ)
    (family : Finset (Finset Dyadic)) (covers : ∀ t (p : FactorPair t j),p.mask e∈family) :
    (exceptional j T).card ≤ initial j e+(Nat.log 2 T+1)*(8*(j+1))*(j+2)*family.card := by
  let cut := initial j e
  let late := (exceptional j T).filter (cut≤·)
  let key (t : ℕ) := ((Nat.log 2 t,box j t),labelAt j e t)
  let target := ((range (Nat.log 2 T+1)) ×ˢ range (2*width j)) ×ˢ
    (range (j+2) ×ˢ family)
  have mem {t : ℕ} (h : t∈late) : (t≤T ∧ bad t j) ∧ cut≤t := by
    simpa only [late,exceptional,mem_filter,mem_range,Nat.lt_succ_iff] using h
  have maps : Set.MapsTo key ↑late ↑target := by
    intro t ht
    refine mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (b:=2) (mem ht).1.1)),mem_range.mpr (box_lt j t)⟩,?_⟩
    have hp := has_pair hj (mem ht).1.2
    change labelAt j e t∈_
    rw [labelAt,dif_pos hp]
    let p := Classical.choice hp
    have size := p.total_degree
    rw [p.left_monic.natDegree_mul p.right_monic] at size
    exact mem_product.mpr ⟨mem_range.mpr (show p.left.natDegree < j+2 by omega),
      covers t p⟩
  have exclude {t u : ℕ} (ht : t∈late) (hu : u∈late) (lt : t<u) (same : key t=key u) : False := by
    obtain ⟨⟨_,a⟩,early⟩ := mem ht
    obtain ⟨⟨_,b⟩,_⟩ := mem hu
    have band := congrArg (fun p => p.1.1) same
    have beq := congrArg (fun p => p.1.2) same
    have label := congrArg Prod.snd same
    change labelAt j e t=labelAt j e u at label
    rw [labelAt,dif_pos (has_pair hj a),labelAt,dif_pos (has_pair hj b)] at label
    exact distinct_masks hj a b _ _ good lt early (gap_in_box (by have := a.1;omega) lt band beq)
      (congrArg Prod.fst label) (congrArg Prod.snd label)
  have inject : (↑late:Set ℕ).InjOn key := by
    intro t ht u hu same
    rcases lt_trichotomy t u with h|h|h
    · exact (exclude ht hu h same).elim
    · exact h
    · exact (exclude hu ht h same.symm).elim
  have lateBound := card_le_card_of_injOn key maps inject
  have union : exceptional j T⊆range cut∪late := by
    intro t h
    by_cases low : t<cut
    · exact mem_union_left _ (mem_range.mpr low)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have count := (card_le_card union).trans (card_union_le ..)
  rw [card_range] at count
  have tar : target.card=(Nat.log 2 T+1)*(8*(j+1))*(j+2)*family.card := by
    simp only [target,card_product,card_range,width]
    ring
  exact count.trans (Nat.add_le_add_left (lateBound.trans_eq tar) cut)

theorem root_mask_count {j e : ℕ} (hj : 0<j) (good : ¬(2:ℤ)^e∣limitDiscriminant j) (T : ℕ) :
    (exceptional j T).card ≤ initial j e+(Nat.log 2 T+1)*(8*(j+1))*(j+2)*2^(j+1) := by
  have h := mask_family_count hj good T (model j).roots.toFinset.powerset
    (fun _ p => mem_powerset.mpr (filter_subset ..))
  have card : (model j).roots.toFinset.card≤j+1 := by
    apply le_trans (Multiset.toFinset_card_le ..)
    exact Polynomial.card_roots' _ |>.trans (model_shape hj).1.le
  rw [card_powerset] at h
  exact h.trans (by gcongr; decide)

#print axioms mask_family_count
#print axioms root_mask_count
end CunninghamChain.JonesFactorCounting
