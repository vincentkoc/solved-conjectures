import Green33RuzsaCriticalOutsiders
import Green33RuzsaFullCarrier

/-! With sublinear many outside labels, density-one coverage is equivalent to
keeping both reflected Ruzsa layers up to sublinear deletion. -/
namespace Green33RuzsaRows
open Finset Filter
open scoped Pointwise Topology

private theorem deficit {p : ℕ} [Fact p.Prime] (large : 256≤p)
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : G ≃+ Space (ZMod p)) (b t : G) (A : Finset G) :
    let C := carrierAt e b t
    let u := (A\C).card
    let d := (C\A).card
    let h := (univ\(A+A)).card
    d*p≤(44+320*p.sqrt)*p+8*h+16*u*p+4*u^2+4*u := by
  let C := carrierAt e b t
  have mass := transported_rigidity large e b t A
  dsimp only at mass ⊢
  have cap : C.card≤2*p := (carrierAt_size e b t).1.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have ac := card_sdiff_add_card_inter A C
  have ca := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at ca
  have fit : (C\A).card+A.card≤2*p+(A\C).card := by omega
  have sz : A.card≤2*p+(A\C).card := by omega
  change (C\A).card*p≤(44+320*p.sqrt)*p+8*(univ\(A+A)).card+
    16*(A\C).card*p+4*(A\C).card^2+4*(A\C).card
  change (2*p+(A\C).card)*p+4*(A\C).card^2≤_ at mass
  nlinarith only [mass,Nat.mul_le_mul_right p fit,Nat.mul_le_mul_left (8*(A\C).card) sz]

private theorem divide_deficit {d p s h u : ℕ} (hp : 0<p)
    (bound : d*p≤(44+320*s)*p+8*h+16*u*p+4*u^2+4*u) :
    (d:ℝ)/p≤(44+320*(s:ℝ))/(p:ℝ)+8*((h:ℝ)/(p:ℝ)^2)+16*((u:ℝ)/p)+4*((u:ℝ)/p)^2+4*((u:ℝ)/p)/p := by
  have nz : (p:ℝ)≠0 := by positivity
  apply (mul_le_mul_iff_left₀ (by positivity : 0<(p:ℝ)^2)).mp
  calc (d:ℝ)/p*p^2=(d:ℝ)*p := by field_simp
       _ ≤ (44+320*(s:ℝ))*p+8*h+16*(u:ℝ)*p+4*(u:ℝ)^2+4*u := by exact_mod_cast bound
       _ = _ := by field_simp

/-- Arbitrary repairs of size o(p) cannot compensate for a positive fraction of
deleted carrier labels. Keeping both layers up to o(p) deletions is sufficient. -/
theorem coverage_iff_deletions {p : ℕ→ℕ} [∀ i,Fact (p i).Prime] (grow : Tendsto p atTop atTop)
    (e : ∀ i,ZMod (order (p i)) ≃+ Space (ZMod (p i)))
    (b t : ∀ i,ZMod (order (p i))) (A : ∀ i,Finset (ZMod (order (p i))))
    (outside : Tendsto (fun i => ((A i\carrierAt (e i) (b i) (t i)).card:ℝ)/(p i:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((order (p i):ℕ):ℝ)) atTop (𝓝 0) ↔
      Tendsto (fun i => ((carrierAt (e i) (b i) (t i)\A i).card:ℝ)/(p i:ℝ)) atTop (𝓝 0) := by
  let H (i : ℕ) := (univ\(A i+A i)).card
  let D (i : ℕ) := (carrierAt (e i) (b i) (t i)\A i).card
  have big : Tendsto (fun i => (p i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have pp i := (Fact.out : (p i).Prime).pos
  have rat := order_ratio grow
  have pos (i) : ((order (p i):ℕ):ℝ)≠0 := by positivity
  constructor
  · intro cover
    have h := cover.mul rat
    simp only [div_mul_div_cancel₀ (pos _),mul_one] at h
    have small := (((((error_limit grow).add (h.const_mul 8)).add (outside.const_mul 16)).add
      ((outside.pow 2).const_mul 4)).add ((outside.const_mul 4).div_atTop big))
    simp only [mul_zero,zero_pow (by decide : 2≠0),add_zero] at small
    apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ small
    filter_upwards [tendsto_atTop.mp grow 256] with i large
    exact divide_deficit (pp i) (deficit large (e i) (b i) (t i) (A i))
  · intro kept
    have inv : Tendsto (fun i => 2/(p i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
    have small := inv.add (kept.const_mul 2)
    simp only [mul_zero,add_zero] at small
    have cover : Tendsto (fun i => (H i:ℝ)/(p i:ℝ)^2) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ small
      apply Eventually.of_forall; intro i
      have bnd := carrier_deletion_upper (e i) (b i) (t i) (A i)
      have bnd' : H i≤2*p i*(1+D i) := bnd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
      have hh : (H i:ℝ)≤2*(p i:ℝ)*(1+(D i:ℝ)) := by exact_mod_cast bnd'
      have ip := pp i
      change (H i:ℝ)/(p i:ℝ)^2 ≤ 2/(p i:ℝ)+2*((D i:ℝ)/(p i:ℝ))
      apply (div_le_iff₀ (by positivity)).mpr
      calc _ ≤ _ := hh
           _ = _ := by field_simp
    have result := cover.div rat one_ne_zero
    have nz (i) : (p i:ℝ)^2≠0 := by have := pp i;positivity
    rw [zero_div] at result
    exact result.congr fun i => div_div_div_cancel_right₀ (nz i) _ _

/-- At most o(p) labels outside the two layers and density-one coverage force
the larger size coefficient two, uniformly over all reflection centers. -/
theorem sparse_repairs_size {p : ℕ→ℕ} [∀ i,Fact (p i).Prime] (grow : Tendsto p atTop atTop)
    (e : ∀ i,ZMod (order (p i)) ≃+ Space (ZMod (p i)))
    (b t : ∀ i,ZMod (order (p i))) (A : ∀ i,Finset (ZMod (order (p i))))
    (outside : Tendsto (fun i => ((A i\carrierAt (e i) (b i) (t i)).card:ℝ)/(p i:ℝ)) atTop (𝓝 0))
    (cover : Tendsto (fun i => ((univ\(A i+A i)).card:ℝ)/((order (p i):ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt ((order (p i):ℕ):ℝ)) atTop (𝓝 2) := by
  let C (i : ℕ) := carrierAt (e i) (b i) (t i)
  have kept := (coverage_iff_deletions grow e b t A outside).mp cover
  have big : Tendsto (fun i => (p i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have inv : Tendsto (fun i => 4/(p i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop big
  have lp := ((tendsto_const_nhds (x:=(2:ℝ))).sub inv).sub kept
  have up := (tendsto_const_nhds (x:=(2:ℝ))).add outside
  simp only [sub_zero,add_zero] at lp up
  have ratios (i : ℕ) : 2-4/(p i:ℝ)-((C i\A i).card:ℝ)/(p i:ℝ)≤((A i).card:ℝ)/(p i:ℝ) ∧
      ((A i).card:ℝ)/(p i:ℝ)≤2+((A i\C i).card:ℝ)/(p i:ℝ) := by
    have ip := (Fact.out : (p i).Prime).pos
    obtain ⟨cs,cl⟩ := carrierAt_size (e i) (b i) (t i)
    change (C i).card≤_ at cs
    change _≤(C i).card+2 at cl
    have ac := card_sdiff_add_card_inter (A i) (C i)
    have ca := card_sdiff_add_card_inter (C i) (A i)
    rw [inter_comm (C i)] at ca
    have left : 2*p i≤(A i).card+(C i\A i).card+4 := by omega
    have right : (A i).card≤2*p i+(A i\C i).card := by omega
    constructor
    · rw [le_div_iff₀ (by positivity)]
      field_simp
      have h : 2*(p i:ℝ)≤((A i).card:ℝ)+(C i\A i).card+4 := by exact_mod_cast left
      linarith
    · rw [div_le_iff₀ (by positivity)]
      field_simp
      exact_mod_cast right
  have card : Tendsto (fun i => ((A i).card:ℝ)/(p i:ℝ)) atTop (𝓝 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le lp up (fun i => (ratios i).1) (fun i => (ratios i).2)
  have root (i) : Real.sqrt (((order (p i):ℕ):ℝ)/(p i:ℝ)^2)=Real.sqrt ((order (p i):ℕ):ℝ)/(p i:ℝ) := by
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  have den := (order_ratio grow).sqrt
  simp only [root,Real.sqrt_one] at den
  have nz (i) : (p i:ℝ)≠0 := by have := (Fact.out : (p i).Prime).pos;positivity
  have lim := card.div den one_ne_zero
  rw [div_one] at lim
  exact lim.congr fun i => div_div_div_cancel_right₀ (nz i) _ _

#print axioms sparse_repairs_size
#print axioms coverage_iff_deletions
end Green33RuzsaRows
