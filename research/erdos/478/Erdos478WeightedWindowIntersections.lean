import Erdos478MatchedAnchorDivisors

/-! # Every pair of distinct common residues supplies its own weighted certificate -/
namespace Erdos478.AnchorQuotients.Anchor
open Finset
open scoped Classical
noncomputable section
variable {ℓ v p : ℕ}

def indexOf (a : Anchor ℓ v p) (h : ℕ) (c x : ZMod p) : ℕ :=
  if m : x∈a.scaled h c then (mem_scaled.mp m).choose else 0

theorem indexOf_spec {a : Anchor ℓ v p} {h : ℕ} {c x : ZMod p} (m : x∈a.scaled h c) :
    a.indexOf h c x≤h ∧ c*(a.s+a.indexOf h c x).factorial=x := by
  simpa only [indexOf,dif_pos m] using (mem_scaled.mp m).choose_spec

/-- Works simultaneously for subwindows of unequal spans, arbitrary nonzero rescalings
and repeated anchors with different rescalings. -/
theorem intersection_charge [hp : Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v)
    (a b : Anchor ℓ v p) {Q H h k : ℕ} (qa : a.q≤Q) (qb : b.q≤Q) (ha : h≤H) (hb : k≤H)
    (va : a.s+h<p) (vb : b.s+k<p) {c e : ZMod p} (hc : c≠0) (apart : a≠b ∨ c≠e) :
    let m := (a.scaled h c ∩ b.scaled k e).card
    (m*(m-1):ℕ)≤((max h k:ℕ):ℝ)^2*weightedScore 1 0 p Q H := by
  let U := a.scaled h c ∩ b.scaled k e
  let i := a.indexOf h c
  let j := b.indexOf k e
  have l (x) (m : x∈U) : i x≤h ∧ c*(a.s+i x).factorial=x := indexOf_spec (mem_inter.mp m).1
  have r (x) (m : x∈U) : j x≤k ∧ e*(b.s+j x).factorial=x := indexOf_spec (mem_inter.mp m).2
  have diff (x y) (mx : x∈U) (my : y∈U) (ne : x≠y) : i x≠i y :=
    fun eq => ne ((l x mx).2.symm.trans (eq ▸ (l y my).2))
  let f (z : ZMod p × ZMod p) := ((a.ordered (i z.1) (i z.2)).forget,(b.ordered (j z.1) (j z.2)).forget)
  have idx : Set.InjOn f (U.offDiag : Set (ZMod p × ZMod p)) := by
    rintro ⟨x,y⟩ z ⟨x',y'⟩ z' eq
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp z
    obtain ⟨mx',my',ne'⟩ := mem_offDiag.mp z'
    have left := Label.forget_injective (congrArg Prod.fst eq)
    obtain ⟨_,ex,ey⟩ := ordered_recover (diff _ _ mx my ne) (diff _ _ mx' my' ne') left
    exact Prod.ext ((l x mx).2.symm.trans (ex ▸ (l x' mx').2)) ((l y my).2.symm.trans (ey ▸ (l y' my').2))
  have cert := charge_distinct (p:=p) (Q:=Q) (H:=H) (h:=max h k) U.offDiag f hp.out idx
  have bound : (U.offDiag.card:ℝ)≤((max h k:ℕ):ℝ)^2*weightedScore 1 0 p Q H := by
    apply cert
    · rintro ⟨x,y⟩ mz
      obtain ⟨mx,my,ne⟩ := mem_offDiag.mp mz
      obtain ⟨ix,ixv⟩ := l x mx
      obtain ⟨iy,_⟩ := l y my
      obtain ⟨jx,jxv⟩ := r x mx
      obtain ⟨jy,_⟩ := r y my
      exact mem_pairs.mpr ⟨(Label.forget_fits ..).mpr (a.ordered_fits qa (ix.trans ha) (iy.trans ha)),
        (Label.forget_fits ..).mpr (b.ordered_fits qb (jx.trans hb) (jy.trans hb)),
        matched_distinct prime hv (diff x y mx my ne) (by change a.s+i x<p; omega) (ixv.trans jxv.symm)
          (apart.imp_right Or.inl)⟩
    · rintro ⟨x,y⟩ mz
      obtain ⟨mx,my,_⟩ := mem_offDiag.mp mz
      obtain ⟨ix,ixv⟩ := l x mx
      obtain ⟨iy,iyv⟩ := l y my
      obtain ⟨jx,jxv⟩ := r x mx
      obtain ⟨jy,jyv⟩ := r y my
      exact matched_divisor hc (by change a.s+i x<p; omega) (by change a.s+i y<p; omega)
        (by change b.s+j x<p; omega) (by change b.s+j y<p; omega) (ixv.trans jxv.symm) (iyv.trans jyv.symm)
    · rintro ⟨x,y⟩ mz
      obtain ⟨mx,my,_⟩ := mem_offDiag.mp mz
      exact max_le ((Label.forget_span _).le.trans ((a.ordered_span (l x mx).1 (l y my).1).trans (le_max_left ..)))
        ((Label.forget_span _).le.trans ((b.ordered_span (r x mx).1 (r y my).1).trans (le_max_right ..)))
  simpa only [offDiag_card,Nat.mul_sub_one] using bound

#print axioms intersection_charge
end
end Erdos478.AnchorQuotients.Anchor
