import Green39RegularWindowAbsence
import Green39SparseExpansionCatalogue

/-! # A finite bound for all thin expansions of a translate cover -/

open Finset Real Green39PackedOffsetShadows Green39ThinExpansionHoles Green39RegularWindowAbsence
open Green39SparseExpansionCatalogue Green39IndependentSliceProbability Green39ProgressionErosion
open scoped Classical Pointwise

namespace Green39BudgetExpansionBarrier

def direction {p : ℕ} [NeZero p] (d : ZMod p) (k m b : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ T : Finset (ZMod p), T.card ≤ b ∧ A+T=univ ∧ (T+interval d k).card ≤ m

def wins {p : ℕ} [NeZero p] (k m b : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∃ d : ZMod p, d≠0 ∧ direction d k m b A

theorem one {p k m l r B : ℕ} [Fact p.Prime] {d : ZMod p} (nz : d≠0)
    (kp : 2 ≤ k) (rp : 0<r) (fit : k ≤ p) (ml : m ≤ l) (lp : 0<l) (space : l ≤ p)
    {s t η : ℝ} (sp : 0<s) (tp : 0<t) (norm : s+t=1) (mean : (p:ℝ)*s=k)
    (mass : η  ≤  ((l-2*r*B*(2*k)).choose r:ℝ)*s^r*t^(l-r)) :
    chance (direction d k m (B*k)) k  ≤
      ((m/(k-1)+1)*(2*p^(2*(m/(k-1))))*((p+1)*p^(r*B)):ℕ)*
        (((p:ℝ)+1)*exp (-η*((p:ℝ)/l))) := by
  let D := -interval d k
  let Q := (shapes d k m) ×ˢ masks p (r*B)
  let P := fun z : Finset (ZMod p) × Finset (ZMod p) => survives z.1 (shadow z.2 D) r
  have ds : D.card=k := (card_neg _).trans (Green39SparseExpansionCatalogue.length nz fit)
  have ge : 0<k := by omega
  have into := Green39TypicalDifferenceSet.chance_mono (P:=direction d k m (B*k))
    (Q:=fun A => ∃ z∈Q,P z A) k (by
      rintro A ⟨T,tiny,full,thin⟩
      have nt : T.Nonempty := by
        by_contra! no
        rw [no,add_empty] at full
        exact univ_nonempty.ne_empty full.symm
      obtain ⟨C,q,valid⟩ := all_windows A T D rp (ds ▸ ge) full
      have cc : C.card ≤ r*B := by
        rw [ds] at q
        apply (Nat.mul_le_mul_right_iff ge).mp
        exact q.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left r tiny)
      have eq : T-D=T+interval d k := by simp [D,sub_eq_add_neg]
      rw [eq] at valid
      exact ⟨(T+interval d k,C),mem_product.mpr ⟨shape_mem d T kp nt thin,mask_mem C cc⟩,valid⟩)
  let cap := ((p:ℝ)+1)*exp (-η*((p:ℝ)/l))
  have per (z) (hz : z∈Q) : chance (P z) k  ≤  cap := by
    obtain ⟨hs,hm⟩ := mem_product.mp hz
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hs
    have small := (mem_filter.mp hh).2.1
    obtain ⟨j,hj,mj⟩ := mem_biUnion.mp hm
    have cc : z.2.card ≤ r*B := (mem_powersetCard.mp mj).2 ▸
      (Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_right ..)
    have cost : (shadow z.2 D).card  ≤  2*r*B*(2*k) := by
      refine (size_shadow ..).trans ((Nat.mul_le_mul cc (difference d k)).trans ?_)
      gcongr
      omega
    simpa only [ZMod.card] using (bound (G:=ZMod p) z.1 (shadow z.2 D) (small.trans ml)
      (by simpa only [ZMod.card] using space) lp cost sp tp norm (by simpa only [ZMod.card] using mean)
      (by simpa only [ZMod.card] using fit) mass)
  have total := sum_le_sum (s:=Q) (fun z hz => per z hz)
  simp only [sum_const,nsmul_eq_mul] at total
  have count : Q.card ≤ (m/(k-1)+1)*(2*p^(2*(m/(k-1))))*((p+1)*p^(r*B)) := by
    rw [show Q.card=(shapes d k m).card*(masks p (r*B)).card from card_product ..]
    exact Nat.mul_le_mul (shape_count nz k m) (mask_count _)
  exact ((into.trans (Green39CatalogueTails.chance_catalogue Q P k)).trans total).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by dsimp [cap];positivity))

theorem finite {p k m l r B : ℕ} [Fact p.Prime]
    (kp : 2 ≤ k) (rp : 0<r) (fit : k ≤ p) (ml : m ≤ l) (lp : 0<l) (space : l ≤ p)
    {s t η : ℝ} (sp : 0<s) (tp : 0<t) (norm : s+t=1) (mean : (p:ℝ)*s=k)
    (mass : η  ≤  ((l-2*r*B*(2*k)).choose r:ℝ)*s^r*t^(l-r)) :
    chance (wins (p:=p) k m (B*k)) k  ≤
      (p:ℝ)*(((m/(k-1)+1)*(2*p^(2*(m/(k-1))))*((p+1)*p^(r*B)):ℕ)*
        (((p:ℝ)+1)*exp (-η*((p:ℝ)/l)))) := by
  let S := (univ : Finset (ZMod p)).erase 0
  have into := Green39TypicalDifferenceSet.chance_mono (P:=wins (p:=p) k m (B*k))
    (Q:=fun A => ∃ d∈S,direction d k m (B*k) A) k (by
      rintro A ⟨d,ne,ok⟩
      exact ⟨d,mem_erase.mpr ⟨ne,mem_univ _⟩,ok⟩)
  have sum := sum_le_sum (s:=S) (fun d hd => one (B:=B) (mem_erase.mp hd).1 kp rp fit ml lp space sp tp norm mean mass)
  simp only [sum_const,nsmul_eq_mul] at sum
  have sz : S.card ≤ p := by simpa only [ZMod.card] using card_le_univ S
  exact ((into.trans (Green39CatalogueTails.chance_catalogue S _ k)).trans sum).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by positivity))

#print axioms one
#print axioms finite

end Green39BudgetExpansionBarrier
