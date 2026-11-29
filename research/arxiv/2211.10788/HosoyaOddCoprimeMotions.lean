import HosoyaOddDivisorActions
import Mathlib.Data.ZMod.QuotientRing

/-! Independence of affine root motions on coprime moduli. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Motion
open Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem reduce_trans {n d e : ℕ} (h : d∣n) (k : e∣d) (M : Motion n) :
    (M.reduce h).reduce k=M.reduce (k.trans h) := by
  let f := ZMod.castHom h (ZMod d)
  let g := ZMod.castHom k (ZMod e)
  have eq : g.comp f=ZMod.castHom (k.trans h) (ZMod e) := Subsingleton.elim _ _
  have val (i : ZMod n) := RingHom.congr_fun eq i
  exact ext (Units.ext (val _)) (val _) (val _)

variable {ι : Type*} [Fintype ι] (d : ι → ℕ) (cop : Pairwise (fun i j => (d i).Coprime (d j)))

private def crt : Motion (∏ i,d i) ≃ (∀ i,Motion (d i)) := by
  let E := ZMod.prodEquivPi d cop
  let U := (Units.mapEquiv E.toMulEquiv).trans MulEquiv.piUnits
  let H (i : ι) := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have comp (s : (ZMod (∏ i,d i))ˣ) (i : ι) : U s i=Units.map (ZMod.castHom (H i) (ZMod (d i))).toMonoidHom s := by
    apply Units.ext
    exact ZMod.prodEquivPi_apply d cop s.val i
  refine ⟨fun M i => M.reduce (H i),fun F =>
    ⟨U.symm (fun i => (F i).slope),E.symm (fun i => (F i).source),E.symm (fun i => (F i).target)⟩,?_,?_⟩
  · intro M
    apply ext
    · apply U.injective
      rw [U.apply_symm_apply]; exact funext fun i => (comp _ i).symm
    · apply E.injective
      rw [E.apply_symm_apply]; exact funext fun i => (ZMod.prodEquivPi_apply d cop _ i).symm
    · apply E.injective
      rw [E.apply_symm_apply]; exact funext fun i => (ZMod.prodEquivPi_apply d cop _ i).symm
  · intro F
    funext i
    refine ext ?_ ?_ ?_
    · exact (comp _ i).symm.trans (congrFun (U.apply_symm_apply (fun j => (F j).slope)) i)
    · exact (ZMod.prodEquivPi_apply d cop _ i).symm.trans (congrFun (E.apply_symm_apply (fun j => (F j).source)) i)
    · exact (ZMod.prodEquivPi_apply d cop _ i).symm.trans (congrFun (E.apply_symm_apply (fun j => (F j).target)) i)

include cop in
/-- Uniform affine averages of factored statistics multiply across any finite family of coprime moduli. -/
theorem coprime_product [∀ i, NeZero (d i)] [NeZero (∏ i,d i)] (w : ∀ i,Motion (d i) → ℝ) :
    uniform (Motion (∏ i,d i)) (fun M => ∏ i,w i (M.reduce (dvd_prod_of_mem d (mem_univ i))))=
      ∏ i,uniform (Motion (d i)) (w i) := by
  let E := crt d cop
  let W := fun F : ∀ i,Motion (d i) => ∏ i,w i (F i)
  change (∑ M,W (E M))/(Fintype.card (Motion (∏ i,d i)):ℝ)=
    ∏ i,(∑ g,w i g)/(Fintype.card (Motion (d i)):ℝ)
  rw [Equiv.sum_comp,Fintype.card_congr E,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]
  congr 1
  exact (Fintype.prod_sum _).symm

#print axioms reduce_trans
#print axioms coprime_product
end
end Arxiv.«2211.10788».OddHosoyaAction.Motion
