import Erdos722NumericalConjugacySignature

/-! # The six nonnegative coordinates of an unmarked conjugacy class -/
namespace Erdos722.ConjugacyCensus
open Equiv Module Finset FourPoint ThreeColourRows SlopeCensus MotionNormalizer
noncomputable section

structure Parts where
  core : ℕ
  unused : ℕ
  minimum : ℕ
  middleGap : ℕ
  upperGap : ℕ
  relation : ℕ
  deriving DecidableEq

def weight (p : Parts) := p.core+p.unused+3*p.minimum+2*p.middleGap+p.upperGap+2*p.relation
abbrev Slice (d : ℕ) := {p : Parts // weight p=d}

def stamp (p : Parts) : Signature :=
  let a := p.core+p.relation+p.minimum
  (p.core,weight p-p.unused,![a,a+p.middleGap,a+p.middleGap+p.upperGap])

theorem stamp_injective {d : ℕ} : Function.Injective (fun p : Slice d => stamp p.1) := by
  rintro ⟨⟨k,t,u,v,w,h⟩,fit⟩ ⟨⟨K,T,U,V,W,H⟩,FIT⟩ same
  have ec := congrArg Prod.fst same
  have es := congrArg (fun p : Signature => p.2.1) same
  have e0 := congrArg (fun p : Signature => p.2.2 0) same
  have e1 := congrArg (fun p : Signature => p.2.2 1) same
  have e2 := congrArg (fun p : Signature => p.2.2 2) same
  dsimp [stamp,weight] at ec es e0 e1 e2 fit FIT
  apply Subtype.ext
  change Parts.mk k t u v w h=Parts.mk K T U V W H
  congr 1 <;> omega

private theorem sorted_identity (a b c : ℕ) (ab : a≤b) (bc : b≤c) : sorted ![a,b,c]=![a,b,c] := by
  have mono : Monotone (![a,b,c] : Fin 3 → ℕ) := by
    intro i j ij
    have ac := ab.trans bc
    fin_cases i <;> fin_cases j <;> simp_all
  rw [sorted,Tuple.sort_eq_refl_iff_monotone.mpr mono]
  rfl

theorem named_sorted (k h a b c : ℕ) (ab : a≤b) (bc : b≤c) :
    named k a b c h=(k,k+(a+b+c-h),![k+a,k+b,k+c]) := by
  rw [named,sorted_identity _ _ _ (by omega) (by omega)]

theorem named_permute (k h : ℕ) (f : Fin 3 → ℕ) (r : Colour) :
    named k (f (r 0)) (f (r 1)) (f (r 2)) h=named k (f 0) (f 1) (f 2) h := by
  have sum : f (r 0)+f (r 1)+f (r 2)=f 0+f 1+f 2 := by
    simpa only [Fin.sum_univ_three] using Equiv.sum_comp r f
  have tup (g : Fin 3 → ℕ) : (![k+g 0,k+g 1,k+g 2] : Fin 3 → ℕ)=fun i => k+g i := by
    funext i;fin_cases i <;> rfl
  rw [named,named,sum]
  apply congrArg (fun g : Fin 3 → ℕ => (k,k+(f 0+f 1+f 2-h),g))
  apply (sorted_iff _ _).mpr
  refine ⟨r,fun i => ?_⟩
  exact (congrFun (tup (f ∘ r)) i).trans (congrFun (tup f) (r i)).symm

theorem stamp_realized {d : ℕ} (p : Slice d) : ∃ z : Coordinates d,signature (allRows d z).1=stamp p.1 := by
  rcases p with ⟨⟨k,t,u,v,w,h⟩,fit⟩
  change k+t+3*u+2*v+w+2*h=d at fit
  let a := h+u
  let b := a+v
  let c := b+w
  obtain ⟨z,eq⟩ := realizes_key (d:=d) (k:=k) (a:=a) (b:=b) (c:=c) (h:=h)
    (by dsimp only [a,b,c];omega)
  refine ⟨z,?_⟩
  rw [signature_of_key z eq,named_sorted _ _ _ _ _ (by dsimp [b];omega) (by dsimp [c];omega)]
  dsimp [stamp,weight,a,b,c]
  congr 1
  apply Prod.ext
  · omega
  · funext i
    fin_cases i <;> dsimp <;> omega

theorem stamp_surjects {d : ℕ} (z : Coordinates d) : ∃ p : Slice d,stamp p.1=signature (allRows d z).1 := by
  obtain ⟨k,a,b,c,h,eq⟩ : ∃ k a b c h,key z=(k,a,b,c,h) := by
    rcases q : key z with ⟨k,a,b,c,h⟩
    exact ⟨_,_,_,_,_,rfl⟩
  have nz : multiplicity d (k,a,b,c,h)≠0 := by
    rw [←key_card]
    let : Nonempty {v : Coordinates d // key v=(k,a,b,c,h)} := ⟨⟨z,eq⟩⟩
    exact Nat.card_pos.ne'
  obtain ⟨hk,ha,hb,hc,hs⟩ := SlopeLimit.feasible nz
  let f : Fin 3 → ℕ := ![a,b,c]
  let r := Tuple.sort f
  let A := f (r 0)
  let B := f (r 1)
  let C := f (r 2)
  have ab : A≤B := Tuple.monotone_sort f (by decide : (0:Fin 3)≤1)
  have bc : B≤C := Tuple.monotone_sort f (by decide : (1:Fin 3)≤2)
  have sum : A+B+C=a+b+c := by
    change f (r 0)+f (r 1)+f (r 2)=f 0+f 1+f 2
    simpa only [Fin.sum_univ_three] using Equiv.sum_comp r f
  have lo : ∀ i,h≤f i := by intro i;fin_cases i <;> first | exact ha | exact hb | exact hc
  have ah : h≤A := lo _
  let p : Parts := ⟨k,d-k-(A+B+C-h),A-h,B-A,C-B,h⟩
  have fit : weight p=d := by dsimp only [weight,p];omega
  refine ⟨⟨p,fit⟩,?_⟩
  rw [signature_of_key z eq,←show named k (f 0) (f 1) (f 2) h=named k a b c h from rfl,
    ←named_permute k h f r,named_sorted _ _ _ _ _ ab bc]
  dsimp only [stamp]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rw [fit];dsimp [p];omega
  · funext i
    fin_cases i <;> dsimp [p] <;> omega

#print axioms stamp_injective
#print axioms stamp_realized
#print axioms stamp_surjects
end
end Erdos722.ConjugacyCensus
