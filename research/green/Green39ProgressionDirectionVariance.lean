import Green39DirectionVacancyMoments

/-! # A finite mean-square bound for the fraction of directions with no long gap -/

open Finset Real Green39DirectionVacancyMoments Green39DirectionFrequency Green39ExceptionalWindowPairs
open Green39WeightedSubsetAverage Green39ForcedBernoulliSampling
open scoped Classical

namespace Green39ProgressionDirectionVariance

variable {p : ℕ} [Fact p.Prime]

theorem cost_nonneg (p m H L : ℕ) {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) :
    0≤cost p m H L s t := by
  have mono : t^m≤t^(m-H) := pow_le_pow_of_le_one tp (by linarith only [sp,norm]) (Nat.sub_le ..)
  have nn := sub_nonneg.mpr (mul_le_mul_of_nonneg_left mono sp)
  dsimp [cost];positivity

noncomputable def fraction (m : ℕ) (A : Finset (ZMod p)) : ℝ :=
  hits (directions p) (clear m) A/(directions p).card

def exceptionalBudget (m H : ℕ) := 1+(2*(2*m+1)^2)/H

theorem bound {m H : ℕ} (room : m<p) (Hp : 0<H) {s t : ℝ}
    (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t) :
    let g := law p m s t
    avg s t univ (fun A : Finset (ZMod p) => (fraction m A-g)^2) ≤
      cost p m H 2 s t + (exceptionalBudget m H:ℝ)/(directions p).card+2*g*cost p m 0 1 s t := by
  intro g
  let D := directions p
  let K := exceptionalBudget m H
  let u := cost p m 0 1 s t
  let v := cost p m H 2 s t
  let N : ℝ := D.card
  let bad' := fun d : ZMod p => insert d (bad d m H)
  have hp : p.Prime := Fact.out
  have pos : 0<N := by
    dsimp [N,D,directions]
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    exact_mod_cast (show 0<p-1 by have := hp.two_le;omega)
  have gp : 0≤g := (exp_pos _).le
  have first (d) (hd : d∈D) : g-u≤avg s t univ (fun A => Green39IndependentHitting.mark (clear m d A)) := by
    have h := (abs_le.mp (marginal norm sp tp room d (mem_erase.mp hd).1)).1
    linarith only [h]
  have small (d) (hd : d∈D) : (bad' d).card≤K := by
    have h := Green39ExceptionalWindowPairs.bound d (mem_erase.mp hd).1 m H
    have ub := (Nat.le_div_iff_mul_le Hp).mpr h
    have c := card_insert_le d (bad d m H)
    dsimp [bad',K,exceptionalBudget];omega
  have pairs (d) (hd : d∈D) (e) (he : e∈D) (good : e∉bad' d) :
      avg s t univ (fun A => Green39IndependentHitting.mark (clear m d A ∧ clear m e A))≤g^2+v := by
    have clean : e≠d ∧ e∉bad d m H := by simpa [bad'] using good
    have h := (abs_le.mp (joint norm sp tp room (mem_erase.mp hd).1 (mem_erase.mp he).1
      (Ne.symm clean.1) clean.2)).2
    linarith only [h]
  obtain ⟨lower,upper⟩ := moments D (clear m) bad' sp tp norm
    (add_nonneg (sq_nonneg g) (cost_nonneg p m H 2 norm sp tp)) K small first pairs
  have sec : avg s t univ (fun A => (hits D (clear m) A)^2)≤N^2*(g^2+(v+K/N)) := by
    refine upper.trans_eq ?_
    change N*(N*(g^2+v)+K)=_
    field_simp;ring
  have res := mse D (clear m) norm gp lower sec
  have normalized (A : Finset (ZMod p)) : (fraction m A-g)^2 =
      (1/N^2)*(hits D (clear m) A-N*g)^2+0*0 := by
    change (hits D (clear m) A/N-g)^2=_
    field_simp;ring
  simp_rw [normalized]
  rw [linear];simp only [zero_mul,add_zero]
  have h := mul_le_mul_of_nonneg_left res (show 0≤1/N^2 by positivity)
  change 1/N^2*_ ≤ _
  refine h.trans_eq ?_
  change 1/N^2*(N^2*(v+K/N+2*g*u))=v+K/N+2*g*u
  field_simp

#print axioms bound

end Green39ProgressionDirectionVariance
