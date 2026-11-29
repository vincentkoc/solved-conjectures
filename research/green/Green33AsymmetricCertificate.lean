import Green33AsymmetricCoreHoles
import Green33PolynomialReflection

/-! A finite certificate for every full two-basis without reflection symmetry. -/
namespace Green33AsymmetricGap
open Finset Green33PolynomialReflection Green33TranslateOverlap Green33ReflectionRigidity
open Green33BipartiteEnergy Green33Multiplicity Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- With k labels and group order q, g = k² − 2q measures the deficit in order. -/
def gap (A : Finset G) : ℝ := (A.card:ℝ)^2-2*Fintype.card G

/-- The finite certificate uses u unpaired labels at one center and the
maximum off-zero ordered difference multiplicity D. -/
structure Bounds (k g u D : ℝ) : Prop where
  budget : 0≤g+k
  positive : 1≤u
  labels : u≤k
  d_nonneg : 0≤D
  d_size : D≤k
  localized : D*(D-2)≤2*(g+u+2)
  core : 2*k*u≤g+(2*D+5)*u^2+2
  moment : (u+D)*(2*k-u-3)≤(u+2*D+1)*(g+u+2)
  reflected : u≤3+5*((g+k)/2+1)^((5:ℝ)/6)

private theorem full_balance (A : Finset G) (full : A+A=univ) :
    2*(sumExcess A:ℝ)=gap A+A.card := by
  have tc := tail_charge A
  have pairs : 2*(A.card+1).choose 2=A.card^2+A.card := by
    apply Nat.cast_injective (R:=ℝ);push_cast [Nat.cast_choose_two];ring
  have b : (A+A).card≤(A.card+1).choose 2 := by omega
  rw [sumExcess,Nat.cast_sub b,full,card_univ,Nat.cast_choose_two,Nat.cast_add_one,gap]
  ring

theorem finite_certificate (A : Finset G) (full : A+A=univ)
    (asym : ∀ c:G,reflectedPart A c≠A) :
    ∃ c:G,Bounds (A.card:ℝ) (gap A) (unpaired A c:ℝ) (maxDifference A:ℝ) := by
  have ne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with e|p
    · exfalso;apply asym 0;simp [e,reflectedPart]
    · exact p
  obtain ⟨c,cover⟩ := polynomial_reflection A ne
  let u := (unpaired A c:ℝ)
  let D := maxDifference A
  let k := (A.card:ℝ)
  let g := gap A
  have fullE : 2*(sumExcess A:ℝ)=g+k := full_balance A full
  have balance : u+(reps A c:ℝ)=k := by dsimp only [u,k]; exact_mod_cast missing_balance A c
  have one : 1≤u := by
    have missing : (A\reflectedPart A c).Nonempty := by
      rw [sdiff_nonempty]
      intro subset
      exact asym c (Subset.antisymm (filter_subset ..) subset)
    dsimp only [u,unpaired]
    exact_mod_cast card_pos.mpr missing
  have cap (t:G) (nt:t≠0) : diffReps A t≤D := le_sup (mem_erase.mpr ⟨nt,mem_univ _⟩)
  have dk : (D:ℝ)≤k := by
    have all t (_:t∈univ.erase (0:G)) : diffReps A t≤A.card := (finish_card A t).symm.le.trans (card_filter_le ..)
    dsimp only [D,k,maxDifference];exact_mod_cast Finset.sup_le all
  refine ⟨c,by rw [←fullE];positivity,one,by linarith [Nat.cast_nonneg (α:=ℝ) (reps A c)],Nat.cast_nonneg _,dk,?_,core_order A full c D cap,?_,?_⟩
  · change (D:ℝ)*(D-2)≤2*(g+u+2)
    rcases (univ.erase (0:G)).eq_empty_or_nonempty with e|p
    · have z : D=0 := by simp [D,maxDifference,e]
      have bound : 2*(Fintype.card G:ℝ)≤k^2+2 := by dsimp [k];exact_mod_cast order_bound A full
      rw [z,Nat.cast_zero,zero_mul]
      dsimp only [g,gap,k] at *
      linarith
    · obtain ⟨t,ht,eq⟩ := exists_mem_eq_sup _ p (diffReps A)
      change D=diffReps A t at eq
      rw [eq]
      exact localized_difference A full c (mem_erase.mp ht).1
  · have b := centered_cost A full c D cap
    let m := (reps A c:ℝ)
    change (u+D)*(moment k-moment m)≤u*(u+2*D+1)*((tail A:ℝ)-(reps A c-2:ℕ)) at b
    have waste : (tail A:ℝ)≤2*(sumExcess A:ℝ) := by exact_mod_cast tail_le_excess A
    have drop : m-2≤((reps A c-2:ℕ):ℝ) := by
      by_cases r : 2≤reps A c
      · rw [Nat.cast_sub r];rfl
      · have e : reps A c-2=0 := by omega
        have l : (reps A c:ℝ)≤2 := by exact_mod_cast (show reps A c≤2 by omega)
        rw [e,Nat.cast_zero];exact sub_nonpos.mpr l
    change u+m=k at balance
    have less : (tail A:ℝ)-(reps A c-2:ℕ)≤g+u+2 := by linarith
    have pay := mul_le_mul_of_nonneg_left less
      (show 0≤u*(u+2*D+1) by dsimp only [u];positivity)
    have fac : moment k-moment m=u*(2*k-u-3) := by dsimp only [moment];rw [←balance];ring
    rw [fac] at b
    change (u+D)*(2*k-u-3)≤(u+2*D+1)*(g+u+2)
    apply le_of_mul_le_mul_left (a:=u) ?_ (by linarith)
    nlinarith only [b,pay]
  · change u≤3+5*((g+k)/2+1)^((5:ℝ)/6)
    rw [←fullE]
    simpa [u,unpaired,full] using cover

#print axioms finite_certificate
end Green33AsymmetricGap
