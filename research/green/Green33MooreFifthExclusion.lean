import Green33MooreLeeCongruences

/-! The dimension-five singular case follows from the exact mass and
the multiplier obstruction without a classification of small groups. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem fifth_exclusion (D : Finset G) (m : ℕ) (big : 3 ≤ m) (card : D.card=2*m+1)
    (p5 : m%5=0) (st : reflectedPart D 0=D) (prof : exact D)
    (two : Function.Bijective (twice:G→G)) (size : 2*Fintype.card G=D.card^2+1) : False := by
  by_cases large : 20≤D.card
  · exact singular_fifth_excluded D st large size (by omega) two prof
  have m5 : m=5 := by omega
  subst m
  have k : D.card=11 := by omega
  have q : Fintype.card G=61 := by rw [k] at size;omega
  let g := slopeCount D fourfold
  let b (z:G) := (D.filter (fun x=>5 • x=z)).card
  let φ := (doubling G).comp (doubling G)
  have cop : (Nat.card G).Coprime 5 := by rw [Nat.card_eq_fintype_card,q];decide
  have inj := cop.nsmul_right_bijective (G:=G) |>.1
  have three : (Nat.card G).Coprime 3 := by rw [Nat.card_eq_fintype_card,q];decide
  have one (z:G) : b z≤1 := card_le_one.mpr fun _ ha _ hb => inj ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have bm : (∑ z,b z)=11 := by rw [←k];simpa [b] using sum_card_fiberwise_eq_card_filter D univ (fun x:G=>(5:ℕ) • x)
  have gm : (∑ z,g z)=121 := by
    have M:=labeled_mass D D φ
    change (∑ z,g z)=D.card*D.card at M
    simpa [k] using M
  have law (z:G) : (g z+b z)%5=2 := by
    have e:=fifth_law D 5 card prof two size z
    change ((g z:ℤ)+b z)%5=residue 5 (dilated D z) (bit D z) at e
    have c : residue 5 (dilated D z) (bit D z)=2 := by unfold residue;omega
    rw [c] at e;exact_mod_cast e
  have cap (z:G) : g z≤11 := by dsimp only [g];rw [slope_inputs,←k];exact card_filter_le _ _
  let r (z:G) := g z+b z-2
  have eq (z:G) : g z+b z=2+r z := by have h:=law z;dsimp only [r];omega
  have tot : (∑ z,r z)=10 := by
    have all:=sum_congr (s₁:=univ) rfl (fun z _=>eq z)
    simp only [sum_add_distrib,gm,bm,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,q] at all
    omega
  have off (z:G) (nz:z≠0) : reps D z≤2 := by have e:=prof z;rw [if_neg nz] at e;omega
  obtain ⟨s,peak⟩ : ∃ s,r s=10 := by
    by_contra! no
    have bound (z:G) : ((g z:ℝ)-2)^2 ≤ 5*r z+b z := by
      have a:=cap z;have v:=one z;have c:=law z;have ex:=eq z;have n:=no z
      rcases (show r z=0 ∨ r z=5 by omega) with e|e <;>
        rcases (show b z=0 ∨ b z=1 by omega) with d|d <;>
        rw [e,d] at ex ⊢ <;> rw [Nat.eq_sub_of_add_eq ex] <;> norm_num
    have E := (automorphic_moments D φ (two.comp two) st off).1
    change ((D.card:ℝ)-2)^2 ≤ ∑ z:G,((g z:ℝ)-2)^2 at E
    have h := E.trans (sum_le_sum (s:=univ) (fun z _=>bound z))
    have R : (∑ z,(r z:ℝ))=10 := by exact_mod_cast tot
    have B : (∑ z,(b z:ℝ))=11 := by exact_mod_cast bm
    simp only [sum_add_distrib,←mul_sum,R,B,k] at h
    norm_num at h
  apply no_quintuple_peak D st (by omega) two.1 three.nsmul_right_bijective.1 inj s
  intro z
  change g z+b z=_
  rw [eq,k];by_cases e:z=s
  · simp [e,peak]
  have sum:=sum_erase_add univ r (mem_univ s)
  have le:=single_le_sum (s:=univ.erase s) (fun j _=>Nat.zero_le (r j)) (mem_erase.mpr ⟨e,mem_univ z⟩)
  simp only [if_neg e];omega

#print axioms fifth_exclusion
end Green33FiniteMoore
