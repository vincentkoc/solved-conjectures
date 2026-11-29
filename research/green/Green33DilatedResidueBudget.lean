import Green33DilatedFrobenius

/-! The complete dilated representation profile is supported on a
single residue class modulo three outside a controlled exceptional set. -/
namespace Green33DilatedProfile
open Finset Green33Multiplicity Green33CoreSpectrum Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
private theorem error_floor (D:Finset G) (c z:G) (nz:signedError D c z≠0) :
    1≤|signedError D c z| := by
  let n:ℤ:=(reps D z:ℤ)+diagonalReps D z-2-(if z=c then (D.card:ℤ) else 0)
  have cast:(n:ℝ)=signedError D c z:=by
    dsimp only [n,signedError];split_ifs <;> push_cast <;> ring
  rw [←cast] at nz ⊢
  have n0:n≠0:=by exact_mod_cast nz
  have h:(1:ℤ)≤|n|:=Int.one_le_abs n0
  exact_mod_cast h

/-- The signed error has integral weights. -/
theorem error_support (D:Finset G) (c:G) (full:D+D=univ) (stable:reflectedPart D c=D)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) :
    (univ.filter (fun z=>signedError D c z≠0)).card≤H+4 := by
  let E:Finset G:=univ.filter (fun z=>signedError D c z≠0)
  have mass:=error_norm D c stable
  simp [full] at mass
  have cap:(D.card:ℝ)^2≤2*Fintype.card G+H:=by exact_mod_cast bd
  have small:E.card≤H+4:=by
    have h:(E.card:ℝ)≤∑ z:G,|signedError D c z|:=calc
      _=∑ _z∈E,(1:ℝ):=by simp
      _≤∑ z∈E,|signedError D c z|:=sum_le_sum (fun z hz=>error_floor D c z (mem_filter.mp hz).2)
      _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
    exact_mod_cast (show (E.card:ℝ)≤(H:ℝ)+4 by linarith)
  exact small

/-- At most k(H+6) exceptions, uniformly over finite abelian groups.
The trace includes the multiplicities of the doubling map. -/
theorem residue_budget (D:Finset G) (c:G) (full:D+D=univ) (stable:reflectedPart D c=D)
    (H:ℕ) (bd:D.card^2≤2*Fintype.card G+H) :
    (univ.filter (fun z:G=>(dilated D z:ZMod 3)≠2*(D.card:ZMod 3))).card≤D.card*(H+6) := by
  let E:Finset G:=univ.filter (fun z=>signedError D c z≠0)
  have small:E.card≤H+4:=error_support D c full stable H bd
  let W:Finset G:=(D+E)∪({c}+D)∪D.image (fun a=>3 • a)
  have inc:univ.filter (fun z:G=>(dilated D z:ZMod 3)≠2*(D.card:ZMod 3))⊆W:=by
    intro z hz
    by_contra miss
    apply (mem_filter.mp hz).2
    apply typical_residue
    · intro a ha
      by_contra ne
      have e:z-a∈E:=mem_filter.mpr ⟨mem_univ _,ne⟩
      apply miss
      apply mem_union_left
      apply mem_union_left
      exact mem_add.mpr ⟨a,ha,z-a,e,by abel⟩
    · intro a ha eq
      apply miss;apply mem_union_left;apply mem_union_right
      exact mem_add.mpr ⟨c,mem_singleton_self _,a,ha,by rw [←eq];abel⟩
    · intro a ha eq
      exact miss (mem_union_right _ (mem_image.mpr ⟨a,ha,eq⟩))
  have outer:=card_union_le ((D+E)∪({c}+D)) (D.image (fun a=>3 • a))
  have inner:=card_union_le (D+E) ({c}+D)
  rw [card_singleton_add] at inner
  have prod:=card_add_le (s:=D) (t:=E)
  have cap':=Nat.mul_le_mul_left D.card small
  have hit:=card_le_card inc
  dsimp only [W] at hit
  have image: (D.image (fun a=>3 • a)).card≤D.card:=card_image_le
  rw [Nat.mul_add] at cap' ⊢
  omega

#print axioms error_support
#print axioms residue_budget
end Green33DilatedProfile
