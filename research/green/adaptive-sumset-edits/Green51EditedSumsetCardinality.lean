import Green51BatchSumsetChanges

/-! # Deterministic estimates for cardinality changes under additions and removals -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

theorem cap_subset {n D : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) (cap : row_cap A D) : row_cap B D := by
  intro z nz
  apply (card_le_card ?_).trans (cap z nz)
  intro y hy
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨sub a,sub b⟩

theorem sub_drift {n D : ℕ} {A B : Finset (Cube n)} (sub : B⊆A) (cap : row_cap A D) (x : Cube n) :
    |(influence B x:ℝ)-influence A x| ≤ (D+1:ℝ)*(A\B).card := by
  have e : B\A=∅ := sdiff_eq_empty_iff_subset.mpr sub
  have h := directed_comparison (B:=B) x cap
  have g := directed_comparison (B:=A) x (cap_subset sub cap)
  rw [e,card_empty,Nat.add_zero] at h
  rw [e,card_empty,Nat.mul_zero,Nat.add_zero] at g
  have p : (influence B x:ℝ) ≤ influence A x+D*(A\B).card := by exact_mod_cast h
  have q : (influence A x:ℝ) ≤ influence B x+(A\B).card := by exact_mod_cast g
  rw [abs_le]
  constructor <;> nlinarith only [p,q,(show 0≤(D:ℝ)*(A\B).card by positivity),(show (0:ℝ)≤(A\B).card by positivity)]

theorem insertion_error {n D : ℕ} (B U : Finset (Cube n)) (dis : Disjoint U B)
    (cap : row_cap B D) {m τ : ℝ} (error : ∀ x∈U, |(influence B x:ℝ)-m|≤τ) :
    |(((B∪U)+(B∪U)).card:ℝ)-(B+B).card-U.card*m| ≤ U.card*τ+(D+1:ℝ)*(U.card:ℝ)^2 := by
  obtain ⟨b,a⟩ := batch_gain B U dis cap
  let root := ((B∪U)+(B∪U)).card
  have high : (root:ℝ) ≤ (B+B).card+(∑ x∈U,(influence B x:ℝ))+(U.card:ℝ)^2 := by exact_mod_cast a
  have low : ((B+B).card:ℝ)+(∑ x∈U,(influence B x:ℝ)) ≤ root+D*(U.card:ℝ)^2 := by exact_mod_cast b
  have up := sum_le_sum (s:=U) (fun x hx => (show (influence B x:ℝ)≤ m+τ by linarith only [(abs_le.mp (error x hx)).2]))
  have down := sum_le_sum (s:=U) (fun x hx => (show m-τ≤(influence B x:ℝ) by linarith only [(abs_le.mp (error x hx)).1]))
  simp only [sum_const,nsmul_eq_mul] at up down
  change |(root:ℝ)-(B+B).card-U.card*m| ≤ _
  rw [abs_le]
  constructor <;> nlinarith only [high,low,up,down,mul_nonneg (Nat.cast_nonneg' D) (sq_nonneg (U.card:ℝ)),sq_nonneg (U.card:ℝ)]

def edit_distance {n : ℕ} (A C : Finset (Cube n)) := (A\C).card+(C\A).card

theorem signed_edit_error {n D : ℕ} (A C : Finset (Cube n)) (cap : row_cap A D) {m τ : ℝ}
    (error : ∀ x : Cube n, |(influence A x:ℝ)-m|≤τ) :
    |((C+C).card:ℝ)-(A+A).card-((C.card:ℝ)-A.card)*m| ≤
      (edit_distance A C:ℝ)*τ+2*(D+1:ℝ)*(edit_distance A C:ℝ)^2 := by
  let B := A∩C
  let R := A\C
  let U := C\A
  have sub : B⊆A := inter_subset_left
  have old : B∪R=A := by ext x;by_cases q : x∈C <;> simp [B,R,q]
  have new' : B∪U=C := by ext x;by_cases q : x∈A <;> simp [B,U,q]
  have disR : Disjoint R B := disjoint_left.mpr fun x hx hb => (mem_sdiff.mp hx).2 (mem_inter.mp hb).2
  have disU : Disjoint U B := disjoint_left.mpr fun x hx hb => (mem_sdiff.mp hx).2 (mem_inter.mp hb).1
  have missing : A\B=R := by ext x;by_cases q : x∈A <;> simp [B,R,q]
  have small (x : Cube n) : |(influence B x:ℝ)-m| ≤ τ+(D+1:ℝ)*R.card := by
    have h := sub_drift sub cap x
    rw [missing] at h
    exact (abs_sub_le _ (influence A x:ℝ) _).trans (by linarith only [h,error x])
  have bu := cap_subset sub cap
  have p := insertion_error B R disR bu (fun x _ => small x)
  have q := insertion_error B U disU bu (fun x _ => small x)
  rw [old] at p
  rw [new'] at q
  have a := card_union_of_disjoint disR.symm
  have c := card_union_of_disjoint disU.symm
  rw [old] at a
  rw [new'] at c
  have e : (C.card:ℝ)-A.card=(U.card:ℝ)-R.card := by exact_mod_cast (show (C.card:ℤ)-A.card=(U.card:ℤ)-R.card by omega)
  rw [e]
  simp only [edit_distance,Nat.cast_add]
  change _ ≤ ((R.card:ℝ)+U.card)*τ+2*(D+1:ℝ)*((R.card:ℝ)+U.card)^2
  have h := abs_sub_le (((C+C).card:ℝ)-(B+B).card-(U.card:ℝ)*m) 0
    (((A+A).card:ℝ)-(B+B).card-(R.card:ℝ)*m)
  rw [sub_zero,zero_sub,abs_neg] at h
  have algebra : ((C+C).card:ℝ)-(A+A).card-(U.card-R.card:ℝ)*m =
      (((C+C).card:ℝ)-(B+B).card-U.card*m)-(((A+A).card:ℝ)-(B+B).card-R.card*m) := by ring
  rw [algebra]
  have prod : 0≤(D+1:ℝ)*U.card*R.card := by positivity
  have uu : 0≤(D+1:ℝ)*(U.card:ℝ)^2 := by positivity
  nlinarith only [h,p,q,prod,uu]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.cap_subset
#print axioms Green51RootedSumsetInfluence.sub_drift
#print axioms Green51RootedSumsetInfluence.insertion_error
#print axioms Green51RootedSumsetInfluence.edit_distance
#print axioms Green51RootedSumsetInfluence.signed_edit_error
