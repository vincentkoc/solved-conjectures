import Green51MaskedSeedPruning
import Green51FinitePieceAssembly
import Green51CompactAffineLinePieces

/-! # A quantitative lift of a fixed basis with prescribed omissions -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51MaskLift

variable {H K : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem lift_basis (htwo : ∀ h : H,h+h=0) (B : Finset H) (full : B+B=univ)
    (D : Finset (H × (K × K))) (zero : 0 ∉ D) (m k : ℕ)
    (sz : Fintype.card K=2^m) (kp : 0 < k)
    (slopes : D.card+(B.card+2) ≤ Fintype.card K)
    (small : (2*D.card)^k ≤ (2^((m+2)/2))^(k-1))
    (scale : (24*k)^(3*k) < 2^((m+2)/2)) :
    let R := B.card+2
    let L := 6*k*2^((m+2)/2)
    let cap := R*Fintype.card K+D.card*R^3*L
    D.card*cap*L < Fintype.card (H × (K × K)) →
    ∃ W : Finset (H × (K × K)),W+W=Dᶜ ∧ W.card ≤ cap := by
  classical
  dsimp only
  intro room
  let I := ↥B ⊕ Bool
  have count : Fintype.card I=B.card+2 := by simp [I,Fintype.card_sum]
  obtain ⟨lab,all⟩ := separate_labels htwo B full
  obtain ⟨s,separate⟩ := choose_slopes (I := I) htwo D zero (by rwa [count])
  let E := badEnds lab s D
  let A := system lab s \ E
  let T := E ×ˢ (univ : Finset I)
  let L := 6*k*2^((m+2)/2)
  have two (v : H × (K × K)) : v+v=0 := Prod.ext (htwo _) (Prod.ext
    (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _))
  have aCap : A.card ≤ (B.card+2)*Fintype.card K := (card_le_card sdiff_subset).trans
    ((size_system lab s).trans_eq (by rw [count]))
  have tCap : T.card ≤ D.card*(B.card+2)^3 := by
    calc _ = E.card*Fintype.card I := by simp [T]
         _ ≤ (D.card*Fintype.card I^2)*Fintype.card I := Nat.mul_le_mul_right _ (end_budget lab s D)
         _ = _ := by rw [count];ring
  have pieces (v : (H × (K × K)) × I) :
      ∃ P : Finset (H × (K × K)),P.card ≤ L ∧ Disjoint (P+P) D ∧
        ∀ x : K,graph (s v.2) x+origin lab v.1 v.2 ∉ D →
          graph (s v.2) x+origin lab v.1 v.2 ∈ P+P := by
    apply line_piece two (fun x : K => CharTwo.add_self_eq_zero x)
      (graph (s v.2)) _ (origin lab v.1 v.2) D zero m k sz kp small scale
    intro x y h
    exact congrArg (fun z : H × (K × K) => z.2.1) h
  choose P size safe cov using pieces
  have cap := Nat.add_le_add aCap (Nat.mul_le_mul_right L tCap)
  obtain ⟨W,inc,szW,clean,hit⟩ := assemble two D A (prune_safe lab s D (separate lab))
    T P L (fun i _ => size i) (fun i _ => safe i)
    ((Nat.mul_le_mul_right L (Nat.mul_le_mul_left D.card cap)).trans_lt room)
  refine ⟨W,Subset.antisymm (fun z hz => mem_compl.mpr (disjoint_left.mp clean hz)) ?_,szW.trans cap⟩
  intro z hz
  rcases missing_lines lab s D all z with inA|missing
  · exact add_subset_add inc inc inA
  · obtain ⟨u,hu,i,x,eq⟩ := missing
    exact eq ▸ hit (u,i) (mem_product.mpr ⟨hu,mem_univ _⟩)
      (cov (u,i) x (by rw [eq];exact mem_compl.mp hz))

theorem one_more_seed (htwo : ∀ h : H,h+h=0) (B : Finset H) (full : B+B=univ)
    (D : Finset (H × (K × K))) (zero : 0 ∉ D) (m k : ℕ)
    (sz : Fintype.card K=2^m) (kp : 0 < k)
    (slopes : D.card+(B.card+2) ≤ Fintype.card K)
    (small : (2*D.card)^k ≤ (2^((m+2)/2))^(k-1))
    (scale : (24*k)^(3*k) < 2^((m+2)/2))
    (spare : D.card*(B.card+2)^3*(6*k*2^((m+2)/2)) ≤ Fintype.card K) :
    ∃ W : Finset (H × (K × K)),W+W=Dᶜ ∧ W.card ≤ (B.card+3)*Fintype.card K := by
  let q := Fintype.card K
  let R := B.card+2
  let L := 6*k*2^((m+2)/2)
  have qpos : 0 < q := Fintype.card_pos
  have rpos : 2 ≤ R := by dsimp [R];omega
  have strict : R+1 < R^3 := by
    calc R+1 < 2*R := by omega
         _ ≤ R*R := Nat.mul_le_mul_right _ rpos
         _ ≤ R^3 := by rw [pow_succ,pow_two];exact Nat.le_mul_of_pos_right _ (by omega)
  have cost : R*q + D.card*R^3*L ≤ (R+1)*q := by
    calc _ ≤ R*q+q := Nat.add_le_add_left spare _
         _ = _ := by ring
  have room : D.card*(R*q + D.card*R^3*L)*L < Fintype.card (H × (K × K)) := by
    have less : D.card*L*(R+1) < q := by
      by_cases h : D.card*L=0
      · simp [h,qpos]
      calc _ < D.card*L*R^3 := Nat.mul_lt_mul_of_pos_left strict (by omega)
           _ = D.card*R^3*L := by ring
           _ ≤ q := spare
    calc _ ≤ D.card*((R+1)*q)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cost)
         _ = D.card*L*(R+1)*q := by ring
         _ < q*q := Nat.mul_lt_mul_of_pos_right less qpos
         _ ≤ Fintype.card (H × (K × K)) := by
           rw [Fintype.card_prod,Fintype.card_prod]
           exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  obtain ⟨W,eq,c⟩ := lift_basis htwo B full D zero m k sz kp slopes small scale room
  exact ⟨W,eq,c.trans cost⟩

end Green51MaskLift

#print axioms Green51MaskLift.lift_basis
#print axioms Green51MaskLift.one_more_seed
