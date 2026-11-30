import Green39WindowDisagreement
import Green39TripleCatalogue

/-! # Counting cyclic templates near sets with few ends -/

open Finset Green39WindowDisagreement Green39ProgressionErosion Green39TripleCatalogue
open Green39CyclicEndCatalogue
open scoped Classical

namespace Green39RunApproximationCount

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem undo (S T : Finset (ZMod p)) : edits S (edits S T) = T := by
  ext x
  simp only [edits, mem_union, mem_sdiff]
  tauto

noncomputable def cloud (S : Finset (ZMod p)) (e : ℕ) : Finset (Finset (ZMod p)) :=
  (small e).image (edits S)

theorem cloud_iff (S T : Finset (ZMod p)) (e : ℕ) :
    T ∈ cloud S e ↔ (edits T S).card ≤ e := by
  have eq : edits T S = edits S T := by simp [edits,union_comm]
  rw [eq]
  constructor
  · intro h
    obtain ⟨X,hx,rfl⟩ := mem_image.mp h
    simpa [undo] using (small_iff X e).mp hx
  · intro h
    exact mem_image.mpr ⟨edits S T,(small_iff _ _).mpr h,undo S T⟩

noncomputable def family (R e : ℕ) : Finset (Finset (ZMod p)) :=
  (univ.erase (0 : ZMod p)).biUnion fun d =>
    (range (R+1)).biUnion fun j => (shapes d j).biUnion fun S => cloud S e

theorem mem {T : Finset (ZMod p)} {R e : ℕ} : T∈family R e ↔
    ∃ d : ZMod p, d ≠ 0 ∧ ∃ S : Finset (ZMod p), (ends S d).card ≤ R ∧ (edits T S).card ≤ e := by
  simp only [family,mem_biUnion,mem_erase,mem_univ,true_and,and_true,mem_range,shapes,
    mem_filter,cloud_iff]
  constructor
  · rintro ⟨d,nd,j,hj,S,eq,err⟩
    exact ⟨d,nd,S,by omega,err⟩
  · rintro ⟨d,nd,S,bd,err⟩
    exact ⟨d,nd,_,by omega,S,rfl,err⟩

theorem small_bound {G : Type*} [Fintype G] (e : ℕ) (fit : 2*e≤Fintype.card G) :
    (small (G:=G) e).card ≤ (e+1)*(Fintype.card G).choose e := by
  let p := Fintype.card G
  change 2*e≤p at fit
  change (small (G:=G) e).card ≤ (e+1)*p.choose e
  have mon {i j : ℕ} (h : i≤j) (hj : j≤p/2) : p.choose i ≤ p.choose j := by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  calc
    _ ≤ ∑ i ∈ range (e+1), ((univ : Finset G).powersetCard i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (e+1), p.choose e := by
      apply sum_le_sum
      intro i hi
      simp only [card_powersetCard,card_univ]
      exact mon (by simpa using hi) (by omega)
    _ = _ := by simp

theorem count (R e : ℕ) (fit : 2*e≤p) :
    (family (p:=p) R e).card ≤ p*(R+1)*(2*p^(2*R))*((e+1)*p.choose e) := by
  let B := (e+1)*p.choose e
  have clouds (S : Finset (ZMod p)) : (cloud S e).card ≤ B :=
    card_image_le.trans (by simpa [B,ZMod.card] using small_bound (G:=ZMod p) e (by simpa [ZMod.card] using fit))
  have shapes' {d : ZMod p} (nz : d≠0) {j : ℕ} (hj : j≤R) :
      ((shapes d j).biUnion fun S => cloud S e).card ≤ (2*p^(2*R))*B := by
    have cards := Green39CyclicEndCatalogue.count nz j
    have powle := (Nat.choose_le_pow p (2*j)).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : 2*j≤2*R))
    calc
      _ ≤ ∑ S ∈ shapes d j, (cloud S e).card := card_biUnion_le
      _ ≤ (shapes d j).card*B := by simpa using sum_le_sum (fun S (_ : S∈shapes d j) => clouds S)
      _ ≤ _ := Nat.mul_le_mul_right _ (cards.trans (Nat.mul_le_mul_left 2 powle))
  let M := (2*p^(2*R))*B
  have dirs {d : ZMod p} (nz : d≠0) :
      ((range (R+1)).biUnion fun j => (shapes d j).biUnion fun S => cloud S e).card ≤ (R+1)*M := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ range (R+1), M := sum_le_sum fun j hj => shapes' nz (by simpa using hj)
      _ = _ := by simp
  unfold family
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _d ∈ univ.erase (0 : ZMod p), (R+1)*M :=
      sum_le_sum fun d hd => dirs (mem_erase.mp hd).1
    _ ≤ p*((R+1)*M) := by
      simp only [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by simp [ZMod.card])
    _ = _ := by dsimp [M,B]; ring

#print axioms mem
#print axioms count

end Green39RunApproximationCount
