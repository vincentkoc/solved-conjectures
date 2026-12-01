import Green51LineProjectionPairs

/-! # How many omissions can every short binary root prescribe? -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise BigOperators

namespace Green51MaskCounting

theorem previous_layers (M d : ℕ) (room : 3*d ≤ M) :
    ∑ i ∈ range d, M.choose i < M.choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have old := ih (by omega)
    have growth : 2*M.choose d ≤ M.choose (d+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [Nat.choose_succ_right_eq]
      calc (2*M.choose d)*(d+1) = M.choose d*(2*(d+1)) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    rw [sum_range_succ]
    omega

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]

private def labels (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] := (univ : Finset V).erase 0

private def short_pins (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] (d : ℕ) :=
  (range d).biUnion fun k => (labels V).powersetCard k

private def decode (S : Finset V) := ((insert 0 S)+(insert 0 S))ᶜ

noncomputable def short_family (V : Type*) [AddCommGroup V] [Fintype V] [DecidableEq V] (d : ℕ) :
    Finset (Finset V) := by
  classical
  exact ((labels V).powersetCard d).filter fun D => ∃ W : Finset V,W.card ≤ d ∧ W+W=Dᶜ

private theorem encoded (two : ∀ x : V,x+x=0) (d : ℕ) {D W : Finset V}
    (zero : 0 ∉ D) (eq : W+W=Dᶜ) (under : W.card ≤ d) :
    D ∈ (short_pins V d).image decode := by
  classical
  have inside : (0 : V) ∈ W+W := eq ▸ mem_compl.mpr zero
  obtain ⟨w,hw,_,_,_⟩ := mem_add.mp inside
  let T := W.image fun x => x+w
  have tz : 0 ∈ T := mem_image.mpr ⟨w,hw,two _⟩
  have tc : T.card = W.card := card_image_of_injective _ (fun a b e => add_right_cancel e)
  have sum : T+T=W+W := by
    ext v
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      simpa only [add_add_add_comm x w y w,two,add_zero] using add_mem_add hx hy
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp h
      exact mem_add.mpr ⟨x+w,mem_image_of_mem _ hx,y+w,mem_image_of_mem _ hy,
        by rw [add_add_add_comm,two,add_zero]⟩
  let S := T.erase 0
  have space : S.card < d := (card_erase_lt_of_mem tz).trans_le (tc.le.trans under)
  have label : S ∈ short_pins V d := mem_biUnion.mpr ⟨S.card,mem_range.mpr space,
    mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_univ _⟩,rfl⟩⟩
  exact mem_image.mpr ⟨S,label,by simp only [decode,S,insert_erase tz,sum,eq,compl_compl]⟩

theorem count_short (two : ∀ x : V,x+x=0) (d : ℕ) :
    (short_family V d).card ≤ ∑ k ∈ range d,(Fintype.card V-1).choose k := by
  classical
  have ac : (labels V).card=Fintype.card V-1 := by simp [labels]
  have sub : short_family V d ⊆ (short_pins V d).image decode := by
    intro D mem
    obtain ⟨mask,W,under,eq⟩ := mem_filter.mp mem
    have within := (mem_powersetCard.mp mask).1
    exact encoded two d (fun h => (mem_erase.mp (within h)).1 rfl) eq under
  calc _ ≤ _ := card_le_card sub
       _ ≤ (short_pins V d).card := card_image_le
       _ ≤ ∑ k ∈ range d,((labels V).powersetCard k).card := card_biUnion_le
       _ = _ := by simp only [card_powersetCard,ac]

theorem costly_mask (two : ∀ x : V,x+x=0) (d : ℕ) (room : 3*d < Fintype.card V) :
    ∃ D : Finset V,0 ∉ D ∧ D.card=d ∧ ∀ W : Finset V,W+W=Dᶜ → d < W.card := by
  classical
  let masks := (labels V).powersetCard d
  have gap : (short_family V d).card < masks.card := by
    have count := previous_layers (Fintype.card V-1) d (by omega)
    simpa [masks,labels] using (count_short two d).trans_lt count
  have notAll : ¬ masks ⊆ short_family V d := fun sub => (not_le_of_gt gap) (card_le_card sub)
  obtain ⟨D,mem,missing⟩ := not_subset.mp notAll
  obtain ⟨sub,size⟩ := mem_powersetCard.mp mem
  refine ⟨D,fun h => (mem_erase.mp (sub h)).1 rfl,size,fun W eq => ?_⟩
  by_contra! under
  exact missing (mem_filter.mpr ⟨mem,W,under,eq⟩)

theorem rare_short (two : ∀ x : V,x+x=0) (k : ℕ) (room : 3*(k+1) < Fintype.card V) :
    (Fintype.card V-(k+1))*(short_family V (k+1)).card ≤
      2*(k+1)*(Fintype.card V-1).choose (k+1) := by
  let M := Fintype.card V-1
  have low := (count_short two (k+1))
  change _ ≤ ∑ i ∈ range (k+1), M.choose i at low
  rw [sum_range_succ] at low
  have prev := previous_layers M k (by dsimp [M];omega)
  have count : (short_family V (k+1)).card ≤ 2*M.choose k := by omega
  have dim : Fintype.card V-(k+1)=M-k := by dsimp [M];omega
  calc
    _ ≤ (M-k)*(2*M.choose k) := dim ▸ Nat.mul_le_mul_left _ count
    _ = 2*(M.choose k*(M-k)) := by ring
    _ = _ := by rw [←Nat.choose_succ_right_eq];ring

end Green51MaskCounting

#print axioms Green51MaskCounting.previous_layers
#print axioms Green51MaskCounting.count_short
#print axioms Green51MaskCounting.costly_mask
#print axioms Green51MaskCounting.rare_short
