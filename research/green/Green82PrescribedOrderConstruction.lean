import Green82CentredDigitWidths

/-! # Symmetric digit blocks prescribing a finite set of orders -/

open Polynomial Green82SeparatedDigitMasks Green82CentredDigitWidths
open Green82PrescribedOrderNecessity

namespace Green82PrescribedOrderConstruction

def Block (E : Finset ℕ) (m W : ℕ) (B : Finset ℕ) : Prop :=
  B.card=m ∧ (∀ x ∈ B, x≤W) ∧ (∀ x ∈ B, W-x ∈ B) ∧
    ∀ q ∈ E, ∀ z : ℂ, IsPrimitiveRoot z q → aeval z (poly B)=0

theorem grow {E m W B r d} (hb : Block E m W B) (h : W<d) :
    Block E (m*r) (W+d*(r-1)) (append B r d) := by
  obtain ⟨hc,hW,hs,hz⟩ := hb
  have hd (x) (hx : x∈B) := (hW x hx).trans_lt h
  refine ⟨(card_append hd).trans (by rw [hc]),bounded hW,reflected hW hs,?_⟩
  intro q hq z hroot
  rw [poly_append hd,map_mul,hz q hq z hroot,zero_mul]

theorem add_order {E m W B q b p} (hb : Block E m W B)
    (h : q=b*p) (hb' : 0<b) (hp : 1<p) :
    let d := stride q b W
    Block (insert q E) (m*p) (W+d*(p-1)) (append B p d) := by
  have hq : 0<q := h ▸ Nat.mul_pos hb' (by omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := grow (r:=p) hb (large_stride (b:=b) hq)
  refine ⟨h₁,h₂,h₃,?_⟩
  intro t ht z hz
  rcases Finset.mem_insert.1 ht with rfl|hi
  · exact poly_zero hb.2.1 hz h hb' hp
  · exact h₄ _ hi _ hz

theorem blocks {E : Finset ℕ} (hp : ∀ q ∈ E, IsPrimePow q) :
    ∃ W B, Even W ∧ Block E (cost E) W B := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    exact ⟨0,{0},by simp,by simp [Block,cost]⟩
  | @insert q E hq ih =>
    obtain ⟨W,B,hW,hB⟩ := ih (fun t ht => hp t (Finset.mem_insert_of_mem ht))
    by_cases hh : q=2
    · subst q
      let d := stride 2 1 W
      let U := W+d
      let f := stride 2 1 U
      have hb₁ : Block (insert 2 E) (cost E*2) U (append B 2 d) := by
        simpa [U,d] using add_order (q:=2) (b:=1) (p:=2) hB rfl (by decide) (by decide)
      have hb₂ := grow (r:=2) hb₁ (large_stride (b:=1) (W:=U) (by decide : 0<2))
      have hcost : cost (insert 2 E) = cost E*2*2 := by
        rw [cost,Finset.prod_insert hq]
        change 2^(charge 2)*cost E=cost E*2*2
        simp [charge]
        ring
      refine ⟨U+f,append (append B 2 d) 2 f,?_,?_⟩
      · obtain ⟨v,hv⟩ := hW
        refine ⟨(U+f)/2,?_⟩
        dsimp [U,f,d,stride]
        omega
      · simpa [hcost,f] using hb₂
    · obtain ⟨p,e,hp',he,heq⟩ := hp q (Finset.mem_insert_self q E)
      have hprime := Nat.prime_iff.2 hp'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      have hprod : q=p^j*p := heq.symm.trans (pow_succ p j)
      have hf : q.minFac=p := (congrArg Nat.minFac heq.symm).trans (hprime.pow_minFac (by omega))
      have hcost : cost (insert q E)=cost E*p := by
        rw [cost,Finset.prod_insert hq]
        simp only [charge,if_neg hh,pow_one,hf]
        exact Nat.mul_comm _ _
      have hEven : Even (stride q (p^j) W*(p-1)) := by
        rw [← heq]
        exact even_increment hprime (fun h => hh (heq.symm.trans h))
      refine ⟨_,append B p (stride q (p^j) W),hW.add hEven,?_⟩
      rw [hcost]
      exact add_order hB hprod (pow_pos hprime.pos j) hprime.one_lt

#print axioms blocks
end Green82PrescribedOrderConstruction
