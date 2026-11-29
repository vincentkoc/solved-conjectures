import Green33AllOddBinaryBases

/-! # The radius-two Hamming ball and its exact binary volume -/

open Finset Green40
open scoped Classical Pointwise

namespace Green40RadiusTwoBall

variable {N : ℕ}

def support (x : 𝔽₂ N) : Finset (Fin N) := univ.filter (fun i => x i ≠ 0)
def bits (S : Finset (Fin N)) : 𝔽₂ N := fun i => if i∈S then 1 else 0

@[simp] lemma support_bits (S : Finset (Fin N)) : support (bits S)=S := by
  ext i; simp [support,bits]

@[simp] lemma bits_support (x : 𝔽₂ N) : bits (support x)=x := by
  ext i
  have dich (c : ZMod 2) : c=0 ∨ c=1 := by fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
  have h := dich (x i)
  rcases h with z|z <;> simp [bits,support,z]

def letters (N : ℕ) : Finset (𝔽₂ N) := insert 0 (univ.image (fun i : Fin N => bits {i}))

private lemma mem_letters (u : 𝔽₂ N) : u∈letters N ↔ u=0 ∨ ∃ i : Fin N, bits {i}=u := by
  simp [letters]

private lemma bits_pair (i j : Fin N) (ne : i≠j) : bits {i,j}=bits {i}+bits {j} := by
  ext k
  by_cases h : k=i <;> by_cases g : k=j <;> simp_all [bits]

/-- Every binary vector of weight at most two is a sum of two letters, with
zero as a possible letter. Equal letters add to zero. -/
theorem ball_eq_sum (N : ℕ) :
    hammingBall N 2 = (letters N : Set (𝔽₂ N)) + (letters N : Set (𝔽₂ N)) := by
  ext x
  constructor
  · intro h
    change (support x).card ≤ 2 at h
    have hc : (support x).card=0 ∨ (support x).card=1 ∨ (support x).card=2 := by omega
    rcases hc with z|z|z
    · have he : x=0 := by rw [←bits_support x,card_eq_zero.mp z]; rfl
      exact ⟨0,(mem_letters _).mpr (Or.inl rfl),0,(mem_letters _).mpr (Or.inl rfl),by simp [he]⟩
    · obtain ⟨i,hi⟩ := card_eq_one.mp z
      exact ⟨bits {i},(mem_letters _).mpr (Or.inr ⟨i,rfl⟩),0,(mem_letters _).mpr (Or.inl rfl),
        by change bits {i}+0=x; rw [add_zero,←hi,bits_support]⟩
    · obtain ⟨i,j,ne,he⟩ := card_eq_two.mp z
      exact ⟨_,(mem_letters _).mpr (Or.inr ⟨i,rfl⟩),_,(mem_letters _).mpr (Or.inr ⟨j,rfl⟩),
        by change bits {i}+bits {j}=x; rw [←bits_pair i j ne,←he,bits_support]⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    change (support (u+v)).card≤2
    rcases (mem_letters _).mp hu with rfl|⟨i,rfl⟩ <;> rcases (mem_letters _).mp hv with rfl|⟨j,rfl⟩
    · simp [support]
    · simp
    · simp
    · by_cases ne : i=j
      · subst j; rw [Green33BinaryDirections.cube_two]; simp [support]
      · rw [←bits_pair i j ne,support_bits]; exact card_le_two

private lemma tagged_ext {α ι : Type*} (T : ι → Finset α) {i j : ι} {s : ↥(T i)} {t : ↥(T j)}
    (h : i=j) (eq : s.val=t.val) : (⟨i,s⟩ : Σ k, ↥(T k)) = ⟨j,t⟩ := by
  subst j
  cases Subtype.ext eq
  rfl

/-- Exact volume, including lengths zero and one. -/
theorem volume (N : ℕ) : 2*Nat.card (hammingBall N 2)=N^2+N+2 := by
  classical
  let T (i : Fin 3) := (univ : Finset (Fin N)).powersetCard i.val
  let e : hammingBall N 2 ≃ Σ i : Fin 3, ↥(T i) := {
    toFun := fun x => ⟨⟨(support x.val).card,by have h : (support x.val).card≤2 := x.property; omega⟩,
      ⟨support x.val,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩
    invFun := fun ⟨i,s⟩ => ⟨bits s.val,show (support (bits s.val)).card≤2 by
      rw [support_bits,(mem_powersetCard.mp s.property).2]; omega⟩
    left_inv := fun x => Subtype.ext (bits_support _)
    right_inv := by
      rintro ⟨i,s⟩
      apply tagged_ext T
      · apply Fin.ext
        change (support (bits s.val)).card=i.val
        rw [support_bits,(mem_powersetCard.mp s.property).2]
      · exact support_bits s.val }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma,Fin.sum_univ_three]
  simp only [T,Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin,Fin.val_zero,
    Fin.val_one,Nat.choose_zero_right,Nat.choose_one_right]
  change 2*(1+N+N.choose 2)=_
  have recn := Nat.choose_succ_right_eq N 1
  simp at recn
  cases N with
  | zero => decide
  | succ k => simp only [Nat.add_sub_cancel] at recn; nlinarith

#print axioms ball_eq_sum
#print axioms volume
end Green40RadiusTwoBall
