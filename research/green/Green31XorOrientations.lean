import FormalConjectures.GreensOpenProblems.«31»

/-! # The orientation of an ordered pair with prescribed nonzero XOR

Cohen, Litsyn and Zémor's oriented-difference count also appears in OMA's
Green 31 upper-bound proof (PR 4411). The explicit injection here keeps its
surjectivity condition, needed for the equality case.
-/

namespace Green31XorOrientations

variable {n : ℕ}

def support (u : 𝔽₂ n) : Finset (Fin n) := Finset.univ.filter (fun i => u i ≠ 0)

def fibre (S : Finset (𝔽₂ n)) (u : 𝔽₂ n) : Finset (𝔽₂ n × 𝔽₂ n) :=
  S.offDiag.filter (fun p => p.1+p.2 = u)

def orientation (S : Finset (𝔽₂ n)) (u : 𝔽₂ n) (p : ↥(fibre S u)) : ↥(support u) → ZMod 2 :=
  fun i => p.val.1 i.val

private theorem bit_identity : ∀ a b c d : ZMod 2, a+b=c+d →
    (a+b ≠ 0 → a=c) → a.val + d.val = c.val + b.val := by decide

theorem injective {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n))) (u : 𝔽₂ n) :
    Function.Injective (orientation S u) := by
  rintro ⟨⟨a,b⟩,hp⟩ ⟨⟨c,d⟩,hq⟩ he
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp hq
  obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp h₁
  obtain ⟨hc,hd,_⟩ := Finset.mem_offDiag.mp h₃
  change a+b=u at h₂
  change c+d=u at h₄
  have hx : (fun i => (a i).val + (d i).val) = (fun i => (c i).val + (b i).val) := by
    funext i
    apply bit_identity _ _ _ _ (congrFun (h₂.trans h₄.symm) i)
    intro hne
    have hui : u i ≠ 0 := by simpa only [← h₂, Pi.add_apply] using hne
    exact congrFun he ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,hui⟩⟩
  rcases hS (a:=a) (b:=d) (c:=c) (d:=b) ha hd hc hb hx with ⟨h₁,h₂⟩ | ⟨h,_⟩
  · exact Subtype.ext (Prod.ext h₁ h₂.symm)
  · exact (hab h).elim

theorem capacity {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n))) (u : 𝔽₂ n) :
    (fibre S u).card ≤ 2^(support u).card := by
  simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective _ (injective hS u)

theorem saturated {S : Finset (𝔽₂ n)} (hS : Green31.IsBinarySidon (S : Set (𝔽₂ n))) (u : 𝔽₂ n) :
    (fibre S u).card = 2^(support u).card ↔ Function.Surjective (orientation S u) := by
  have h := injective hS u
  constructor
  · intro he
    exact ((Fintype.bijective_iff_injective_and_card _).2
      ⟨h,by simpa [Fintype.card_fun,ZMod.card] using he⟩).2
  · intro hs
    simpa [Fintype.card_fun,ZMod.card] using Fintype.card_congr (Equiv.ofBijective _ ⟨h,hs⟩)

#print axioms capacity
#print axioms saturated
end Green31XorOrientations
