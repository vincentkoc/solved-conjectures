import Green51BinaryColumnWeights
import Green51ShortenedProfiles
import Green51SparseWordIsometries

/-! # Relation-word distributions at thirteen and fourteen labels -/

open Finset Green50Downsets Green50Sharp Green51ColumnWeights Green51SparseWordTypes
open scoped Classical
namespace Green51SmallCodeProfiles
local notation "F" => ZMod 2
local notation "mu" => Green51ShortenedProfiles.multiplicity
private abbrev weights : Finset ℕ := {0,8,10,12,14}

/-- Only the first binary character moment is needed at these lengths. -/
private theorem moments {n : ℕ} (C : Submodule F (Cube n)) (allowed : ∀x:C,(supp x.val).card∈weights) :
    Fintype.card C=1+mu C 8+mu C 10+mu C 12+mu C 14 ∧
    0≤(n:ℤ)+(n-16)*(mu C 8:ℤ)+(n-20)*(mu C 10:ℤ)+(n-24)*(mu C 12:ℤ)+(n-28)*(mu C 14:ℤ) := by
  classical
  have mu0 : mu C 0 = 1 := by
    have eq : (univ.filter fun c : C => (supp c.val).card = 0) = {0} := by
      ext c
      simp only [mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
      constructor
      · intro h;apply Subtype.ext;funext i;by_contra! e
        have hi : i ∈ supp c.val := mem_filter.mpr ⟨mem_univ _,e⟩
        rw [h] at hi; exact notMem_empty i hi
      · rintro rfl;simp [supp]
    rw [Green51ShortenedProfiles.multiplicity,eq,card_singleton]
  have sumCode (g : ℕ → ℤ) : (∑ c:C,g (supp c.val).card) =
      g 0+g 8*mu C 8+g 10*mu C 10+g 12*mu C 12+
      g 14*mu C 14 := by
    calc
      _ = ∑ c:C,∑ j∈weights,if (supp c.val).card=j then g j else 0 := by
        apply sum_congr rfl; intro c _; simp [allowed c]
      _ = ∑ j∈weights,g j*mu C j := by
        rw [sum_comm];apply sum_congr rfl;intro j _;simp [Green51ShortenedProfiles.multiplicity,sum_ite,mul_comm]
      _ = _ := by simp [weights,mu0,add_assoc]
  have total := sumCode (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at total
  have fourier := inversion C.subtype (0 : C →ₗ[F] F)
  simp only [LinearMap.zero_apply,Green51Hadamard.sign,if_true,one_mul,Submodule.subtype_apply] at fourier
  have law := sumCode (fun w => (n:ℤ)-2*w)
  rw [law] at fourier
  refine ⟨by exact_mod_cast total,?_⟩
  have nonneg : 0≤(Fintype.card C:ℤ)*(univ.filter (fun i => column C.subtype i=0)).card := by positivity
  rw [←fourier] at nonneg
  push_cast at nonneg
  linarith only [nonneg]

def rank (n : ℕ) (i : Fin 5) := n-12 + if i=0 ∨ (n=13 ∧ i=3) then 1 else 0
def weight : Fin 5 → ℕ := ![10,10,12,10,10]
def excess (n : ℕ) : Fin 5 → ℕ := ![0,0,1,1,n-12]

theorem spectrum {n : ℕ} (len : n=13 ∨ n=14) (C : Submodule F (Cube n))
    (lower : n-12≤Module.finrank F C) (ok : ∀x:C,x≠0 → (supp x.val).card∈({8,10,12,14}:Finset ℕ)) :
    ∃i : Fin 5,Green51SparseWordTypes.Signature C (rank n i) (weight i) (excess n i) := by
  classical
  have h := moments C (fun x => by
    by_cases z : x=0
    · simp [z,weights,supp]
    · exact mem_insert_of_mem (ok x z))
  have make (r w m : ℕ) (dim : Module.finrank F C=r) (count : mu C w=m)
      (others : ∀j∈({10,12,14}:Finset ℕ),mu C j>0 → j=w) : Green51SparseWordTypes.Signature C r w m := by
    refine ⟨dim,count,fun x nz => ?_⟩
    have wt := ok x nz
    rcases mem_insert.mp wt with a|b
    · exact Or.inl a
    · exact Or.inr (others _ b (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩))
  obtain ⟨total,pos⟩ := h
  generalize hr : Module.finrank F C=r at lower
  have pow : Fintype.card C=2^r := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card,hr]
  generalize ha : mu C 8=a at total pos
  generalize hb : mu C 10=b at total pos
  generalize hc : mu C 12=c at total pos
  generalize hd : mu C 14=d at total pos
  rcases len with rfl|rfl
  · norm_num at pos lower
    have small : r=1 ∨ r=2 := by
      by_contra! nz
      have high := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤r by omega)
      omega
    have matchRows : (r=2 ∧ b=0 ∧ c=0 ∧ d=0) ∨
        (r=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨
        (r=1 ∧ b=0 ∧ c=1 ∧ d=0) ∨
        (r=2 ∧ b=1 ∧ c=0 ∧ d=0) ∨
        (r=1 ∧ b=1 ∧ c=0 ∧ d=0) := by
      rcases small with h|h <;> rw [h] at pow <;> norm_num at pow <;> omega
    rcases matchRows with ⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩
    · refine ⟨0,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨1,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨2,make _ _ _ (hr.trans r₁) (hc.trans c₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨3,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨4,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
  · norm_num at pos lower
    have small : r=2 ∨ r=3 := by
      by_contra! nz
      have high := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤r by omega)
      omega
    have matchRows : (r=3 ∧ b=0 ∧ c=0 ∧ d=0) ∨
        (r=2 ∧ b=0 ∧ c=0 ∧ d=0) ∨
        (r=2 ∧ b=0 ∧ c=1 ∧ d=0) ∨
        (r=2 ∧ b=1 ∧ c=0 ∧ d=0) ∨
        (r=2 ∧ b=2 ∧ c=0 ∧ d=0) := by
      rcases small with h|h <;> rw [h] at pow <;> norm_num at pow <;> omega
    rcases matchRows with ⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩|⟨r₁,b₁,c₁,d₁⟩
    · refine ⟨0,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨1,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨2,make _ _ _ (hr.trans r₁) (hc.trans c₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨3,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
    · refine ⟨4,make _ _ _ (hr.trans r₁) (hb.trans b₁) ?_⟩
      intro j hj posj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl <;> first | rfl | omega
end Green51SmallCodeProfiles
#print axioms Green51SmallCodeProfiles.spectrum
