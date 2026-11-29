import Green51SlopeBudget

/-! # Full binary quotients with a controlled distribution of pair counts -/

open Finset Module
open scoped Classical Pointwise
namespace Green51SlopeFibres
local notation "F" => ZMod 2
abbrev Cube (d : ℕ) := Fin d → F

/-- A labelled quotient profile, including uniform tail and energy budgets
for ordered pairs of distinct labels. -/
structure Profile (m : ℕ) where
  label : Fin (2^m) → Cube (2*m-2)
  origin : mass label 0=2
  cover : ∀ w, 2≤ mass label w
  peak : ∀ w, mass label w≤2+2^((m+1)/2)
  budget : ∀ h, 0<h → h≤2*2^m → ((tail label h).card+1)*h^2≤(2*2^m)^2
  attain : 2 ≤ m → ∃ w, mass label w=2+2^((m+1)/2)
  peakCount : 3 ≤ m → (tail label (2^((m+1)/2))).card = 2^m-2^(m/2)
  lower : (2^m)^2*Nat.log 2 m≤2*excessEnergy label
  upper : excessEnergy label≤2*(2^m)^2*Nat.log 2 m

private def start : Profile 1 := by
  classical
  let f (_ : Fin 2) : Cube 0 := 0
  have cnt (w : Cube 0) : mass f w=2 := by
    rw [Subsingleton.elim w 0]
    simp [mass,Fin.sum_univ_two,f]
  have energy : excessEnergy f=0 := by simp [excessEnergy,cnt]
  refine ⟨f,cnt 0,fun w => (cnt w).ge,fun w => by rw [cnt];decide,?_,by omega,by omega,?_,?_⟩
  · intro h pos bound
    have empty : tail f h=∅ := by ext w; simp [tail,cnt,pos.ne']
    rw [empty];simp only [card_empty,zero_add,one_mul]
    exact Nat.pow_le_pow_left bound 2
  · rw [energy];decide
  · rw [energy];decide

private theorem step_size {m n : ℕ} (hm : 0 < m) (hn : n=m ∨ n=m+1) :
    2≤2^m ∧ 2^m≤2^n ∧ 2^n≤2*2^m ∧ 2^((m+1)/2)≤2^n ∧
      (m+n+1)/2=n ∧ Nat.log 2 (m+n)=Nat.log 2 m+1 := by
  have a : 2≤2^m := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤ m by omega)
  have b : 2^m≤2^n := Nat.pow_le_pow_right (by decide) (by omega)
  have c : 2^n≤2^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ,mul_comm] at c
  refine ⟨a,b,c,Nat.pow_le_pow_right (by decide) (by omega),by omega,?_⟩
  rw [Nat.log_of_one_lt_of_le (by decide) (show 2≤ m+n by omega),show (m+n)/2=m by omega]

/-- The next exponent either doubles the preceding one or adds one more bit. -/
private noncomputable def extend {m n : ℕ} (hm : 0 < m) (hn : n=m ∨ n=m+1)
    (p : Profile m) : Profile (m+n) := by
  classical
  let I := Fin (2^m)
  let G := Cube (2*m-2)
  let K := GaloisField 2 n
  letI : Fintype K := Fintype.ofFinite K
  have kn : Fintype.card K=2^n := by rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 2 n (by omega)
  have kd : finrank F K=n := GaloisField.finrank 2 (by omega)
  obtain ⟨hk,kq,qk,peakOld,half,lg⟩ := step_size hm hn
  let s : I ↪ K := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa [I,kn] using kq))
  let e : Fin (2^(m+n)) ≃ I×K := Fintype.equivOfCardEq (by simp [I,kn,pow_add])
  let E : (G×K×K) ≃ₗ[F] Cube (2*(m+n)-2) := LinearEquiv.ofFinrankEq _ _ (by
    simp only [G,Cube,finrank_prod,finrank_fin_fun,kd];omega)
  let f := lineLabel p.label s
  let a := fun j => E (f (e j))
  have eq (w : G) (u v : K) : mass a (E (w,u,v)) = mass p.label w +
      if w=0 ∧ u≠0 ∧ ∃ i,s i*u=v then 2^n else 0 := by
    rw [show mass a (E (w,u,v))=mass f (w,u,v) from mass_transport e E.toAddEquiv f _,mass_lift,kn]
    split_ifs <;> rfl
  have energy : excessEnergy a=(2^n)^2*excessEnergy p.label+(2^n)^2*2^m*(2^n-1) := by
    rw [show excessEnergy a=excessEnergy f from energy_transport e E.toAddEquiv f,energy_lift _ _ p.origin,kn]
    simp [I]
  refine ⟨a,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := eq 0 0 0
    have z : E (0,0,0)=0 := E.map_zero
    simpa [p.origin,z] using h
  · intro z
    obtain ⟨⟨w,u,v⟩,rfl⟩ := E.surjective z
    rw [eq]
    exact (p.cover w).trans (Nat.le_add_right ..)
  · intro z
    obtain ⟨⟨w,u,v⟩,rfl⟩ := E.surjective z
    rw [eq,half]
    split
    · rename_i active
      rw [active.1,p.origin]
    · have hh := p.peak w
      omega
  · intro h pos bound
    have tr : (tail a h).card=(2^n)^2*(tail p.label h).card+
        if h≤2^n then 2^m*(2^n-1) else 0 := by
      rw [show (tail a h).card=(tail f h).card from tail_transport e E.toAddEquiv f h,tail_lift _ _ p.origin h pos,kn]
      simp [I]
    by_cases old : h≤2*2^m
    · have weak : (tail a h).card≤(2^n)^2*(tail p.label h).card+2^m*(2^n-1) := by rw [tr];split <;> omega
      have step := reserve kq (by omega : 1≤2^n) weak
      calc
        _ ≤ ((2^n)^2*((tail p.label h).card+1))*h^2 := Nat.mul_le_mul_right _ step
        _ = (2^n)^2*(((tail p.label h).card+1)*h^2) := by ring
        _ ≤ (2^n)^2*(2*2^m)^2 := Nat.mul_le_mul_left _ (p.budget h pos old)
        _ = _ := by rw [pow_add];ring
    · have empty : tail p.label h=∅ := by
        ext w
        have limit := p.peak w
        have no : ¬2+h≤ mass p.label w := by omega
        simp [tail,no]
      rw [tr,if_neg (by omega),empty];simp only [card_empty,mul_zero,zero_add,one_mul]
      exact Nat.pow_le_pow_left bound 2
  · intro _
    let i : I := 0
    refine ⟨E (0,1,s i),?_⟩
    rw [eq,half,p.origin,if_pos ⟨rfl,one_ne_zero,i,mul_one _⟩]
  · intro big
    have strict : (2:ℕ)^((m+1)/2)<2^n := Nat.pow_lt_pow_right (by decide) (by omega)
    have empty : tail p.label (2^n)=∅ := by
      ext w
      have limit := p.peak w
      have no : ¬(2+2^n ≤ mass p.label w) := by omega
      simp [tail,no]
    rw [half,show (tail a (2^n)).card=(tail f (2^n)).card from tail_transport e E.toAddEquiv f _,
      tail_lift _ _ p.origin _ (by positivity),kn,empty,if_pos le_rfl]
    simp only [I,Fintype.card_fin,card_empty,mul_zero,zero_add]
    rw [pow_add,show (m+n)/2=m by omega,Nat.mul_sub,Nat.mul_one]
  · rw [energy,lg,pow_add]
    exact (energy_step hk kq qk p.lower p.upper).1
  · rw [energy,lg,pow_add]
    exact (energy_step hk kq qk p.lower p.upper).2

/-- Every exponent is reached by reading its binary digits after the first. -/
theorem profiles (m : ℕ) (positive : 0 < m) : Nonempty (Profile m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m=1
    · exact eq ▸ ⟨start⟩
    have small : m/2 < m := Nat.div_lt_self positive (by decide)
    obtain ⟨p⟩ := ih (m/2) small (by omega)
    have sizes : m-m/2=m/2 ∨ m-m/2=m/2+1 := by omega
    have next := extend (by omega : 0 < m/2) sizes p
    rw [show m/2+(m-m/2)=m by omega] at next
    exact ⟨next⟩

end Green51SlopeFibres
#print axioms Green51SlopeFibres.profiles
