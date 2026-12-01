import Erdos478ConditionedFibreAverages
import Erdos478RencontresProductAverage

/-! Equal finite fibre sizes give a uniform mixture of product laws. -/
namespace Erdos478.ParityResolved
open Finset Equiv FrobeniusCounts
open scoped Classical
noncomputable section

theorem uniform_sigma {S : Type*} [Fintype S] {T : S → Type*} [∀ s,Fintype (T s)]
    {c : ℕ} (size : ∀ s,Fintype.card (T s)=c) (w : (s : S) → T s → ℝ) :
    uniform (Sigma T) (fun q ↦ w q.1 q.2)=uniform S (fun s ↦ uniform (T s) (w s)) := by
  change (∑ q : Sigma T,w q.1 q.2)/_= (∑ s : S,(∑ t : T s,w s t)/(Fintype.card (T s):ℝ))/_
  rw [Fintype.sum_sigma,Fintype.card_sigma]
  simp_rw [size]
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul,←sum_div,div_div,mul_comm (c:ℝ)]
  norm_cast

variable {I : Type*} [Fintype I] {Y : I → Type*} [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)]

abbrev signRows (Y : I → Type*) [∀ i,Fintype (Y i)] [∀ i,DecidableEq (Y i)] (s : I → ℤˣ) :=
  (i : I) → {π : Perm (Y i) // Perm.sign π=s i}

private theorem sign_heq {X : Type*} [Fintype X] [DecidableEq X] {a b : ℤˣ} (h : a=b)
    (x : {π : Perm X // Perm.sign π=a}) (y : {π : Perm X // Perm.sign π=b}) (eq : x.val=y.val) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext eq)

def splitRows (P : (I → ℤˣ) → Prop) :
    {π : (i : I) → Perm (Y i) // P (fun i ↦ Perm.sign (π i))} ≃
      (s : {z : I → ℤˣ // P z}) × signRows Y s.val where
  toFun π := ⟨⟨_,π.prop⟩,fun i ↦ ⟨π.val i,rfl⟩⟩
  invFun q := ⟨fun i ↦ (q.2 i).val,by
    have eq : (fun i ↦ Perm.sign (q.2 i).val)=q.1.val := funext fun i ↦ (q.2 i).prop
    rw [eq];exact q.1.prop⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨z,hz⟩,v⟩
    apply Sigma.ext
    · exact Subtype.ext (funext fun i ↦ (v i).prop)
    · apply Function.hfunext
      · rfl
      · intro i j he
        obtain rfl := eq_of_heq he
        exact sign_heq (v i).prop _ _ rfl

theorem sign_size (Y : Type*) [Fintype Y] [DecidableEq Y] [Nontrivial Y] (s : ℤˣ) :
    Fintype.card {π : Perm Y // Perm.sign π=s}=Fintype.card (alternatingGroup Y) := by
  obtain ⟨u,hu⟩ := Perm.sign_surjective Y s
  subst s
  exact Fintype.card_congr (sideFiber (Equiv.Perm.sign : Perm Y →* ℤˣ) u).symm

theorem sign_mixture [∀ i,Nontrivial (Y i)] (P : (I → ℤˣ) → Prop)
    (w : ((i : I) → Perm (Y i)) → ℝ) :
    uniform {π : (i : I) → Perm (Y i) // P (fun i ↦ Perm.sign (π i))} (fun π ↦ w π.val) =
      uniform {z : I → ℤˣ // P z} (fun z ↦ uniform (signRows Y z.val) (fun π ↦ w (fun i ↦ (π i).val))) := by
  let f (z : {z : I → ℤˣ // P z}) (π : signRows Y z.val) : ℝ := w (fun i ↦ (π i).val)
  calc
    _ = uniform ((z : {z : I → ℤˣ // P z}) × signRows Y z.val) (fun a ↦ f a.1 a.2) :=
      uniform_equivalence (splitRows P) (fun a ↦ f a.1 a.2)
    _ = _ := uniform_sigma (c:=∏ i,Fintype.card (alternatingGroup (Y i))) (fun z ↦ by
      simp only [signRows,Fintype.card_pi,sign_size]) f

#print axioms uniform_sigma
#print axioms signRows
#print axioms splitRows
#print axioms sign_size
#print axioms sign_mixture
end
end Erdos478.ParityResolved
