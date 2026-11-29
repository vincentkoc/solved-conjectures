import Green33SieveSquareRoots
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient

/-! Count the possible preceding square roots after sieving one fixed gap
by finitely many prime divisors of the modulus. -/
namespace Green33OrderSieve
open Finset

def period (S:Finset ℕ):ℕ := ∏ p∈S,p

theorem period_pos (S:Finset ℕ) (ok:∀ p∈S,eligible p) : 0<period S := by
  exact prod_pos (fun p hp=>(ok p hp).1.pos)

theorem avoiding_shift (S:Finset ℕ) (ok:∀ p∈S,eligible p) (j:ℕ) (jl:1≤j) (ju:j≤10) :
    ∃ b:ℕ,∀ m:ℕ,(∀ p∈S,¬p∣m^2+j) → (period S).Coprime (m+b) := by
  classical
  let root (p:ℕ):ℕ:=if hp:p∈S then (square_root (ok p hp) jl ju).choose else 0
  have localRoot (p:ℕ) (hp:p∈S):p∣(root p)^2+j := by
    dsimp only [root];rw [dif_pos hp];exact (square_root (ok p hp) jl ju).choose_spec
  have cp:Set.Pairwise (S:Set ℕ) (fun p r=>Nat.Coprime p r) := by
    intro p hp r hr ne;exact (Nat.coprime_primes (ok _ hp).1 (ok _ hr).1).mpr ne
  let crt:=Nat.chineseRemainderOfFinset root (fun p:ℕ=>p) S (fun p hp=>(ok p hp).1.ne_zero) cp
  refine ⟨crt.val,fun m avoid=>Nat.coprime_prod_left_iff.mpr ?_⟩
  intro p hp
  apply (ok p hp).1.coprime_iff_not_dvd.mpr
  intro dv
  apply avoid p hp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have add:(m:ZMod p)+crt.val=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr dv
  have eq:(crt.val:ZMod p)=root p := (ZMod.natCast_eq_natCast_iff ..).mpr (crt.property p hp)
  have base:((root p:ℕ):ZMod p)^2+j=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (localRoot p hp)
  have neg:(m:ZMod p)= -(root p:ℕ) := eq_neg_of_add_eq_zero_left (eq ▸ add)
  push_cast
  rw [neg,neg_sq,base]

/-- In each complete block the translate of the reduced residues has size
φ(P); the same bound also applies to the last incomplete block. -/
theorem periodic_count (S:Finset ℕ) (ok:∀ p∈S,eligible p) (j K:ℕ) (jl:1≤j) (ju:j≤10) :
    ((range K).filter fun m=>∀ p∈S,¬p∣m^2+j).card≤(K/period S+1)*(period S).totient := by
  classical
  let P:=period S
  obtain ⟨b,shift⟩:=avoiding_shift S ok j jl ju
  let R:=range (K/P+1) ×ˢ ((range P).filter P.Coprime)
  have h:((range K).filter fun m=>∀ p∈S,¬p∣m^2+j).card≤R.card := by
    apply card_le_card_of_injOn (fun m=>(m/P,(m+b)%P))
    · intro m hm
      obtain ⟨idx,no⟩:=mem_filter.mp hm
      have small:m/P≤K/P:=Nat.div_le_div_right (mem_range.mp idx).le
      have gcd := shift m no
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le small),mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (period_pos S ok)),?_⟩⟩
      change Nat.gcd P ((m+b)%P)=1
      change Nat.gcd P (m+b)=1 at gcd
      exact (Nat.gcd_comm ..).trans ((Nat.gcd_rec P (m+b)).symm.trans gcd)
    · intro m _ n _ eq
      have quot:=congrArg Prod.fst eq
      have rem:=congrArg Prod.snd eq
      change m/P=n/P at quot
      change Nat.ModEq P (m+b) (n+b) at rem
      have same:m%P=n%P := Nat.ModEq.add_right_cancel' b rem
      have x:=Nat.mod_add_div m P
      have y:=Nat.mod_add_div n P
      rw [quot,same] at x
      omega
  simpa only [R,card_product,card_range,←Nat.totient_eq_card_coprime] using h

#print axioms period_pos
#print axioms avoiding_shift
#print axioms periodic_count
end Green33OrderSieve
