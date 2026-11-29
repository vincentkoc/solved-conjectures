import Green33PrimePeriodicDeficit
import Green33NonperfectGapSupply
import Green33DefectPartition

/-! Upper Buck density zero for bounded deficits away from the exact odd Moore order. -/
namespace Green33PeriodicDeficit
open Finset Green33OrderSieve Green33AbelianDefect Green33ReflectionRigidity
open scoped Classical
def atGap (H j k:ℕ):Prop:=∃ q,witness H k q ∧ k^2+2=2*q+j

theorem signed_gap_periodic (H j:ℕ) (small:j ≤ H+2) (except:j≠1) : PeriodicNull (atGap H j) := by
  intro ε ep
  obtain ⟨S,ok,thin⟩:=nonperfect_period H j small except (show 0 < ε/4 by positivity)
  let v (p:ℕ):ℕ:=if hp:p∈S then ((ok p hp).2.2.choose).val else 0
  let keep (k:ℕ):Prop:=∀ p∈S,(k:ZMod p)^2+2≠j
  obtain ⟨b,shift⟩:=coprime_shift S (fun p hp=>(ok p hp).1) v keep (by
    intro k good p hp eq
    apply good p hp
    haveI:NeZero p:=⟨(ok p hp).1.ne_zero⟩
    rw [eq,neg_sq];dsimp only [v];rw [dif_pos hp,ZMod.natCast_zmod_val]
    exact (ok p hp).2.2.choose_spec)
  have pos:0 < period S:=prod_pos (fun p hp=>(ok p hp).1.pos)
  obtain ⟨B,count,cov⟩:=reduced_cover keep (period S) b pos shift
  have residue:coverAt keep (ε/2):=by
    refine ⟨period S,pos,B,?_,cov⟩
    have r:(B.card:ℝ) ≤ 2*(period S).totient:=by exact_mod_cast count
    linarith only [r,thin]
  have nul:=PeriodicNull.finite_union S (fun p=>occursAt H p) (fun p hp=>prime_periodic H p (ok p hp).1 (ok p hp).2.1)
  apply ((nul (ε/2) (by positivity)).union residue).mono
  intro k ⟨q,w,eq⟩
  by_cases any:∃ p∈S,p∣q
  · obtain ⟨p,hp,dv⟩:=any;exact Or.inl ⟨p,hp,q,w,dv⟩
  right;intro p hp bad
  have cast:(k:ZMod p)^2+2=2*(q:ZMod p)+j:=by exact_mod_cast congrArg (Nat.cast : ℕ→ZMod p) eq
  rw [bad] at cast
  have z:((2*q:ℕ):ZMod p)=0:=by push_cast;linear_combination -cast
  rcases (ok p hp).1.dvd_mul.mp ((ZMod.natCast_eq_zero_iff ..).mp z) with two|div
  · have same:p=2:=((Nat.dvd_prime Nat.prime_two).mp two).resolve_left (ok p hp).1.ne_one
    have cls:=(ok p hp).2.1;omega
  · exact any ⟨p,hp,div⟩

/-- With the single exact Lee-sphere order removed, every bounded-deficit
size belongs to a periodic union of residue classes of arbitrarily small density. -/
theorem nonperfect_periodic (H:ℕ) :
    PeriodicNull (fun k=>∃ q,witness H k q ∧ k^2+1≠2*q) := by
  let J:=(range (H+3)).erase 1
  apply (PeriodicNull.finite_union J (atGap H) (fun j hj=>signed_gap_periodic H j
    (by have:=mem_range.mp (mem_erase.mp hj).2;omega) (mem_erase.mp hj).1)).mono
  intro k ⟨q,w,except⟩
  obtain ⟨G,g,f,d,A,full,sz,ord,cap⟩:=w
  have upper:=order_bound A full
  rw [sz,ord] at upper
  let j:=k^2+2-2*q
  refine ⟨j,mem_erase.mpr ⟨by dsimp [j];omega,mem_range.mpr (by dsimp [j];omega)⟩,q,?_,by dsimp [j];omega⟩
  exact ⟨G,g,f,d,A,full,sz,ord,cap⟩

theorem even_size_periodic (H:ℕ) : PeriodicNull (fun k=>Even k ∧ occurs H k) := by
  apply (nonperfect_periodic H).mono
  rintro k ⟨⟨l,eq⟩,q,w⟩
  refine ⟨q,w,?_⟩
  rw [eq,show (l+l)^2=2*(2*l^2) by ring];omega

#print axioms signed_gap_periodic
#print axioms nonperfect_periodic
#print axioms even_size_periodic
end Green33PeriodicDeficit
