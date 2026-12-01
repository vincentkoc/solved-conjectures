import GilbreathPrimeColumnObstruction

/-! Nonperiodicity, residue recurrence and the first-column connection. -/
open AutomaticSequence Filter
open scoped Topology
namespace Gilbreath.ColumnResidues

private theorem automatic_map {α β : Type*} (x : ℕ → α) (code : α → β) (h : IsAutomatic 2 x) :
    IsAutomatic 2 (fun i => code (x i)) := by
  apply (h.image (fun f n => code (f n))).subset
  rintro _ ⟨e,r,hr,rfl⟩
  exact ⟨fun n => x (2^e*n+r),⟨e,r,hr,rfl⟩,rfl⟩

private theorem repeated {α : Type*} (x : ℕ → α) {N p : ℕ} (per : ∀ n ≥ N, x (n+p)=x n)
    (n k : ℕ) (hn : N ≤ n) : x (n+k*p)=x n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,per _ (by omega),ih]

theorem automatic_of_eventual_period {α : Type*} [Finite α] (x : ℕ → α) {N p : ℕ}
    (hp : 0 < p) (per : ∀ n ≥ N, x (n+p)=x n) : IsAutomatic 2 x := by
  classical
  let S : Set (ℕ → α) := {y | ∀ n ≥ N, y (n+p)=y n}
  let sample (f : S) (i : Fin (N+p)) := f.val i
  have inj : Function.Injective sample := by
    intro u v h
    apply Subtype.ext
    funext n
    by_cases lt : n < N+p
    · exact congrFun h ⟨n,lt⟩
    · let m := N+(n-N)%p
      have hm : m < N+p := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
      have eql : n=m+((n-N)/p)*p := by
        dsimp [m]
        have e := Nat.mod_add_div (n-N) p
        rw [Nat.mul_comm ((n-N)/p) p]
        omega
      calc
        u.val n = u.val m := by
          conv_lhs => rw [eql]
          exact repeated _ u.property _ _ (Nat.le_add_right ..)
        _ = v.val m := congrFun h ⟨m,hm⟩
        _ = v.val n := by
          conv_rhs => rw [eql]
          exact (repeated _ v.property _ _ (Nat.le_add_right ..)).symm
  have : Finite S := Finite.of_injective sample inj
  apply (Set.toFinite S).subset
  rintro _ ⟨e,r,hr,rfl⟩ n hn
  have hl : n ≤ 2^e*n := Nat.le_mul_of_pos_left _ (pow_pos (by decide) e)
  change x (2^e*(n+p)+r)=x (2^e*n+r)
  rw [show 2^e*(n+p)+r=(2^e*n+r)+2^e*p by ring]
  exact repeated _ per _ _ (by omega)

theorem residues_not_automatic (strings : Erdos427.ShiuTheorem) (density : QuarterDensity)
    (j : ℕ) : ¬IsAutomatic 2 (fun k => d k (j+1)%4) := by
  intro h
  apply column_not_automatic strings density j
  have code := automatic_map _ (fun n : ℕ => ((n/2 : ℕ) : ZMod 2)) h
  convert code using 2
  exact (ZMod.natCast_eq_natCast_iff' ..).mpr (by omega)

theorem residues_aperiodic (strings : Erdos427.ShiuTheorem) (density : QuarterDensity)
    (j N p : ℕ) (hp : 0 < p) : ∃ k ≥ N, d (k+p) (j+1)%4 ≠ d k (j+1)%4 := by
  by_contra! per
  have h := automatic_of_eventual_period (fun k => ((d k (j+1)/2 : ℕ) : ZMod 2)) hp
    (N := N) (fun n hn => (ZMod.natCast_eq_natCast_iff' ..).mpr (by have := per n hn; omega))
  exact column_not_automatic strings density j h

theorem both_residues (strings : Erdos427.ShiuTheorem) (density : QuarterDensity)
    (j N : ℕ) : (∃ k ≥ N, d k (j+1)%4=0) ∧ ∃ k ≥ N, d k (j+1)%4=2 := by
  have next := residues_aperiodic strings density j (N+1) 1 (by decide)
  obtain ⟨k,hk,ne⟩ := next
  have h0 := (interior k j).1
  have h1 := (interior (k+1) j).1
  rw [if_neg (by omega)] at h0 h1
  constructor
  · by_cases z : d k (j+1)%4=0
    · exact ⟨k,by omega,z⟩
    · exact ⟨k+1,by omega,by omega⟩
  · by_cases z : d k (j+1)%4=2
    · exact ⟨k,by omega,z⟩
    · exact ⟨k+1,by omega,by omega⟩

theorem second_column_if_first (first : ∀ k : ℕ+, d k 0=1) (k : ℕ) (hk : 0 < k) :
    d k 1=0 ∨ d k 1=2 := by
  have prev := first ⟨k,hk⟩
  have next := first ⟨k+1,by omega⟩
  change d k 0=1 at prev
  change ((d k 1 : ℤ)-(d k 0 : ℤ)).natAbs=1 at next
  rw [prev] at next
  omega

theorem second_values_if_first (strings : Erdos427.ShiuTheorem) (density : QuarterDensity)
    (first : ∀ k : ℕ+, d k 0=1) (N : ℕ) :
    (∃ k ≥ N, d k 1=0) ∧ ∃ k ≥ N, d k 1=2 := by
  obtain ⟨⟨k,hk,zk⟩,⟨l,hl,tl⟩⟩ := both_residues strings density 0 (N+1)
  have sk := second_column_if_first first k (by omega)
  have sl := second_column_if_first first l (by omega)
  change d k 1%4=0 at zk
  change d l 1%4=2 at tl
  exact ⟨⟨k,by omega,by omega⟩,⟨l,by omega,by omega⟩⟩

#print axioms Gilbreath.ColumnResidues.residues_not_automatic
#print axioms Gilbreath.ColumnResidues.residues_aperiodic
#print axioms Gilbreath.ColumnResidues.both_residues
#print axioms Gilbreath.ColumnResidues.second_column_if_first
#print axioms Gilbreath.ColumnResidues.second_values_if_first
end Gilbreath.ColumnResidues
