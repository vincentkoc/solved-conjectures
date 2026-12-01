import CunninghamJonesFoldedPrefixPath
import CunninghamJonesFoldedSubperiods
import CunninghamJonesSevenFoldCertificates
import CunninghamJonesFourthBinaryRay
import CunninghamJonesFourthSmoothRays

/-! Every certified subperiod excludes a factorization once the marked
prefixes fit in the shortest quotient. -/

namespace CunninghamChain.CyclicJones.SmoothFold
open Finset Polynomial
open scoped Polynomial

theorem excluded_subperiod {j a b c d : ℕ} (deg : j+1=30*smoothPart a b c)
    (good : certified d) (div : d∣period (j+1)) (fit : 2*markCount d≤width (j+1)) : Good j := by
  have dp : 0<d := by rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have mp : 0 < markCount d := by rcases good with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have wd : width (j+1)≤j+1 := Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_right ..)
  have cls : 30∣j+1 := ⟨_,deg⟩
  have ge := Nat.le_of_dvd (Nat.succ_pos j) cls
  by_contra red
  obtain ⟨A,B,ha,hb,ab,lo,hi⟩ := fourth_split (by omega : 0<j) cls red
  obtain ⟨g,gd,g0,gj,gs,gp⟩ := JonesReflection.reflected_witness ha hb ab
  obtain ⟨C,win⟩ := smooth_window deg g gd gs gp
  let c₀ : Fin d := ⟨C.val%d,Nat.mod_lt _ dp⟩
  have sub := descend_window dp (period_pos (Nat.succ_pos j)) div win
  let s := subquotient d c₀.val
  have eq := survives (d:=markCount d-1) dp (subquotient_dvd d c₀.val) g
    (by omega) (by omega) (g0.trans lo) (gj.trans hi) gp sub
  rw [Nat.sub_add_cancel mp] at eq
  exact Bool.noConfusion ((certificate good c₀).symm.trans eq)

def remaining : List ℕ := [179,299,359,599,719,1199,1439,2399,2879,4799,5759,9599,11519]
def periods : List ℕ := [9,15,20,24,25,27,32]

/-- Check the exponent box using only the successor, its gcd with 960,
and the seven period-and-width tests. -/
theorem box_arithmetic : ∀ a : Fin 14, ∀ b : Fin 6, ∀ c : Fin 4,
    let N := 30*smoothPart a.val b.val c.val
    ((a.val=0 ∧ b.val=0) ∨ (a.val=0 ∧ c.val=0) ∨ (b.val=0 ∧ c.val=0)) ∨
    N-1∈remaining ∨
    periods.any (fun d => decide (d∣period N ∧ 2*markCount d≤width N))=true := by decide +kernel

#print axioms excluded_subperiod
#print axioms box_arithmetic
end CunninghamChain.CyclicJones.SmoothFold
