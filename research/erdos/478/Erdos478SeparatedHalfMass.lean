import Erdos478NonsplitHalfCounts
import Mathlib.Data.Finset.Sigma

/-! A finite statistic certifies the surviving deficit in both halves on the same prime. -/
namespace Erdos478.HalfDeficitDensity
open Finset RobustHalves PrimeSpacing SplittingDensity
noncomputable section

def halfMass (n p : ℕ) : ℕ := ∑ r : Fin n, (starts (2*(r.val+1)) p).card / 2

private def indexPair (n : ℕ) : (Σ _ : Fin n, ℕ) ↪ ℕ × ℕ where
  toFun x := (x.2,2*(x.1.val+1))
  inj' := by
    rintro ⟨r,i⟩ ⟨s,j⟩ eq
    obtain ⟨e,k⟩ := Prod.mk.inj eq
    have rs : r=s := Fin.ext (by dsimp at k; omega)
    cases rs
    cases e
    rfl

theorem half_mass_survives {p n H : ℕ} [Fact p.Prime]
    (good : ∀ r : Fin n, cutoff (2*(r.val+1)) < p)
    (apart : ¬ Cluster p (2*n) (H+2*n))
    (J : Finset ℕ) (half : J ∈ ({Ico 1 (p/2), Ioo (p/2) p} : Finset (Finset ℕ)))
    (W : Finset (Finset ℕ)) (width : ∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + H) :
    let S := J \ W.biUnion id
    (S.image (fun i => i.factorial % p)).card + halfMass n p ≤ S.card + W.card := by
  classical
  let k (r : Fin n) := 2*(r.val+1)
  let B := univ.sigma fun r : Fin n => inside J p (k r)
  let E := B.map (indexPair n)
  have cap (r : Fin n) : k r ≤ 2*n := by dsimp [k]; have := r.isLt; omega
  have short : ¬ Cluster p (2*n) (2*n) := by
    rintro ⟨i,j,g,l,a,b,ag,bl,ij,d,ne⟩
    exact apart ⟨i,j,g,l,a,b,ag,bl,ij,by omega,ne⟩
  have size : E.card = halfMass n p := by
    change (B.map _).card = _
    rw [card_map]
    change (univ.sigma _).card = _
    rw [card_sigma]
    apply sum_congr rfl
    intro r _
    exact nonsplit_halves (Nat.succ_pos _) (cap r) (good r) short J half
  have mem {e : ℕ × ℕ} (he : e ∈ E) :
      Collision p e.1 e.2 ∧ e.2 ≤ 2*n ∧ e.1 ∈ J ∧ e.1 + e.2 ∈ J := by
    obtain ⟨⟨r,i⟩,hi,rfl⟩ := mem_map.mp he
    obtain ⟨st,hJ⟩ := mem_filter.mp (mem_sigma.mp hi).2
    exact ⟨mem_starts.mp st,cap r,hJ⟩
  rw [← size]
  apply spaced_pair_erasure J E H (fun i => i.factorial % p) W
    (fun e he => (mem he).2.2) (fun e he => (mem he).1.2.1) _
    (fun e he => (mem he).1.2.2.2) width
  intro e he d hd ne ord
  by_contra! near
  have capE := (mem he).2.1
  exact apart ⟨e.1,d.1,e.2,d.2,(mem he).1,(mem hd).1,capE,(mem hd).2.1,
    ord,by omega,by simpa using ne⟩

#print axioms halfMass
#print axioms half_mass_survives
end
end Erdos478.HalfDeficitDensity
