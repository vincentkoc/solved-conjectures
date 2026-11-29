import HosoyaOddIsolation
import HosoyaCharacterPrimeFrequency

/-! A typical moving Hosoya window gives independent quadratic characters
on every reduced progression whose modulus is below the isolation threshold. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Filter Finset HosoyaNeighbor HosoyaSquareClasses
open Arxiv.«2501.03234».ThetaNaturalPrimeMeans
open scoped Topology Classical

abbrev Site := HosoyaNeighbor × ℕ

def siteValue (v : Site) := v.1.value v.2

theorem pattern_at_prime {ι : Type*} (T : Finset ι) (a : ι→ℕ) (s : ι→ℤ) (m r : ℕ)
    {p : ℕ} (hp : p.Prime) (odd : 2<p) :
    pattern T a s m r p ↔ p ≡ r [MOD m] ∧ ∀ i∈T,@legendreSym p ⟨hp⟩ (a i)=s i := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [pattern,hp.odd_of_ne_two (by omega),true_and,jacobiSym.legendreSym.to_jacobiSym]

private theorem site_pos (v : Site) : 0<siteValue v := by
  change 0<v.1.value v.2
  have h := v.1.supportBounds.lower v.2
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz] at h
  have := Nat.one_le_two_pow (n:=v.2)
  omega

theorem window_private {n H Y : ℕ} (good : GoodWindow n H Y) (hy : 2≤Y)
    (T : Finset Site) (inside : ∀ v∈T,n≤v.2 ∧ v.2≤n+H) {m : ℕ} (hm : 0 < m) (small : m≤Y) :
    privateOdd T siteValue m := by
  intro v hv
  obtain ⟨start,stop⟩ := inside v hv
  let j := v.2-n
  have atv : n+j=v.2 := Nat.add_sub_of_le start
  have hj : j≤H := by dsimp [j];omega
  obtain ⟨p,prime,large,odd,isolated⟩ := good v.1 j hj
  rw [atv] at odd isolated
  refine ⟨p,prime,by omega,Nat.not_dvd_of_pos_of_lt hm (by omega),odd,?_⟩
  intro w hw ne
  obtain ⟨wl,wh⟩ := inside w hw
  apply isolated w.1 w.2
  · by_contra! same;exact ne (Prod.ext same.1.symm same.2.symm)
  · simp only [Nat.dist];omega

def allPatterns (n H Y : ℕ) : Prop :=
  ∀ (T : Finset Site), (∀ v∈T,n≤v.2 ∧ v.2≤n+H) →
  ∀ (s : Site→ℤ), (∀ v∈T,s v=1 ∨ s v= -1) →
  ∀ m r : ℕ,0 < m → m≤Y → r.Coprime m →
    Tendsto (frequency (pattern T siteValue s m r)) atTop (𝓝 (1/((2:ℝ)^T.card*m.totient)))

theorem all_patterns_of_good (hAP : ProgressionMangoldt) {n H Y : ℕ}
    (good : GoodWindow n H Y) (large : 2≤Y) : allPatterns n H Y := by
  intro T inside s sign m r hm small hr
  exact pattern_frequency_of_pnt hAP T siteValue s hm hr (fun v _ => site_pos v)
    (window_private good large T inside hm small) sign

theorem sparse_bad_patterns_of_pnt (hAP : ProgressionMangoldt) (a N : ℕ)
    (hN : 25600≤Nat.log 2 N) :
    let r := Nat.log 2 N
    (((Ico a (a+N)).filter (fun n => ¬allPatterns n (r.sqrt/16) (r/16))).card)^2≤N := by
  let r := Nat.log 2 N
  have sub : (Ico a (a+N)).filter (fun n => ¬allPatterns n (r.sqrt/16) (r/16)) ⊆
      (Ico a (a+N)).filter (fun n => ¬GoodWindow n (r.sqrt/16) (r/16)) := by
    intro n hn
    obtain ⟨lo,bad⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨lo,fun good => bad (all_patterns_of_good hAP good (by dsimp [r];omega))⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) _).trans (moving_windows_sparse a N hN)

#print axioms window_private
#print axioms pattern_at_prime
#print axioms all_patterns_of_good
#print axioms sparse_bad_patterns_of_pnt
end Arxiv.«2211.10788».HosoyaCharacterWindows
