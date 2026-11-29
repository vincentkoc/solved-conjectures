import ThetaPrimeCutoffDilation
import ThetaHardySupercriticalWindow

/-! Comparing a moving prediction-error tail to two ordinary prime counts in the same class. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyCrossoverCounts
open ThetaHardyDegreeScale ThetaHardySupercriticalWindow ThetaPrimeCutoffDilation ThetaPrimeDensity

def threshold (a : ℝ) := -(log a)/2
def selected (q r : ℕ) (d : ℝ) (k X : ℕ) (t : ℝ) :=
  primeSet (fun p => p%q=r ∧ t≤centered d k X p) X
def frequency (q r : ℕ) (d : ℝ) (k X : ℕ) (t : ℝ) :=
  ((selected q r d k X t).card:ℝ)/count q r X

lemma mem_selectedSet {P : ℕ → Prop} {X p : ℕ} : p∈primeSet P X ↔ p∈Nat.primesLE X ∧ P p := by
  classical
  simp [primeSet]

lemma location_iff {a : ℝ} (ha : 0<a) {X p : ℕ} (hX : 0<X) (hp : 0<p) :
    threshold a≤location X p ↔ p ≤ scale a X := by
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have xp : 0<(X:ℝ) := Nat.cast_pos.mpr hX
  rw [scale,Nat.le_floor_iff (mul_nonneg ha.le xp.le),←log_le_log_iff pp (mul_pos ha xp),log_mul ha.ne' xp.ne']
  unfold threshold location
  constructor <;> intro h <;> linarith

lemma omit_two {A B : Finset ℕ} (h : ∀ p∈A,p≠2 → p∈B) : A.card≤B.card+1 := by
  apply (card_le_card (s:=A) (t:=insert 2 B) _).trans (card_insert_le ..)
  intro p hp
  by_cases hi : p=2
  · simp [hi]
  · exact mem_insert_of_mem (h p hp hi)

lemma threshold_lt {a b : ℝ} (ha : 0<a) (h : a<b) : threshold b<threshold a := by
  unfold threshold
  linarith only [log_lt_log ha h]

theorem lower {q r k X : ℕ} {d a u : ℝ} (hd : 0<d) (ha : 0<a) (hau : a<u)
    (ha1 : a≤1) (hk : 0<k) (hX : 0<X) (h : width d k X<threshold a-threshold u) :
    count q r (scale a X)≤(selected q r d k X (threshold u)).card+1 := by
  apply omit_two
  intro p hp h2
  obtain ⟨hm,hr⟩ := mem_selectedSet.mp hp
  obtain ⟨hs,hp⟩ := Nat.mem_primesLE.mp hm
  have leX : p≤X := hs.trans (by
    unfold scale
    exact (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg X) ha1)).trans_eq (Nat.floor_natCast X))
  let : Fact p.Prime := ⟨hp⟩
  have H := (abs_le.mp (ThetaHardySupercriticalWindow.bound hd (hp.eq_two_or_odd.resolve_left h2) leX hk)).1
  have h₁ := (location_iff ha hX hp.pos).mpr hs
  exact mem_selectedSet.mpr ⟨Nat.mem_primesLE.mpr ⟨leX,hp⟩,hr,by linarith only [H,h₁,h]⟩

theorem upper {q r k X : ℕ} {d b u : ℝ} (hd : 0<d) (hb : 0<b)
    (hk : 0<k) (hX : 0<X) (h : width d k X<threshold u-threshold b) :
    (selected q r d k X (threshold u)).card≤count q r (scale b X)+1 := by
  apply omit_two
  intro p hp h2
  obtain ⟨hm,hr,ht⟩ := mem_selectedSet.mp hp
  obtain ⟨hs,hp⟩ := Nat.mem_primesLE.mp hm
  let : Fact p.Prime := ⟨hp⟩
  have H := (abs_le.mp (ThetaHardySupercriticalWindow.bound hd (hp.eq_two_or_odd.resolve_left h2) hs hk)).2
  have h₁ : threshold b≤location X p := by linarith only [ht,H,h]
  exact mem_selectedSet.mpr ⟨Nat.mem_primesLE.mpr ⟨(location_iff hb hX hp.pos).mp h₁,hp⟩,hr⟩

#print axioms lower
#print axioms upper
end Arxiv.«2501.03234».ThetaHardyCrossoverCounts
