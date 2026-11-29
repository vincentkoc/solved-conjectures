import Erdos478CentralPrimeDensity

/-! # Joint exact and relative factorial image laws for the three Wilson windows -/
namespace Erdos478.CentralWindows
open Finset
open scoped Classical
noncomputable section
open Filter Topology

def Good (B : ℕ → ℕ) (p : ℕ) := ¬bad 0 B p ∧ ¬bad 1 B p

def exceptional (B : ℕ → ℕ) (X : ℕ) := (Nat.primesLE X).filter fun p => ¬Good B p

theorem good_density {B : ℕ → ℕ} (grow : Tendsto B atTop atTop) :
    Tendsto (fun X : ℕ => ((exceptional B X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => by positivity) _ (by simpa using (exceptional_density 0 grow).add (exceptional_density 1 grow))
  intro X
  have sub : exceptional B X⊆exceptions 0 B X∪exceptions 1 B X := by
    intro p hp
    obtain ⟨mem,h⟩ := mem_filter.mp hp
    by_cases a : bad 0 B p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,a⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,Classical.byContradiction (fun b => h ⟨a,b⟩)⟩)
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem image_upper {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (hh : 2≤H) (fit : H≤middle p) :
    (images p H).card ≤ ideal p H := by
  rw [image_card odd hh fit,←marks_count p H hh]
  exact card_image_le

theorem joint_law {p H : ℕ} [Fact p.Prime] {B : ℕ → ℕ} (good : Good B p)
    (odd : p%2=1) (hh : 2≤H) (fit : H≤middle p) (pos : 0<LogFarey.tailLevel B p) :
    (admissible 0 B p H → LogFarey.tailLevel B p * loss p H < H) ∧
    (admissible 1 B p H → (images p H).card=ideal p H) := by
  constructor
  · intro adm
    have lt := lt_of_not_ge (fun h => good.1 ⟨H,hh,fit,adm,h⟩)
    simp only [pow_zero,mul_one] at lt
    exact_mod_cast lt
  · intro adm
    have lt := lt_of_not_ge (fun h => good.2 ⟨H,hh,fit,adm,h⟩)
    simp only [pow_one] at lt
    have natLt : LogFarey.tailLevel B p * H * loss p H < H := by exact_mod_cast lt
    have nz : loss p H=0 := by
      by_contra! h
      have a : H≤LogFarey.tailLevel B p*H := by simpa using Nat.mul_le_mul_right H pos
      exact (not_le_of_gt natLt) (a.trans (by simpa using Nat.mul_le_mul_left (LogFarey.tailLevel B p*H) (show 1≤loss p H by omega)))
    exact le_antisymm (image_upper odd hh fit) (Nat.sub_eq_zero_iff_le.mp nz)

theorem exact_deficit {p H : ℕ} (odd : p%2=1) (hh : 2≤H) (sep : 2*H<middle p)
    (eq : (images p H).card=ideal p H) :
    (indices p H).card-(images p H).card=(if phase p= -1 then 4 else if phase p=1 then 2 else 1) := by
  rw [(indices_geometry odd hh sep).2,eq]
  unfold ideal
  split_ifs <;> omega

theorem phase_residue {p : ℕ} [Fact p.Prime] (odd : p%2=1) (hp : 2<p) :
    (phase p≠ -1 ∧ phase p≠1) ↔ p%4=1 := by
  have sq := phase_sq (p:=p) odd
  have two : (2:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact (Nat.le_of_dvd (by decide) dv).not_gt hp
  have dif : (1:ZMod p)≠ -1 := by intro e;apply two;linear_combination e
  by_cases h : p%4=1
  · have e : middle p+1=2*((middle p)/2)+1 := by unfold middle; omega
    rw [e,pow_succ (-1 : ZMod p),pow_mul] at sq
    norm_num at sq
    exact iff_of_true ⟨fun z => dif (by simpa [z] using sq), fun z => dif (by simpa [z] using sq)⟩ h
  · have e : middle p+1=2*((middle p+1)/2) := by unfold middle;omega
    rw [e,pow_mul] at sq
    norm_num at sq
    exact iff_of_false (fun ab => sq.elim ab.2 ab.1) h

#print axioms joint_law
#print axioms phase_residue
#print axioms good_density
end
end Erdos478.CentralWindows
