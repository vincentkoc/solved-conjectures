import CunninghamPrimeSeedPresieve
import CunninghamRecurringSeedClusters

/-! Extracting a recurrent consecutive prime gap from a masked tuple. -/
namespace CunninghamChain.PrimeSeedPresieve
open Finset SeedClusters

def GapAt (g p H : ℕ) : Prop := isolatedSingleton p H ∧ isolatedSingleton (p+g) H ∧
  ∀ i : ℕ, (0 < i) → (i < g) → ¬(p+i).Prime

/-- A tuple admitting two prime translates in every locally admissible prescribed
primewise residue class gives a bounded gap between two isolated prime seeds. -/
theorem bounded_gap_at_depth {k M L D : ℕ} (s : Fin k → ℕ) (mono : StrictMono s)
    (bounds : ∀ i, 0<s i ∧ L ≤ s i ∧ s i≤L+D ∧ M∣s i)
    (adm : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ u∈univ.image s, ¬p∣x+u)
    (pair : ∀ Q B : ℕ, 0<Q →
      (∀ p : ℕ, p.Prime → ∃ y, ∀ i, ¬p∣Q*y+B+s i) →
      ∀ X : ℕ, ∃ n≥X, (∀ p : ℕ, p.Prime → p∣Q → n ≡ B [MOD p]) ∧
        2≤(univ.filter (fun i => (n+s i).Prime)).card) (H X : ℕ) :
    ∃ g p : ℕ, 0<g ∧ g≤D ∧ M∣g ∧ X≤p ∧ GapAt g p H := by
  classical
  let A := univ.image s
  have spec {u : ℕ} (hu : u∈A) : 0<u ∧ L≤u ∧ u≤L+D ∧ M∣u := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact bounds i
  obtain ⟨Q,B,qpos,_,outside,orbits,allowed⟩ := orbit_mask A (L+D) (H+1)
    (fun _ hu => (spec hu).1) adm
  obtain ⟨n,high,cong,count⟩ := pair Q B qpos (fun p hp => by
    obtain ⟨y,hy⟩ := allowed p hp
    exact ⟨y,fun i => hy _ (mem_image_of_mem s (mem_univ i))⟩) (Q+X+1)
  have nq : Q<n := by omega
  have none (u : ℕ) (upper : u≤L+D) (miss : u∉A) : ¬(n+u).Prime := by
    simpa only [one_mul] using composite_of_primewise_congruence (Q:=Q) (B:=B) (a:=1) (c:=u) (x:=n) qpos (by decide)
      (fun t => by simpa using outside t u upper miss) cong (by simp;omega)
  have isolated {u : ℕ} (hu : u∈A) (prime : (n+u).Prime) : isolatedSingleton (n+u) H := by
    have noReturn (b : Bool) (j : ℕ) (hj : j<H+1) : ¬(seedTerm b (n+u) (j+1)).Prime := by
      rw [term_translate b (spec hu).1]
      apply composite_of_primewise_congruence qpos (by positivity) _ cong
        (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left nq (by positivity)) (Nat.le_add_right ..))
      intro t
      simpa only [term_translate b (spec hu).1] using orbits t u hu b j hj
    have f := noReturn true
    have g := noReturn false
    exact ⟨⟨by decide,fun i hi => by interval_cases i;exact prime,f 0 (by omega)⟩,
      ⟨by decide,fun i hi => by interval_cases i;exact prime,g 0 (by omega)⟩,
      fun j hj => ⟨f j (by omega),g j (by omega)⟩⟩
  let I := univ.filter (fun i => (n+s i).Prime)
  have two : 2≤I.card := count
  let a := I.min' (card_pos.mp (by omega))
  have ha : a∈I := min'_mem ..
  have er := card_erase_add_one ha
  let b := (I.erase a).min' (card_pos.mp (by omega))
  have hb : b∈I.erase a := min'_mem ..
  obtain ⟨ne,bI⟩ := mem_erase.mp hb
  have ab : a < b := lt_of_le_of_ne (I.min'_le b bI) ne.symm
  have lt : s a < s b := mono ab
  have au := bounds a
  have bu := bounds b
  let g := s b-s a
  have next : n+s a+g=n+s b := by dsimp [g];omega
  refine ⟨g,n+s a,by dsimp [g];omega,by dsimp [g];omega,Nat.dvd_sub bu.2.2.2 au.2.2.2,by omega,
    isolated (mem_image_of_mem s (mem_univ a)) (mem_filter.mp ha).2,
    next ▸ isolated (mem_image_of_mem s (mem_univ b)) (mem_filter.mp bI).2,?_⟩
  intro i ip short isprime
  have mem : s a+i∈A := by
    by_contra miss
    exact none _ (by dsimp [g] at short;omega) miss (by simpa only [Nat.add_assoc] using isprime)
  obtain ⟨j,_,eq⟩ := mem_image.mp mem
  have jI : j∈I := mem_filter.mpr ⟨mem_univ _,by simpa only [eq,Nat.add_assoc] using isprime⟩
  have ja : j≠a := by rintro rfl;omega
  have bj : b≤j := (I.erase a).min'_le _ (mem_erase.mpr ⟨ja,jI⟩)
  have le := mono.monotone bj
  dsimp [g] at short
  omega

/-- Extract a single gap that works for all isolation depths. -/
theorem recurrent_gap_of_depths {D M : ℕ}
    (supply : ∀ H X : ℕ, ∃ g p : ℕ, 0<g ∧ g≤D ∧ M∣g ∧ X≤p ∧ GapAt g p H) :
    ∃ g : ℕ, 0<g ∧ g≤D ∧ M∣g ∧ ∀ H : ℕ, {p : ℕ | GapAt g p H}.Infinite := by
  classical
  choose g p pos bound div high prop using fun t : ℕ => supply t t
  let f (t : ℕ) : Fin (D+1) := ⟨g t,by have := bound t;omega⟩
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber f
  have inf : (f ⁻¹' {v}).Infinite := Set.infinite_coe_iff.mp hv
  have eq {t : ℕ} (ht : t∈f ⁻¹' {v}) : g t=v.val := congrArg Fin.val (show f t=v from ht)
  obtain ⟨i,hi⟩ := inf.nonempty
  refine ⟨v.val,eq hi ▸ pos i,eq hi ▸ bound i,eq hi ▸ div i,fun H => ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro X
  obtain ⟨t,ht,gt⟩ := Set.infinite_iff_exists_gt.mp inf (H+X)
  have sub {x : ℕ} (iso : isolatedSingleton x t) : isolatedSingleton x H :=
    ⟨iso.1,iso.2.1,fun j hj => iso.2.2 j (by omega)⟩
  have h := prop t
  rw [eq ht] at h
  exact ⟨p t,⟨sub h.1,sub h.2.1,h.2.2⟩,by have := high t;omega⟩

#print axioms bounded_gap_at_depth
#print axioms recurrent_gap_of_depths
end CunninghamChain.PrimeSeedPresieve
