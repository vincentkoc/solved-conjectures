import Green47SaturatedPrimeSquareSets
import Green47SaturatedResidueCounts
import HosoyaQuadraticCharacterPairs

/-! For the prime-square completion the only nonsquare residues come from
the prescribed labels. A prime dividing a new square splits every label. -/

namespace Green47CompletionDiscriminants

open Finset Green47SparseSquareCompletion Green47SaturatedPrimeSquareSets
  Green47SquareCoreExtension Green47LocalSquareDeficit Green47SaturatedResidueCounts
  Arxiv.«2211.10788».PrimeObstruction

def period (E : Finset ℕ) := 4*∏ e ∈ E,e

noncomputable def negative (E : Finset ℕ) (p : ℕ) : Finset ℕ :=
  open Classical in E.filter (fun e => ¬IsSquare (e:ZMod p))

theorem mem_negative {E : Finset ℕ} {p a : ℕ} :
    a∈negative E p ↔ a∈E ∧ ¬IsSquare (a:ZMod p) := by classical simp [negative]

theorem mem_outside {p : ℕ} {R : Finset (ZMod p)} {x : ZMod p} :
    x∈outside R ↔ x∈R ∧ ¬IsSquare x := by classical simp [outside]

theorem positive {E : Finset ℕ} (ns : ∀ e∈E, ¬IsSquare e) : 0 < period E := by
  apply Nat.mul_pos (by decide) (prod_pos fun e he => Nat.pos_of_ne_zero ?_)
  rintro rfl; exact ns _ he IsSquare.zero

theorem divisor {E : Finset ℕ} {e : ℕ} (he : e∈E) : 4*e ∣ period E :=
  Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ he)

theorem splits {E : Finset ℕ} {p : ℕ} (pp : p.Prime) (odd : p≠2)
    (cls : p ≡ 1 [MOD period E]) {e : ℕ} (he : e∈E) : IsSquare (e:ZMod p) := by
  let : Fact p.Prime := ⟨pp⟩
  have hd : 4*(e:ℤ).natAbs ∣ period E := divisor he
  have sign := symbol_period hd (pp.odd_of_ne_two odd) (by decide : Odd (1:ℕ)) cls
  have one : jacobiSym (e:ℤ) p=1 := by simpa using sign
  simpa using (ZMod.isSquare_of_jacobiSym_eq_one one)

theorem shape_away {E : Finset ℕ} {L C : ℕ} {g : ℕ → ℕ} {A : Set ℕ} (ok : Complete E L C g A)
    {p : ℕ} (pp : p.Prime) (inject : Set.InjOn (fun e : ℕ => (e:ZMod p)) (E:Set ℕ)) :
    (@outside p (@allCells A p ⟨pp.ne_zero⟩)).card=(negative E p).card := by
  classical
  let : Fact p.Prime := ⟨pp⟩
  have eq : outside (allCells A p)=(negative E p).image (fun e : ℕ => (e:ZMod p)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h,ns⟩ := mem_outside.mp hx
      obtain ⟨a,ha,rfl⟩ := mem_all.mp h
      rcases ok.shape a ha with src|rfl|⟨q,_,_,rfl⟩
      · exact mem_image.mpr ⟨a,mem_negative.mpr ⟨src,ns⟩,rfl⟩
      · simp at ns
      · exact False.elim (ns (by simpa using IsSquare.sq (q:ZMod p)))
    · rintro hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      obtain ⟨inside,out⟩ := mem_negative.mp he
      exact mem_outside.mpr ⟨mem_all.mpr ⟨e,ok.includes inside,rfl⟩,out⟩
  rw [eq,card_image_of_injOn]
  exact inject.mono (fun _ he => (mem_negative.mp he).1)

theorem zero_away {E : Finset ℕ} (ns : ∀ e∈E, ¬IsSquare e) {C : ℕ} {g : ℕ → ℕ} {A : Set ℕ}
    (ok : Complete E (period E) C g A) {p : ℕ} (pp : p.Prime) (odd : p≠2)
    (large : period E < p) (inert : (negative E p).Nonempty) :
    (0:ZMod p) ∉ @allCells A p ⟨pp.ne_zero⟩ := by
  let : Fact p.Prime := ⟨pp⟩
  intro hz
  obtain ⟨a,ha,eq⟩ := mem_all.mp hz
  rcases ok.shape a ha with root|rfl|⟨q,prime,cls,rfl⟩
  · have div : a ∣ period E := (dvd_mul_left a 4).trans (divisor root)
    have lt := (Nat.le_of_dvd (positive ns) div).trans_lt large
    have val := congrArg ZMod.val eq
    have z : a=0 := by simpa [ZMod.val_natCast_of_lt lt] using val
    exact ns a root (z ▸ IsSquare.zero)
  · simp at eq
  · have pq : p∣q := (ZMod.natCast_eq_zero_iff ..).mp (by
      have e : (q:ZMod p)^2=0 := by simpa using eq
      exact sq_eq_zero_iff.mp e)
    have same := (Nat.prime_dvd_prime_iff_eq pp prime).mp pq
    obtain ⟨e,he⟩ := inert
    have pair := mem_negative.mp he
    exact pair.2 (splits pp odd (same ▸ cls) pair.1)

end Green47CompletionDiscriminants

#print axioms Green47CompletionDiscriminants.period
#print axioms Green47CompletionDiscriminants.negative
#print axioms Green47CompletionDiscriminants.mem_negative
#print axioms Green47CompletionDiscriminants.mem_outside
#print axioms Green47CompletionDiscriminants.positive
#print axioms Green47CompletionDiscriminants.divisor
#print axioms Green47CompletionDiscriminants.splits
#print axioms Green47CompletionDiscriminants.shape_away
#print axioms Green47CompletionDiscriminants.zero_away
