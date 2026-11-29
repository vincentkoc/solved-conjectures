import Green33RuzsaMixedSums

/-! Counting the distinct mixed targets forced by missing points of one graph. -/
namespace Green33RuzsaRows
open Finset Polynomial
open scoped Pointwise Polynomial

variable {p : ℕ} [Fact p.Prime]
local notation "F" => ZMod p

def carrier (w : Fˣ) (v : F) := base F ∪ reflected w v

noncomputable def unitPartners (w x : Fˣ) (v : F) : Finset Fˣ :=
  univ.filter fun y => (y:F)∈partners (w:F) v x

private theorem partners_units (w x : Fˣ) (v : F) :
    (unitPartners w x v).card=(partners (w:F) v x).card := by
  classical
  have nonzero {y : F} (hy : y∈partners (w:F) v x) : y≠0 := by
    rintro rfl
    have q := (mem_filter.mp hy).2.1
    simp [firstPoly] at q
  apply card_nbij' Units.val (fun y => if h : y≠0 then Units.mk0 y h else 1)
  · exact fun y hy => (mem_filter.mp hy).2
  · intro y hy
    apply mem_filter.mpr
    simpa [nonzero hy] using hy
  · intro y _
    simp [y.ne_zero]
  · intro y hy
    simp [nonzero hy]

private theorem mixed_outside_inner (w x y : Fˣ) (v : F) (A : Finset (Space F))
    (missing : point x∉A) (hy : y∈unitPartners w x v) :
    mixed w v x y∉(A∩carrier w v)+(A∩carrier w v) := by
  obtain ⟨ne,noBase,noMirror⟩ := mixed_only w x y v (mem_filter.mp hy).2
  have only {a b : Space F} (ha : a∈A) (ba : a∈base F) (rb : b∈reflected w v)
      (eq : a+b=mixed w v x y) : False := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp ba
    obtain ⟨s,_,rfl⟩ := mem_image.mp rb
    have same : mixed w v x y=mixed w v r s := by rw [←eq];unfold mixed;abel
    have e := (mixed_unique ne same).1
    exact missing (e.symm ▸ ha)
  intro h
  obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp h
  obtain ⟨ina,ca⟩ := mem_inter.mp ha
  obtain ⟨inb,cb⟩ := mem_inter.mp hb
  rcases mem_union.mp ca with ba|ra <;> rcases mem_union.mp cb with bb|rb
  · exact noBase (eq ▸ add_mem_add ba bb)
  · exact only ina ba rb eq
  · exact only inb bb ra (by rwa [add_comm])
  · exact noMirror (eq ▸ add_mem_add ra rb)

def regular (w : Fˣ) (v : F) (x : Fˣ) : Prop :=
  (x:F)≠v ∧ (x:F)^2-v*x+w≠0

noncomputable def deleted (w : Fˣ) (v : F) (A : Finset (Space F)) : Finset Fˣ := by
  classical
  exact univ.filter fun x => regular w v x ∧ point x∉A

/-- Each regular deleted row accounts for p/4 mixed targets up to the explicit
square-root error. A target still present requires at least one outsider. -/
theorem deleted_rows (large : 256≤p) (w : Fˣ) (v : F) (A : Finset (Space F)) :
    (deleted w v A).card*p ≤
      4*((univ\(A+A)).card+((A\carrier w v)+A).card)+
      (deleted w v A).card*(160*p.sqrt+17) := by
  classical
  let R := deleted w v A
  let T := R.sigma (fun x => unitPartners w x v)
  let target (xy : Σ _ : Fˣ,Fˣ) := mixed w v xy.1 xy.2
  have inj : Set.InjOn target T := by
    rintro ⟨x,y⟩ hx ⟨r,s⟩ _ eq
    have ne := (mixed_only w x y v (mem_filter.mp (mem_sigma.mp hx).2).2).1
    obtain ⟨rfl,rfl⟩ := mixed_unique ne eq
    rfl
  have fit : T.image target ⊆ (univ\(A+A))∪((A\carrier w v)+A) := by
    intro z hz
    obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_sigma.mp pair
    have miss := (mem_filter.mp hx).2.2
    have no := mixed_outside_inner w x y v A miss hy
    by_cases hit : target ⟨x,y⟩∈A+A
    · apply mem_union_right
      obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hit
      by_cases ac : a∈carrier w v
      · have bc : b∉carrier w v := by
          intro h
          apply no
          change target ⟨x,y⟩∈_
          rw [←eq]
          exact add_mem_add (mem_inter.mpr ⟨ha,ac⟩) (mem_inter.mpr ⟨hb,h⟩)
        rw [←eq,add_comm a b]
        exact add_mem_add (mem_sdiff.mpr ⟨hb,bc⟩) ha
      · rw [←eq]
        exact add_mem_add (mem_sdiff.mpr ⟨ha,ac⟩) hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hit⟩)
  have count := (card_le_card fit).trans (card_union_le ..)
  rw [card_image_of_injOn inj] at count
  have row (x : Fˣ) (hx : x∈R) : p≤4*(unitPartners w x v).card+(160*p.sqrt+17) := by
    obtain ⟨xv,g⟩ := (mem_filter.mp hx).2.1
    have est := (abs_le.mp (partners_count large (w:F) v x w.ne_zero x.ne_zero xv g)).1
    rw [partners_units]
    exact_mod_cast (show (p:ℤ)≤4*((partners (w:F) v x).card:ℤ)+(160*(p.sqrt:ℤ)+17) by omega)
  have total := sum_le_sum row
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum] at total
  change R.card*p≤_
  rw [card_sigma] at count
  exact total.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 count) _)

#print axioms deleted_rows
end Green33RuzsaRows
