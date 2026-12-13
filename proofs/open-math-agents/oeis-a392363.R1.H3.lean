import OMAReductions.R_oeis_a392363_R1

/-!
# Finite universal polyiamond minima in OEIS A392363

Credit: @vincentkoc (AI-assisted formalization). Peter Exley reports SAT proofs of the
first fourteen minima at https://oeis.org/A392363 . The host statement is by @max-otc.
The cube model, upper-bound witnesses, and their transport are adapted from
@dogaozden's Apache-2.0 proof in https://github.com/lefttosolve2/open-math-agents/pull/249415 .
Only the upper-bound layers through ten are needed here.

The lower bound allows every automorphism of the host graph. A length-four
detour distinguishes the two forward edges at each neighbour of a fixed star.
This forces a global automorphism fixing the star pointwise to be the identity.
In cube coordinates the remaining possibilities are translations, the six
coordinate permutations, and a simultaneous change of sign and height.

Project the first two cube coordinates to x + b*y modulo M and retain the
height. Any container still contains the projected occurrences of each witness.
Store occupied slots in base 64 with digits 0 or 1. The encoded integer modulo
63 is the occupied-slot count modulo 63, hence a lower bound on the original
number of cells. The checker branches on every permitted placement of a chosen
connected witness. Each branch exceeding the cardinality budget closes.
At size ten the quotient has M=127 and b=11. The finite search uses 51 witness
rows and a fixed ten-cell anchor, and checks 12,485 search nodes. The product of a base-64 occupancy word and a reversed pattern word
counts overlaps for every translation at once. No digit can carry, as a pattern
has only ten distinct cells. The proof checks that every feasible placement
survives the overlap threshold. The search checks 478 recorded subtrees in topological order, in 30 intervals.
All certificates are data interpreted by Lean and checked in the kernel.
-/

namespace A392363Cube

abbrev Pt := ℤ × ℤ
abbrev Triple := ℤ × ℤ × ℤ
def grid : SimpleGraph Pt := SimpleGraph.fromRel fun p q =>
  (p.1 = q.1 ∧ q.2 = p.2 + 1) ∨ (p.2 = q.2 ∧ Even (p.1 + p.2) ∧ q.1 = p.1 + 1)

def height (p : Triple) : ℤ := p.1 + p.2.1 + p.2.2
abbrev Plane := {x : Triple // height x = 0 ∨ height x = 1}
def encode (p : Pt) : Plane :=
  ⟨(((p.1+p.2)%2-p.1+p.2)/2, ((p.1+p.2)%2-p.1-p.2)/2, p.1), by
    have h := Int.emod_nonneg (p.1+p.2) (by decide : (2 : ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos (p.1+p.2) (by decide : (0 : ℤ) < 2)
    unfold height
    dsimp
    omega⟩

def decode (p : Plane) : Pt := (p.val.2.2, p.val.1 - p.val.2.1)

def coord : Pt ≃ Plane where
  toFun := encode
  invFun := decode
  left_inv p := by
    rcases p with ⟨r,c⟩
    simp only [decode, encode, Prod.mk.injEq, true_and]
    omega
  right_inv p := by
    rcases p with ⟨⟨a,b,c⟩,hp⟩
    simp only [height] at hp
    apply Subtype.ext
    simp only [decode, encode, Prod.mk.injEq, and_true]
    omega

def delta (p q : Triple) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2.1 = p.2.1 + 1 ∧ q.2.2 = p.2.2) ∨
  (q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2 + 1)

def lattice : SimpleGraph Plane := SimpleGraph.fromRel fun p q => delta p q

def gridRel (p q : Pt) : Prop :=
  (p.1 = q.1 ∧ q.2 = p.2+1) ∨ (p.2 = q.2 ∧ Even (p.1+p.2) ∧ q.1 = p.1+1)

theorem sameLayer (a b c d e f : ℤ) (hh : a+b+c = d+e+f) :
    ¬ gridRel (c,a-b) (f,d-e) ∧ ¬ delta (a,b,c) (d,e,f) := by
  simp only [gridRel, delta, Int.even_iff]
  change (¬ ((c = f ∧ d-e = a-b+1) ∨ (a-b = d-e ∧ (c+(a-b))%2=0 ∧ f = c+1))) ∧
    (¬ ((d=a+1 ∧ (e,f)=(b,c)) ∨ (d=a ∧ e=b+1 ∧ f=c) ∨ (d=a ∧ e=b ∧ f=c+1)))
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,_,h₂⟩) <;> omega
  · rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩) <;> omega

theorem upLayer (a b c d e f : ℤ) (h0 : a+b+c=0) (h1 : d+e+f=1) :
    (gridRel (c,a-b) (f,d-e) ∨ gridRel (f,d-e) (c,a-b)) ↔
    (delta (a,b,c) (d,e,f) ∨ delta (d,e,f) (a,b,c)) := by
  simp only [gridRel, delta, Int.even_iff]
  change (((c = f ∧ d-e = a-b+1) ∨ (a-b = d-e ∧ (c+(a-b))%2=0 ∧ f = c+1)) ∨
    ((f = c ∧ a-b = d-e+1) ∨ (d-e = a-b ∧ (f+(d-e))%2=0 ∧ c = f+1))) ↔
    (((d = a+1 ∧ (e,f) = (b,c)) ∨ (d = a ∧ e = b+1 ∧ f = c) ∨
      (d = a ∧ e = b ∧ f = c+1)) ∨
      ((a = d+1 ∧ (b,c) = (e,f)) ∨ (a = d ∧ b = e+1 ∧ c = f) ∨
        (a = d ∧ b = e ∧ c = f+1)))
  simp only [Prod.mk.injEq]
  constructor
  · rintro ((⟨hc,he⟩ | ⟨he,hp,hc⟩) | (⟨hc,he⟩ | ⟨he,hp,hc⟩))
    · exact Or.inl (Or.inl ⟨by omega,by omega,by omega⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
    · omega
  · rintro ((⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩) | (⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩))
    · exact Or.inl (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
    · exact Or.inl (Or.inr ⟨by omega,by omega,by omega⟩)
    all_goals omega

theorem transportRel (p q : Plane) :
    (gridRel (decode p) (decode q) ∨ gridRel (decode q) (decode p)) ↔
    (delta p q ∨ delta q p) := by
  rcases p with ⟨⟨a,b,c⟩,hp⟩
  rcases q with ⟨⟨d,e,f⟩,hq⟩
  change a+b+c = 0 ∨ a+b+c = 1 at hp
  change d+e+f = 0 ∨ d+e+f = 1 at hq
  change (gridRel (c,a-b) (f,d-e) ∨ gridRel (f,d-e) (c,a-b)) ↔
    (delta (a,b,c) (d,e,f) ∨ delta (d,e,f) (a,b,c))
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have h := sameLayer a b c d e f (hp.trans hq.symm)
    have h' := sameLayer d e f a b c (hq.trans hp.symm)
    simp [h.1,h.2,h'.1,h'.2]
  · exact upLayer a b c d e f hp hq
  · rw [or_comm, @or_comm (delta (a,b,c) (d,e,f))]
    exact upLayer d e f a b c hq hp
  · have h := sameLayer a b c d e f (hp.trans hq.symm)
    have h' := sameLayer d e f a b c (hq.trans hp.symm)
    simp [h.1,h.2,h'.1,h'.2]

theorem transport (p q : Plane) : grid.Adj (decode p) (decode q) ↔ lattice.Adj p q := by
  change (decode p ≠ decode q ∧ (gridRel (decode p) (decode q) ∨ gridRel (decode q) (decode p))) ↔
    (p ≠ q ∧ (delta p q ∨ delta q p))
  exact and_congr (not_congr coord.symm.injective.eq_iff) (transportRel p q)

def cubeIso : lattice ≃g grid :=
  { coord.symm with map_rel_iff' := transport _ _ }

def shiftF (a b : ℤ) (p : Plane) : Plane :=
  ⟨(p.val.1+a,p.val.2.1+b,p.val.2.2-a-b), by
    change (p.val.1+a)+(p.val.2.1+b)+(p.val.2.2-a-b)=0 ∨
      (p.val.1+a)+(p.val.2.1+b)+(p.val.2.2-a-b)=1
    rcases p.property with h | h <;> unfold height at h
    · left; omega
    · right; omega⟩

def flipF (p : Plane) : Plane :=
  ⟨(1-p.val.1,-p.val.2.1,-p.val.2.2), by
    change 1-p.val.1 + -p.val.2.1 + -p.val.2.2 = 0 ∨
      1-p.val.1 + -p.val.2.1 + -p.val.2.2 = 1
    rcases p.property with h | h <;> unfold height at h
    · right; omega
    · left; omega⟩

def swapF (p : Plane) : Plane :=
  ⟨(p.val.2.1,p.val.1,p.val.2.2), by
    change p.val.2.1+p.val.1+p.val.2.2=0 ∨ p.val.2.1+p.val.1+p.val.2.2=1
    simpa only [height, add_comm p.val.2.1 p.val.1] using p.property⟩

def rotF (p : Plane) : Plane :=
  ⟨(p.val.2.1,p.val.2.2,p.val.1), by
    change p.val.2.1+p.val.2.2+p.val.1=0 ∨ p.val.2.1+p.val.2.2+p.val.1=1
    simpa only [height, add_comm (p.val.2.1+p.val.2.2), ← add_assoc] using p.property⟩

def liftLattice (e : Plane ≃ Plane)
    (hr : ∀ p q : Plane, (delta (e p) (e q) ∨ delta (e q) (e p)) ↔ (delta p q ∨ delta q p)) :
    lattice ≃g lattice :=
  { e with map_rel_iff' := fun {p q} => and_congr (not_congr e.injective.eq_iff) (hr p q) }

theorem shiftD (a b : ℤ) (p q : Plane) : delta (shiftF a b p) (shiftF a b q) ↔ delta p q := by
  simp only [delta,shiftF,Prod.ext_iff]
  constructor <;> rintro (⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩)
  all_goals first
    | exact Or.inl ⟨by omega,by omega,by omega⟩
    | exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

theorem flipD (p q : Plane) : delta (flipF p) (flipF q) ↔ delta q p := by
  simp only [delta,flipF,Prod.ext_iff]
  constructor <;> rintro (⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩)
  all_goals first
    | exact Or.inl ⟨by omega,by omega,by omega⟩
    | exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
    | exact Or.inr (Or.inr ⟨by omega,by omega,by omega⟩)

theorem swapD (p q : Plane) : delta (swapF p) (swapF q) ↔ delta p q := by
  simp only [delta,swapF,Prod.ext_iff]
  tauto

theorem rotD (p q : Plane) : delta (rotF p) (rotF q) ↔ delta p q := by
  simp only [delta,rotF,Prod.ext_iff]
  tauto

def shift (a b : ℤ) : lattice ≃g lattice := liftLattice {
    toFun := shiftF a b, invFun := shiftF (-a) (-b)
    left_inv := fun p => Subtype.ext (by simp only [shiftF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
    right_inv := fun p => Subtype.ext (by simp only [shiftF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
  } (fun p q => or_congr (shiftD a b p q) (shiftD a b q p))

def flip : lattice ≃g lattice := liftLattice {
    toFun := flipF, invFun := flipF
    left_inv := fun p => Subtype.ext (by simp only [flipF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
    right_inv := fun p => Subtype.ext (by simp only [flipF, Prod.ext_iff]; exact ⟨by omega,by omega,by omega⟩)
  } (fun p q => (or_congr (flipD p q) (flipD q p)).trans or_comm)

def swap : lattice ≃g lattice := liftLattice {
    toFun := swapF, invFun := swapF, left_inv := fun _ => rfl, right_inv := fun _ => rfl
  } (fun p q => or_congr (swapD p q) (swapD q p))

def rotate : lattice ≃g lattice := liftLattice {
    toFun := rotF, invFun := fun p => rotF (rotF p), left_inv := fun _ => rfl, right_inv := fun _ => rfl
  } (fun p q => or_congr (rotD p q) (rotD q p))



theorem crossingWalk {V : Type} {G : SimpleGraph V} {T : Finset V}
    [DecidableEq V] (S : Finset V) {u v : (T : Set V)}
    (w : (G.induce (T : Set V)).Walk u v) (hu : u.val ∈ S) (hv : v.val ∉ S) :
    ∃ x ∈ S, ∃ y ∈ T, y ∉ S ∧ G.Adj x y := by
  induction w with
  | nil => exact False.elim (hv hu)
  | @cons a b c e w ih =>
    by_cases h : b.val ∈ S
    · exact ih h hv
    · exact ⟨a.val, hu, b.val, b.property, h, e⟩

theorem saturated {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {T : Finset V} (hT : (G.induce (T : Set V)).Connected)
    (P : Finset V → Prop) (hOne : ∀ x ∈ T, P {x})
    (hAdd : ∀ S ⊆ T, P S → ∀ x ∈ S, ∀ y ∈ T, y ∉ S → G.Adj x y → P (insert y S)) :
    P T := by
  have loop (d : ℕ) : ∀ S ⊆ T, S.Nonempty → T.card - S.card = d → P S → P T := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro S hST hS hd hPS
      by_cases he : S = T
      · simpa [he] using hPS
      · have hlt : S.card < T.card := Finset.card_lt_card (ssubset_of_subset_of_ne hST he)
        obtain ⟨x, hx⟩ := hS
        obtain ⟨y, hyT, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        obtain ⟨w⟩ := hT.preconnected ⟨x, hST hx⟩ ⟨y, hyT⟩
        obtain ⟨u, huS, v, hvT, hvS, huv⟩ := crossingWalk S w hx hyS
        apply ih (T.card - (insert v S).card) (by rw [Finset.card_insert_of_notMem hvS]; omega)
          (insert v S) (Finset.insert_subset hvT hST) ⟨v, Finset.mem_insert_self _ _⟩ rfl
        exact hAdd S hST hPS u huS v hvT hvS huv
  obtain ⟨⟨x, hx⟩⟩ := hT.nonempty
  exact loop _ {x} (Finset.singleton_subset_iff.mpr hx) ⟨x, Finset.mem_singleton_self x⟩ rfl (hOne x hx)


def Img {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) : Finset W := S.map f.toEquiv.toEmbedding

theorem liftGraph {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (S : Finset V) :
    (G.induce (S : Set V)).Connected ↔ (H.induce (Img f S : Set W)).Connected := by
  have h : (Img f S : Set W) = f '' (S : Set V) := by
    ext x; exact Finset.mem_map
  have hb : Set.BijOn f (S : Set V) (Img f S : Set W) :=
    h.symm ▸ f.toEquiv.injective.bijOn_image (s := (S : Set V))
  exact (f.induce hb).connected_iff

theorem classify {V : Type} [DecidableEq V] (G : SimpleGraph V) (N : ℕ)
    (Rows : ℕ → Set (Finset V))
    (hOne : ∀ x : V, ∃ f : G ≃g G, Img f {x} ∈ Rows 1)
    (hAdd : ∀ R : Finset V, R ∈ Rows R.card → R.card < N →
      ∀ x ∈ R, ∀ y ∉ R, G.Adj x y → ∃ f : G ≃g G, Img f (insert y R) ∈ Rows (R.card+1))
    {T : Finset V} (hT : (G.induce (T : Set V)).Connected) (hN : T.card ≤ N) :
    ∃ f : G ≃g G, Img f T ∈ Rows T.card := by
  apply saturated G hT (fun S => ∃ f : G ≃g G, Img f S ∈ Rows S.card)
  · intro x _
    simpa only [Finset.card_singleton] using hOne x
  · intro S hST hS x hx y hy hyS hxy
    obtain ⟨f, hf⟩ := hS
    have hcard : (Img f S).card = S.card := Finset.card_map _
    have hlt : S.card < N := by
      have := Finset.card_le_card (Finset.insert_subset hy hST)
      rw [Finset.card_insert_of_notMem hyS] at this
      omega
    have hx' : f x ∈ Img f S := Finset.mem_map.mpr ⟨x,hx,rfl⟩
    have hy' : f y ∉ Img f S := by
      intro h
      obtain ⟨z,hz,hzy⟩ := Finset.mem_map.mp h
      have he := f.injective hzy
      subst z; exact hyS hz
    have hxy' : G.Adj (f x) (f y) := f.map_adj_iff.mpr hxy
    obtain ⟨g, hg⟩ := hAdd (Img f S) (hcard ▸ hf) (hcard.symm ▸ hlt) (f x) hx' (f y) hy' hxy'
    refine ⟨g.comp f, ?_⟩
    rw [hcard] at hg
    rw [Finset.card_insert_of_notMem hyS]
    unfold Img at hg ⊢
    rw [Finset.map_insert, Finset.map_map] at hg
    rw [Finset.map_insert]
    exact hg

theorem coverTransport {V W : Type} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (n : ℕ) (S : Finset W) (hS : (H.induce (S : Set W)).Connected)
    (hCover : ∀ P : Finset W, P.card = n → (H.induce (P : Set W)).Connected →
      ∃ g : H ≃g H, ∀ x ∈ P, g x ∈ S) :
    ∃ T : Finset V, T.card = S.card ∧ (G.induce (T : Set V)).Connected ∧
      ∀ P : Finset V, P.card = n → (G.induce (P : Set V)).Connected →
        ∃ f : G ≃g G, ∀ x ∈ P, f x ∈ T := by
  refine ⟨Img e.symm S, Finset.card_map _, (liftGraph e.symm S).mp hS, ?_⟩
  intro P hp hP
  obtain ⟨g,hg⟩ := hCover (Img e P) ((Finset.card_map _).trans hp) ((liftGraph e P).mp hP)
  refine ⟨e.symm.comp (g.comp e), fun x hx => Finset.mem_map.mpr ⟨g (e x), ?_, rfl⟩⟩
  exact hg (e x) (Finset.mem_map.mpr ⟨x,hx,rfl⟩)



def rawNear (p : Triple) : List Triple :=
  let s : ℤ := if height p = 0 then 1 else -1
  [(p.1+s,p.2),(p.1,p.2.1+s,p.2.2),(p.1,p.2.1,p.2.2+s)]

theorem deltaStep {p q : Triple} (h : delta p q) : height q = height p + 1 := by
  rcases p with ⟨a,b,c⟩; rcases q with ⟨d,e,f⟩
  simp only [delta,Prod.mk.injEq,height] at *
  rcases h with h|h|h <;> omega

theorem nearComplete {p q : Plane} (h : lattice.Adj p q) : q.val ∈ rawNear p.val := by
  change p ≠ q ∧ (delta p q ∨ delta q p) at h
  have pH := p.property; have qH := q.property
  rcases h.2 with hpq | hqp
  · have hh := deltaStep hpq
    have hp0 : height p.val = 0 := by omega
    change delta p.val q.val at hpq
    simp only [rawNear, hp0, if_true, List.mem_cons, List.mem_nil_iff, or_false,
      Prod.ext_iff]
    simpa only [delta,Prod.ext_iff] using hpq
  · have hh := deltaStep hqp
    have hp0 : height p.val ≠ 0 := by omega
    change delta q.val p.val at hqp
    simp only [rawNear, hp0, if_false, List.mem_cons, List.mem_nil_iff, or_false, Prod.ext_iff]
    simp only [delta, Prod.ext_iff] at hqp
    rcases hqp with hqp|hqp|hqp
    · exact Or.inl ⟨by omega,hqp.2.1.symm,hqp.2.2.symm⟩
    · exact Or.inr (Or.inl ⟨hqp.1.symm,by omega,hqp.2.2.symm⟩)
    · exact Or.inr (Or.inr ⟨hqp.1.symm,hqp.2.1.symm,by omega⟩)

def zeroPt : Plane := ⟨(0,0,0), Or.inl rfl⟩

theorem zeroHeightShift (q : Plane) (hq : height q.val = 0) :
    shift (-q.val.1) (-q.val.2.1) q = zeroPt := by
  apply Subtype.ext
  change (q.val.1+-q.val.1,q.val.2.1+-q.val.2.1,q.val.2.2- -q.val.1- -q.val.2.1) = (0,0,0)
  unfold height at hq
  simp only [Prod.mk.injEq]
  exact ⟨by omega,by omega,by omega⟩

theorem transitivePts (p : Plane) : ∃ f : lattice ≃g lattice, f p = zeroPt := by
  rcases p.property with h | h
  · exact ⟨shift (-p.val.1) (-p.val.2.1), zeroHeightShift p h⟩
  · let q := flip p
    have hq : height q.val = 0 := by
      change p.val.1 + p.val.2.1 + p.val.2.2 = 1 at h
      change 1-p.val.1 + -p.val.2.1 + -p.val.2.2 = 0
      omega
    exact ⟨(shift (-q.val.1) (-q.val.2.1)).comp flip, zeroHeightShift q hq⟩

def rule (i : ℕ) (a b : ℤ) : lattice ≃g lattice :=
  let r : lattice ≃g lattice := match i % 6 with
    | 0 => SimpleGraph.Iso.refl
    | 1 => swap.comp (rotate.comp rotate)
    | 2 => swap
    | 3 => rotate
    | 4 => rotate.comp rotate
    | _ => swap.comp rotate
  (shift a b).comp (if i < 6 then r else flip.comp r)

end A392363Cube

/-! Rigidity of the triangular-cell grid from a vertex and its three neighbours. -/
namespace PolyiamondLower
open OMA.S_oeis_a392363
abbrev Cell := ℤ × ℤ
def origin : Cell := (0,0)
def near (p : Cell) : Finset Cell :=
  {(p.1,p.2-1), (p.1,p.2+1), (if (p.1+p.2)%2=0 then p.1+1 else p.1-1,p.2)}

theorem adjacent {p q : Cell} : G.Adj p q ↔ q∈near p := by
  obtain ⟨r,c⟩ := p
  obtain ⟨u,v⟩ := q
  change ((r,c) ≠ (u,v) ∧
    ((r=u ∧ v=c+1 ∨ c=v ∧ Even (r+c) ∧ u=r+1) ∨
     (u=r ∧ c=v+1 ∨ v=c ∧ Even (u+v) ∧ r=u+1))) ↔ _
  simp only [near,Finset.mem_insert,Finset.mem_singleton,ne_eq,Prod.mk.injEq,Int.even_iff]
  split <;> constructor <;> intro h <;> omega

def detour (b u a w : Cell) : Prop :=
  w∈near u ∧ w≠b ∧ ∃ y∈near w, y≠b ∧ ∃ z∈near y, z≠b ∧ a∈near z
instance (b u a w : Cell) : Decidable (detour b u a w) := by unfold detour; infer_instance

theorem map_near (f : G ≃g G) {u v : Cell} (h : v∈near u) : f v∈near (f u) :=
  adjacent.mp (f.map_rel_iff.mpr (adjacent.mpr h))

theorem map_detour (f : G ≃g G) {b u a w : Cell} (h : detour b u a w) :
    detour (f b) (f u) (f a) (f w) := by
  obtain ⟨hw,wb,y,hy,yb,z,hz,zb,last⟩ := h
  exact ⟨map_near f hw, f.injective.ne wb, f y, map_near f hy, f.injective.ne yb,
    f z,map_near f hz,f.injective.ne zb,map_near f last⟩

def FixedStar (f : G ≃g G) (p : Cell) : Prop := f p=p ∧ ∀ u∈near p, f u=u

theorem distinguished_at_origin :
    ∀ u∈near origin, ∀ w∈near u, w≠origin → ∃ a∈near origin,
      detour origin u a w ∧ ∀ w'∈near u, detour origin u a w' → w'=w := by decide +kernel

theorem propagate_origin (f : G ≃g G) (fixed : FixedStar f origin) {u : Cell}
    (hu : u∈near origin) : FixedStar f u := by
  have fu := fixed.2 _ hu
  refine ⟨fu,?_⟩
  intro w hw
  by_cases same : w=origin
  · simpa [same] using fixed.1
  obtain ⟨a,ha,route,unique⟩ := distinguished_at_origin u hu w hw same
  have carried := map_detour f route
  rw [fixed.1,fu,fixed.2 _ ha] at carried
  exact unique _ carried.1 carried

end PolyiamondLower

namespace PolyiamondLower
open OMA.S_oeis_a392363

def move (p q : Cell) : Cell :=
  (if (p.1+p.2)%2=0 then p.1+q.1 else p.1-q.1, p.2+q.2)

def unmove (p q : Cell) : Cell :=
  (if (p.1+p.2)%2=0 then q.1-p.1 else p.1-q.1, q.2-p.2)

theorem move_near (p u v : Cell) :
    move p v ∈ near (move p u) ↔ v ∈ near u := by
  obtain ⟨a,b⟩ := p
  obtain ⟨r,c⟩ := u
  obtain ⟨s,t⟩ := v
  simp only [move, near, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  split <;> split <;> split <;> constructor <;> intro h <;> omega

def frame (p : Cell) : G ≃g G where
  toFun := move p
  invFun := unmove p
  left_inv := by rintro ⟨r,c⟩; simp only [move,unmove]; split <;> apply Prod.ext <;> dsimp <;> omega
  right_inv := by rintro ⟨r,c⟩; simp only [move,unmove]; split <;> apply Prod.ext <;> dsimp <;> omega
  map_rel_iff' := by intro u v; exact adjacent.trans ((move_near p u v).trans adjacent.symm)

@[simp] theorem frame_origin (p : Cell) : frame p origin=p := by
  obtain ⟨r,c⟩ := p
  change move _ _=_
  simp [move,origin]

theorem fix_conj (f e : G ≃g G) {p : Cell} (h : FixedStar f (e p)) :
    FixedStar ((e.trans f).trans e.symm) p := by
  constructor
  · change e.symm (f (e p)) = p
    rw [h.1]; exact e.symm_apply_apply p
  · intro u hu
    change e.symm (f (e u)) = u
    rw [h.2 _ (map_near e hu)]; exact e.symm_apply_apply u

theorem propagate (f : G ≃g G) {p q : Cell} (h : FixedStar f p) (hq : q ∈ near p) :
    FixedStar f q := by
  let e := frame p
  have ho : e origin=p := frame_origin p
  have h0 : FixedStar f (e origin) := ho.symm ▸ h
  have hq0 : e.symm q ∈ near origin := by
    have hn := map_near e.symm (ho.symm ▸ hq : q∈near (e origin))
    simpa using hn
  have he := propagate_origin _ (fix_conj f e h0) hq0
  have heq (x : Cell) (hx : ((e.trans f).trans e.symm) (e.symm x) = e.symm x) :
      f x=x := by
    change e.symm (f (e (e.symm x)))=e.symm x at hx
    simpa using e.symm.injective hx
  refine ⟨heq q he.1,?_⟩
  exact fun x hx => heq x (he.2 _ (map_near e.symm hx))

end PolyiamondLower

namespace PolyiamondLower
open OMA.S_oeis_a392363

private theorem row_fixed (f : G ≃g G) {r c : ℤ} (h : FixedStar f (r,c)) :
    ∀ t, FixedStar f (r,c+t) := by
  intro t
  induction t using Int.induction_on with
  | zero => simpa using h
  | succ n ih =>
    apply propagate f ih
    dsimp [near]; simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    exact Or.inr (Or.inl ⟨trivial,by omega⟩)
  | pred n ih =>
    apply propagate f ih
    dsimp [near]; simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    exact Or.inl ⟨trivial,by omega⟩

theorem all_fixed (f : G ≃g G) (h : FixedStar f origin) (p : Cell) : f p=p := by
  have row (r c : ℤ) (hc : FixedStar f (r,c)) : ∀ u, FixedStar f (r,u) := by
    intro u
    simpa only [show c+(u-c)=u by omega] using row_fixed f hc (u-c)
  have all_rows (r : ℤ) : ∀ u, FixedStar f (r,u) := by
    induction r using Int.induction_on with
    | zero => exact row 0 0 h
    | succ n ih =>
      apply row _ (-n)
      apply propagate f (ih (-n))
      dsimp [near]; simp
    | pred n ih =>
      apply row _ (n+1)
      apply propagate f (ih (n+1))
      dsimp [near]; simp
  exact (all_rows p.1 p.2).1

theorem determined (f g : G ≃g G) (at0 : f origin=g origin)
    (hn : ∀ x∈near origin, f x=g x) : f=g := by
  have hf : FixedStar (f.trans g.symm) origin := by
    refine ⟨?_,?_⟩
    · change g.symm (f origin)=origin
      rw [at0]; exact g.symm_apply_apply origin
    · intro u hu
      change g.symm (f u)=u
      rw [hn u hu]; exact g.symm_apply_apply u
  apply RelIso.ext
  intro x
  have hx := all_fixed _ hf x
  change g.symm (f x)=x at hx
  simpa using congrArg g hx
end PolyiamondLower

namespace PolyiamondLower
open OMA.S_oeis_a392363
open A392363Cube

def onGrid (f : lattice ≃g lattice) : G ≃g G := (cubeIso.symm.trans f).trans cubeIso

def turns (i : ℕ) : G ≃g G := onGrid (rule i 0 0)

theorem turns_complete :
    ∀ u∈near origin, ∀ v∈near origin, ∀ w∈near origin, u≠v → u≠w → v≠w →
    ∃ i∈Finset.range 6, turns i (0,-1)=u ∧ turns i (0,1)=v ∧ turns i (1,0)=w := by
  decide +kernel

theorem turns_fix_origin : ∀ i∈Finset.range 6, turns i origin=origin := by decide +kernel

theorem onGrid_injective {f g : lattice ≃g lattice} (h : onGrid f=onGrid g) : f=g := by
  apply RelIso.ext
  intro p
  have hp := congrArg (fun e : G ≃g G => e (cubeIso p)) h
  change cubeIso (f (cubeIso.symm (cubeIso p))) = cubeIso (g (cubeIso.symm (cubeIso p))) at hp
  simpa using hp

theorem zero_stabilizer (f : lattice ≃g lattice) (hz : f zeroPt=zeroPt) :
    ∃ i∈Finset.range 6, f=rule i 0 0 := by
  let g := onGrid f
  have hg : g origin=origin := by
    change cubeIso (f zeroPt)=origin
    rw [hz]; rfl
  have images (x : Cell) (hx : x∈near origin) : g x∈near origin := hg ▸ map_near g hx
  obtain ⟨i,hi,ha,hb,hc⟩ := turns_complete _ (images (0,-1) (by decide)) _
    (images (0,1) (by decide)) _ (images (1,0) (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
  refine ⟨i,hi,onGrid_injective (determined g (turns i) (hg.trans (turns_fix_origin i hi).symm) ?_)⟩
  intro x hx
  change x∈({(0,-1),(0,1),(1,0)} : Finset Cell) at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ha.symm
  · exact hb.symm
  · exact hc.symm

def centre (p : Plane) : lattice ≃g lattice :=
  if height p.val=0 then shift p.val.1 p.val.2.1 else
    flip.trans (shift (p.val.1-1) p.val.2.1)

@[simp] theorem centre_zero (p : Plane) : centre p zeroPt=p := by
  obtain ⟨⟨x,y,z⟩,hp⟩ := p
  change x+y+z=0 ∨ x+y+z=1 at hp
  unfold centre
  split
  · apply Subtype.ext
    change (0+x,0+y,0-x-y)=(x,y,z)
    simp only [height] at *
    simp only [Prod.mk.injEq]; omega
  · apply Subtype.ext
    change (1+(x-1),0+y,0-(x-1)-y)=(x,y,z)
    simp only [height] at *
    simp only [Prod.mk.injEq]; omega

def pose (i : ℕ) (u v : Plane) : lattice ≃g lattice :=
  ((centre u).symm.trans (rule i 0 0)).trans (centre v)

theorem pose_complete (f : lattice ≃g lattice) (u : Plane) :
    ∃ i∈Finset.range 6, f=pose i u (f u) := by
  let h := ((centre u).trans f).trans (centre (f u)).symm
  have h0 : h zeroPt=zeroPt := by
    change (centre (f u)).symm (f (centre u zeroPt))=zeroPt
    rw [centre_zero]; exact (centre (f u)).injective (by simp)
  obtain ⟨i,hi,he⟩ := zero_stabilizer h h0
  refine ⟨i,hi,?_⟩
  apply RelIso.ext
  intro x
  have hx := congrArg (fun e : lattice ≃g lattice => centre (f u) (e ((centre u).symm x))) he
  change centre (f u) ((centre (f u)).symm (f (centre u ((centre u).symm x)))) = _ at hx
  change f x = centre (f u) (rule i 0 0 ((centre u).symm x))
  simpa only [RelIso.apply_symm_apply] using hx
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

def oriented (i : ℕ) (turnOver : Bool) : lattice ≃g lattice :=
  if turnOver then (rule i 0 0).trans flip else rule i 0 0

theorem affine_complete (f : lattice ≃g lattice) :
    ∃ i∈Finset.range 6, ∃ b a d, f=(oriented i b).trans (shift a d) := by
  let p := f zeroPt
  have hzero : (f.trans (centre p).symm) zeroPt=zeroPt := by
    apply (centre p).injective
    change centre p ((centre p).symm p) = centre p zeroPt
    simp
  obtain ⟨i,hi,h⟩ := zero_stabilizer _ hzero
  have hx (q : Plane) : f q=centre p (rule i 0 0 q) := by
    have hq := congrArg (fun g : lattice ≃g lattice => centre p (g q)) h
    change centre p ((centre p).symm (f q)) = _ at hq
    simpa using hq
  by_cases hh : height p.val=0
  · refine ⟨i,hi,false,p.val.1,p.val.2.1,?_⟩
    apply RelIso.ext
    intro q
    change f q = shift p.val.1 p.val.2.1 (rule i 0 0 q)
    simpa only [centre,if_pos hh] using hx q
  · refine ⟨i,hi,true,p.val.1-1,p.val.2.1,?_⟩
    apply RelIso.ext
    intro q
    change f q = (flip.trans (shift (p.val.1-1) p.val.2.1)) (rule i 0 0 q)
    simpa only [centre,if_neg hh] using hx q

def slot (M skew : ℕ) (offset : ℤ) (p : Plane) : ℕ :=
  2*((p.val.1+(skew:ℤ)*p.val.2.1+offset)%(M:ℤ)).toNat+(height p.val).toNat

theorem shift_slot (M skew : ℕ) (hM : 0<M) (a d : ℤ) :
    ∃ off < M, ∀ q, slot M skew 0 (shift a d q) = slot M skew (off:ℤ) q := by
  let w := (a+(skew:ℤ)*d)%(M:ℤ)
  have h0 : 0≤w := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  have hlt : w<(M:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hM)
  refine ⟨w.toNat,by omega,?_⟩
  intro q
  obtain ⟨⟨x,y,z⟩,hq⟩ := q
  have eq : x+a+(skew:ℤ)*(y+d) = x+(skew:ℤ)*y+(a+(skew:ℤ)*d) := by ring
  change 2*((x+a+(skew:ℤ)*(y+d)+0)%(M:ℤ)).toNat+((x+a)+(y+d)+(z-a-d)).toNat =
    2*((x+(skew:ℤ)*y+(w.toNat:ℤ))%(M:ℤ)).toNat+(x+y+z).toNat
  rw [add_zero,eq,Int.toNat_of_nonneg h0,show x+a+(y+d)+(z-a-d)=x+y+z by ring]
  simp [w,Int.add_emod]

theorem quotient_complete (M skew : ℕ) (hM : 0<M) (f : lattice ≃g lattice) :
    ∃ i∈Finset.range 6, ∃ b : Bool, ∃ off < M, ∀ q,
      slot M skew 0 (f q)=slot M skew (off:ℤ) (oriented i b q) := by
  obtain ⟨i,hi,b,a,d,rfl⟩ := affine_complete f
  obtain ⟨off,ho,h⟩ := shift_slot M skew hM a d
  exact ⟨i,hi,b,off,ho,fun q => h (oriented i b q)⟩
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

def Supported {α : Type*} (key : α → ℕ) (S : Finset α) (m : ℕ) : Prop :=
  ∀ j, m.testBit j = true → ∃ x∈S, j=6*key x

theorem supported_join {α : Type*} {key : α → ℕ} {S : Finset α} {m v : ℕ}
    (h : Supported key S m) (g : Supported key S v) : Supported key S (m ||| v) := by
  intro j hj
  rw [Nat.testBit_or,Bool.or_eq_true] at hj
  exact hj.elim (h j) (g j)

theorem six_power_sum (l : List ℕ) (h : ∀ j∈l, 6∣j) :
    (l.map (fun j => 2^j)).sum ≡ l.length [MOD 63] := by
  induction l with
  | nil => rfl
  | cons j t ih =>
    obtain ⟨d,hd⟩ := h j (by simp)
    have hpow : 2^j ≡ 1 [MOD 63] := by
      rw [hd,pow_mul]
      simpa only [one_pow] using (show 2^6 ≡ 1 [MOD 63] by decide).pow d
    simpa [Nat.add_comm] using hpow.add (ih (fun k hk => h k (by simp [hk])))

theorem supported_card {α : Type*} {key : α → ℕ} {S : Finset α} {m : ℕ}
    (h : Supported key S m) : m%63≤S.card := by
  have hsub : m.bitIndices.toFinset ⊆ S.image (fun x => 6*key x) := by
    intro j hj
    obtain ⟨x,hx,he⟩ := h j (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj))
    exact Finset.mem_image.mpr ⟨x,hx,he.symm⟩
  have hlen := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hlen
  have eq := six_power_sum m.bitIndices (fun j hj => by
    obtain ⟨x,_,he⟩ := h j (Nat.mem_bitIndices.mp hj);exact ⟨key x,he⟩)
  rw [Nat.sum_map_two_pow_bitIndices] at eq
  exact eq.le.trans ((Nat.mod_le _ _).trans hlen)

def mark (l : List ℕ) : ℕ :=
  l.foldr (fun j a => (2^(6*j)) ||| a) 0

theorem mark_supported {α : Type*} {key : α → ℕ} {S : Finset α} (l : List ℕ)
    (h : ∀ j∈l, ∃ x∈S, j=key x) : Supported key S (mark l) := by
  induction l with
  | nil => simp [mark,Supported]
  | cons a t ih =>
    apply supported_join _ (ih (fun j hj => h j (by simp [hj])))
    intro j hj
    obtain ⟨x,hx,ha⟩ := h a (by simp)
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hj
    exact ⟨x,hx,by rw [←hj,ha]⟩

def routeMask (M skew i : ℕ) (b : Bool) (off : ℕ) (P : List Plane) : ℕ :=
  mark (P.map (fun q => slot M skew (off:ℤ) (oriented i b q)))

theorem covering_mask {M skew : ℕ} (hM : 0<M) (S : Finset Plane) (P : List Plane)
    (f : lattice ≃g lattice) (h : ∀ q∈P, f q∈S) :
    ∃ i∈Finset.range 6, ∃ b : Bool, ∃ off<M,
      Supported (slot M skew 0) S (routeMask M skew i b off P) := by
  obtain ⟨i,hi,b,off,ho,he⟩ := quotient_complete M skew hM f
  refine ⟨i,hi,b,off,ho,mark_supported _ ?_⟩
  intro j hj
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
  exact ⟨f q,h q hq,(he q).symm⟩

end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

def compact : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x::y::ys => if x=y then compact (y::ys) else x::compact (y::ys)

theorem mem_compact (w : ℕ) (xs : List ℕ) : w∈compact xs ↔ w∈xs := by
  induction xs using compact.induct <;> simp_all [compact]

def combine : ℕ → List ℕ → List ℕ → List ℕ
  | 0, x, y => x++y
  | _+1, [], y => y
  | _+1, x, [] => x
  | d+1, x::xs, y::ys =>
    if x≤y then x::combine d xs (y::ys) else y::combine d (x::xs) ys

theorem mem_combine (w d : ℕ) (as bs : List ℕ) : w∈combine d as bs ↔ w∈as ∨ w∈bs := by
  induction d generalizing as bs with
  | zero => simp [combine]
  | succ d ih =>
    cases as <;> cases bs <;> simp [combine]
    split <;> simp [ih] <;> tauto

def pairs : List (List ℕ) → List (List ℕ)
  | x::y::xs => combine (x.length+y.length) x y :: pairs xs
  | l => l

theorem mem_pairs (w : ℕ) (l : List (List ℕ)) : w∈(pairs l).flatten ↔ w∈l.flatten := by
  induction l using pairs.induct <;> simp_all [pairs,mem_combine,or_assoc]

def orderRounds : ℕ → List (List ℕ) → List ℕ
  | 0, xs => xs.flatten
  | _+1, [] => []
  | _+1, [x] => x
  | d+1, x::y::zs => orderRounds d (pairs (x::y::zs))

theorem mem_rounds (w d : ℕ) (l : List (List ℕ)) :
    w∈orderRounds d l ↔ w∈l.flatten := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    rcases l with _|⟨a,_|⟨b,l⟩⟩
    · simp [orderRounds]
    · simp [orderRounds]
    · exact (ih _).trans (mem_pairs w _)

def ordered (l : List ℕ) := orderRounds 16 (l.map fun x => [x])
theorem mem_ordered (w : ℕ) (l : List ℕ) : w∈ordered l ↔ w∈l := by
  rw [ordered,mem_rounds];simp

def options (M skew : ℕ) (P : List Plane) : List ℕ :=
  compact (ordered ((List.range 6).flatMap (fun i =>
    [false,true].flatMap (fun b => (List.range M).map (fun off => routeMask M skew i b off P)))))

theorem option_mem (M skew : ℕ) (P : List Plane) {i off : ℕ} (hi : i<6) (ho : off<M)
    (b : Bool) : routeMask M skew i b off P∈options M skew P := by
  unfold options
  rw [mem_compact,mem_ordered]
  apply List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩
  apply List.mem_flatMap.mpr ⟨b,by cases b <;> simp,?_⟩
  exact List.mem_map.mpr ⟨off,List.mem_range.mpr ho,rfl⟩

def children (k s : ℕ) (row : List ℕ) : List ℕ :=
  row.filterMap fun v => let u:=s ||| v; if u%63≤k then some u else none

def check (k : ℕ) (lookup : ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d+1, id, s =>
    match lookup (node id).1 with
    | none => false
    | some r => (children k s r).zipIdx.all fun p => check k lookup node d ((node id).2+p.2) p.1

theorem check_sound {α : Type*} {key : α → ℕ} {S : Finset α} {k : ℕ} (hk : S.card≤k)
    {lookup : ℕ → Option (List ℕ)} (good : ∀ j r, lookup j=some r → ∃ m∈r, Supported key S m)
    (node : ℕ → ℕ × ℕ) (d id s : ℕ) (hs : Supported key S s) :
    check k lookup node d id s = false := by
  induction d generalizing id s with
  | zero => rfl
  | succ d ih =>
    unfold check
    cases hr : lookup (node id).1 with
    | none => rfl
    | some row =>
      rw [Bool.eq_false_iff]
      intro pass
      obtain ⟨m,hm,valid⟩ := good _ _ hr
      have hu := supported_join hs valid
      have hc : (s ||| m)%63≤k := (supported_card hu).trans hk
      have mem : s ||| m ∈ children k s row :=
        List.mem_filterMap.mpr ⟨m,hm,by simp [hc]⟩
      obtain ⟨w,hw⟩ := List.mem_iff_getElem?.mp mem
      have hp := List.all_eq_true.mp pass (_,w) (List.mk_mem_zipIdx_iff_getElem?.mpr hw)
      have bad := ih ((node id).2+w) (s ||| m) hu
      exact Bool.noConfusion (bad.symm.trans hp)
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

def Cover (S : Finset Plane) (n : ℕ) : Prop :=
  ∀ P : Finset Plane, P.card=n → (lattice.induce (P : Set Plane)).Connected →
    ∃ f : lattice ≃g lattice, ∀ p∈P, f p∈S

instance adjDecision (p q : Plane) : Decidable (lattice.Adj p q) := by
  change Decidable (p≠q ∧ (delta p q ∨ delta q p))
  unfold delta; infer_instance

def chain : List Plane → Bool
  | [] => false
  | [_] => true
  | x::y::t => (y::t).any (fun z => decide (lattice.Adj z x)) && chain (y::t)

theorem chain_ok (p : List Plane) (h : chain p=true) :
    (lattice.induce (p.toFinset : Set Plane)).Connected := by
  induction p using chain.induct with
  | case1 => simp [chain] at h
  | case2 x =>
    have he : [x].toFinset = {x} := by ext v; simp
    rw [he,Finset.coe_singleton,SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top
  | case3 x y t ih =>
    obtain ⟨existsEdge,ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨w,hw,he⟩ := List.any_eq_true.mp existsEdge
    have hy : (lattice.induce ({x} : Set Plane)).Connected := by
      rw [SimpleGraph.induce_singleton_eq_top]; exact SimpleGraph.connected_top
    rw [List.toFinset_cons]
    change (lattice.induce ((insert x (y::t).toFinset : Finset Plane) : Set Plane)).Connected
    rw [Finset.coe_insert,Set.insert_eq,Set.union_comm]
    exact SimpleGraph.connected_induce_union (ih ht).preconnected hy.preconnected
      (List.mem_toFinset.mpr hw) rfl (of_decide_eq_true he)

def growOrder (p seen : List Plane) : List Plane :=
  p.foldl (fun t q => if q ∉ t ∧ t.any (fun u => decide (lattice.Adj u q)) then q::t else t) seen

def spanningOrder (p : List Plane) : List Plane :=
  match p with
  | [] => []
  | x::_ => (growOrder p)^[p.length] [x]

def shape (n : ℕ) (p : List Plane) : Bool :=
  let t:=spanningOrder p
  (p.toFinset.card == n) && ((t.toFinset == p.toFinset) && chain t)

theorem embedded {S : Finset Plane} {n : ℕ} (cover : Cover S n)
    (p : List Plane) (h : shape n p=true) :
    ∃ f : lattice ≃g lattice, ∀ x∈p, f x∈S := by
  have hh := Bool.and_eq_true_iff.mp h
  have ord := Bool.and_eq_true_iff.mp hh.2
  have eq : (spanningOrder p).toFinset=p.toFinset := beq_iff_eq.mp ord.1
  have hc := chain_ok _ ord.2
  rw [eq] at hc
  obtain ⟨f,hf⟩ := cover _ (beq_iff_eq.mp hh.1) hc
  exact ⟨f,fun x hx => hf x (List.mem_toFinset.mpr hx)⟩

theorem cover_img {S : Finset Plane} {n : ℕ} (cover : Cover S n) (g : lattice ≃g lattice) :
    Cover (Img g S) n := by
  intro P hP cP
  obtain ⟨f,hf⟩ := cover P hP cP
  exact ⟨f.trans g,fun x hx => Finset.mem_map.mpr ⟨f x,hf x hx,rfl⟩⟩

theorem certificate_bound {M skew n k : ℕ} (hM : 0<M)
    (A : List Plane) (hA : shape n A=true)
    (P : Array (List Plane)) (hP : P.all (shape n)=true)
    (node : ℕ → ℕ × ℕ) (d : ℕ)
    (pass : check k (fun j => (P[j]?).map (options M skew)) node d 0
      (mark (A.map (slot M skew 0))) = true) (S : Finset Plane) (cover : Cover S n) :
    k<S.card := by
  by_contra! hk
  obtain ⟨f,hf⟩ := embedded cover A hA
  let U := Img f.symm S
  have small : U.card≤k := (Finset.card_map _).le.trans hk
  have contains (x : Plane) (hx : x∈A) : x∈U :=
    Finset.mem_map.mpr ⟨f x,hf _ hx,f.symm_apply_apply x⟩
  have hU : Cover U n := cover_img cover _
  have start : Supported (slot M skew 0) U (mark (A.map (slot M skew 0))) := by
    apply mark_supported
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact ⟨x,contains x hx,rfl⟩
  have good (j : ℕ) (row : List ℕ) (hr : (P[j]?).map (options M skew) = some row) :
      ∃ m∈row, Supported (slot M skew 0) U m := by
    cases he : P[j]? with
    | none => simp [he] at hr
    | some p =>
      simp only [he,Option.map_some,Option.some.injEq] at hr
      subst row
      obtain ⟨hj,eq⟩ := Array.getElem?_eq_some_iff.mp he
      have hp : p∈P := eq ▸ Array.getElem_mem hj
      obtain ⟨g,hg⟩ := embedded hU p (Array.all_eq_true_iff_forall_mem.mp hP p hp)
      obtain ⟨i,hi,b,off,ho,hm⟩ := covering_mask hM U p g hg (skew:=skew)
      exact ⟨_,option_mem _ _ _ (Finset.mem_range.mp hi) ho b,hm⟩
  exact Bool.noConfusion ((check_sound small good node d 0 _ start).symm.trans pass)
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube OMA.S_oeis_a392363

theorem minimum_from_witnesses {n k : ℕ} (S : Finset Plane)
    (hs : S.card≤k) (hc : (lattice.induce (S : Set Plane)).Connected) (hu : Cover S n)
    (lower : ∀ T, Cover T n → k≤T.card) : a n=k := by
  let W := {m | ∃ T : Finset Cell, T.card=m ∧ IsPoly T ∧
    ∀ P : Finset Cell, P.card=n → IsPoly P → ∃ f : G ≃g G, ∀ x∈P, f x∈T}
  have witness : S.card∈W := coverTransport (cubeIso.symm : G ≃g lattice) n S hc hu
  change sInf W=k
  apply le_antisymm ((Nat.sInf_le witness).trans hs)
  obtain ⟨T,ht,ct,ut⟩ := (Nat.sInf_mem (s:=W) ⟨_,witness⟩)
  obtain ⟨U,hU,_,cU⟩ := coverTransport (cubeIso : lattice ≃g G) n T ct ut
  exact (lower U cU).trans (by omega)

theorem shape_bound {n : ℕ} (P : List Plane) (hP : shape n P=true)
    (S : Finset Plane) (c : Cover S n) : n≤S.card := by
  obtain ⟨f,hf⟩ := embedded c P hP
  have hsub : Img f P.toFinset ⊆ S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact hf y (List.mem_toFinset.mp hy)
  have hc := Finset.card_le_card hsub
  have he : P.toFinset.card=n := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hP).1
  simpa only [Img,Finset.card_map,he] using hc

def smallCell (x y t : ℕ) : Plane :=
  ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩

theorem small_bounds (n : ℕ) (hn : 1≤n) (ht : n≤3) (S : Finset Plane) (c : Cover S n) :
    (n^2+2*n+4)/5≤S.card := by
  interval_cases n
  · exact shape_bound [zeroPt] (n:=1) (by decide +kernel) S c
  · exact shape_bound [zeroPt,smallCell 0 0 1] (n:=2) (by decide +kernel) S c
  · exact shape_bound [zeroPt,smallCell 0 0 1,smallCell 1 0 1] (n:=3) (by decide +kernel) S c

end PolyiamondLower

namespace A392363Cube
private def fromMask (V : Array Plane) (m : ℕ) : Finset Plane :=
  ((Finset.univ : Finset (Fin V.size)).filter fun i => m.testBit i.val).image fun i => V[i]

private theorem memMask {V : Array Plane} {m : ℕ} {x : Plane} :
    x ∈ fromMask V m ↔ ∃ i : ℕ, m.testBit i = true ∧ V[i]? = some x := by
  simp only [fromMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i.val,hi,getElem?_pos V _ i.isLt⟩
  · rintro ⟨i,hi,hx⟩
    have hb : i < V.size := by
      by_contra hn
      rw [getElem?_neg V i hn] at hx
      contradiction
    rw [getElem?_pos V i hb] at hx
    exact ⟨⟨i,hb⟩,hi,Option.some.inj hx⟩

private def mkMask : List ℕ → ℕ
  | [] => 0
  | i :: is => (1 <<< i) ||| mkMask is

private theorem bitMask {l : List ℕ} {i : ℕ} : (mkMask l).testBit i = true ↔ i ∈ l := by
  induction l with
  | nil => simp [mkMask]
  | cons j js ih =>
    rw [mkMask,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero, Nat.sub_eq_zero_iff_le]
    rw [← le_antisymm_iff]
    rw [eq_comm (a := j)]

private abbrev IndexPairs := List (ℕ × ℕ)
private def inputMask (T : IndexPairs) : ℕ := mkMask (T.map Prod.fst)
private def imageMask (T : IndexPairs) (m : ℕ) : ℕ :=
  mkMask ((T.filter fun ij => m.testBit ij.1).map Prod.snd)

private theorem subsetBit {m d i : ℕ} (h : m &&& d = m) (hm : m.testBit i = true) :
    d.testBit i = true := by
  have t := congrArg (fun z => Nat.testBit z i) h
  simp only [Nat.testBit_and,hm,Bool.true_and] at t
  exact t

private theorem imageMask_eq {V W : Array Plane} (f : lattice ≃g lattice) (T : IndexPairs)
    (ok : ∀ (ij : ℕ × ℕ), ij ∈ T → ∃ x : Plane, V[ij.1]? = some x ∧ W[ij.2]? = some (f x))
    (m : ℕ) (fits : m &&& inputMask T = m) :
    Img f (fromMask V m) = fromMask W (imageMask T m) := by
  ext y
  change (y ∈ (fromMask V m).map _) ↔ _
  rw [Finset.mem_map,memMask]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,hV⟩ := memMask.mp hx
    obtain ⟨ij,hij,he⟩ := List.mem_map.mp (bitMask.mp (subsetBit fits hi))
    obtain ⟨p,hp,hW⟩ := ok ij hij
    rw [he,hV] at hp
    have e : x = p := Option.some.inj hp
    subst p
    refine ⟨ij.2,bitMask.mpr (List.mem_map.mpr ⟨ij,?_,rfl⟩),hW⟩
    exact List.mem_filter.mpr ⟨hij, he.symm ▸ hi⟩
  · rintro ⟨j,hj,hW⟩
    obtain ⟨ij,hij,he⟩ := List.mem_map.mp (bitMask.mp hj)
    obtain ⟨hij,hi⟩ := List.mem_filter.mp hij
    obtain ⟨x,hV,hWx⟩ := ok ij hij
    rw [he,hW] at hWx
    exact ⟨x,memMask.mpr ⟨ij.1,hi,hV⟩, (Option.some.inj hWx).symm⟩

private theorem fromMask_or (V : Array Plane) (m k : ℕ) :
    fromMask V (m ||| k) = fromMask V m ∪ fromMask V k := by
  ext x
  simp only [memMask,Nat.testBit_or,Bool.or_eq_true,Finset.mem_union]
  constructor
  · rintro ⟨i, hi|hi, hp⟩
    · exact Or.inl ⟨i,hi,hp⟩
    · exact Or.inr ⟨i,hi,hp⟩
  · rintro (⟨i,hi,hp⟩|⟨i,hi,hp⟩)
    · exact ⟨i,Or.inl hi,hp⟩
    · exact ⟨i,Or.inr hi,hp⟩

private theorem fromMask_single {V : Array Plane} {i : ℕ} {x : Plane} (h : V[i]? = some x) :
    fromMask V (1 <<< i) = {x} := by
  ext y
  rw [memMask, Finset.mem_singleton]
  have t : mkMask [i] = 1 <<< i := by simp [mkMask]
  rw [← t]
  simp only [bitMask,List.mem_singleton]
  constructor
  · rintro ⟨j,rfl,hj⟩
    rw [h] at hj
    exact (Option.some.inj hj).symm
  · rintro rfl
    exact ⟨i,rfl,h⟩


private theorem bits_subset {V : Array Plane} {m d : ℕ} (h : m &&& d = m) :
    fromMask V m ⊆ fromMask V d := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := memMask.mp hx
  exact memMask.mpr ⟨i,subsetBit h hi,hx⟩

private theorem fits_add {m d i : ℕ} (h : m &&& d = m) (hi : d.testBit i = true) :
    (m ||| (1 <<< i)) &&& d = m ||| (1 <<< i) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  have t := congrArg (fun x => Nat.testBit x k) h
  simp only [Nat.testBit_and] at t
  have s : (1 <<< i).testBit k = true → d.testBit k = true := by
    have hm : mkMask [i] = 1 <<< i := by simp [mkMask]
    rw [← hm]
    rw [bitMask,List.mem_singleton]
    rintro rfl
    exact hi
  cases b : (1 <<< i).testBit k <;> simp_all

private theorem orListBit {l : List ℕ} {k : ℕ} :
    (l.foldr (· ||| ·) 0).testBit k = true ↔ ∃ m ∈ l, m.testBit k = true := by
  induction l with
  | nil => simp
  | cons m l ih => simp only [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
                   aesop

private abbrev Neighbors := List (ℕ × ℕ)
private def fringe (N : Neighbors) (m : ℕ) : ℕ :=
  ((N.filter fun ij => m.testBit ij.1).map Prod.snd).foldr (· ||| ·) 0

private def NeighborOK (V : Array Plane) (N : Neighbors) (core : ℕ) : Prop :=
  ∀ i p, core.testBit i = true → V[i]? = some p → ∃ nm, (i,nm) ∈ N ∧
    ∀ q : Plane, q.val ∈ rawNear p.val → ∃ j, V[j]? = some q ∧ nm.testBit j = true

private theorem adjacentFringe {V : Array Plane} {N : Neighbors} {core : ℕ} (hn : NeighborOK V N core)
    {m : ℕ} (hm0 : m &&& core = m) {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ j, V[j]? = some y ∧ m.testBit j = false ∧ (fringe N m).testBit j = true := by
  obtain ⟨i,hi,hx⟩ := memMask.mp hx
  obtain ⟨nm,hm,hq⟩ := hn i x (subsetBit hm0 hi) hx
  obtain ⟨j,hj,hbit⟩ := hq y (nearComplete ha)
  refine ⟨j,hj,?_,orListBit.mpr ⟨nm,?_,hbit⟩⟩
  · cases e : m.testBit j
    · rfl
    · exact False.elim (hy (memMask.mpr ⟨j,e,hj⟩))
  · exact List.mem_map.mpr ⟨(i,nm),List.mem_filter.mpr ⟨hm,hi⟩,rfl⟩

private structure Move where
  orientation : ℕ
  dx : ℤ
  dy : ℤ
  pairs : IndexPairs

private def Move.map (r : Move) : lattice ≃g lattice := rule r.orientation r.dx r.dy
private def Move.domain (r : Move) : ℕ := inputMask r.pairs
private def Move.Valid (V W : Array Plane) (r : Move) : Prop :=
  ∀ ij ∈ r.pairs, ∃ x : Plane, V[ij.1]? = some x ∧ W[ij.2]? = some (r.map x)
private def Move.fits (m : ℕ) (r : Move) : Bool := m &&& r.domain == m
private def moveCover (m : ℕ) (rs : List Move) : ℕ :=
  m ||| (rs.map Move.domain).foldr (· ||| ·) 0

private theorem movePick {V : Array Plane} {N : Neighbors} {m core : ℕ} {rs : List Move}
    (hn : NeighborOK V N core) (hm0 : m &&& core = m) (hs : ∀ r ∈ rs, Move.fits m r = true)
    (hc : fringe N m &&& moveCover m rs = fringe N m)
    {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ j, V[j]? = some y ∧ ∃ r ∈ rs, (m ||| (1 <<< j)) &&& r.domain = m ||| (1 <<< j) := by
  obtain ⟨j, hj, hz, hb⟩ := adjacentFringe hn hm0 hx hy ha
  have hp := subsetBit hc hb
  simp only [moveCover,Nat.testBit_or,hz,Bool.false_or,orListBit] at hp
  obtain ⟨d,hd,hbit⟩ := hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  exact ⟨j,hj,r,hr,fits_add (beq_iff_eq.mp (hs r hr)) hbit⟩

private theorem insertMask {V : Array Plane} {m i : ℕ} {y : Plane} (h : V[i]? = some y) :
    fromMask V (m ||| (1 <<< i)) = insert y (fromMask V m) := by
  rw [fromMask_or, fromMask_single h, Finset.union_comm, Finset.singleton_union]

private theorem exactMove {V W : Array Plane} {N : Neighbors} {m core : ℕ} {rs : List Move}
    (hn : NeighborOK V N core) (hm0 : m &&& core = m) (hs : ∀ r ∈ rs, Move.fits m r = true)
    (hc : fringe N m &&& moveCover m rs = fringe N m)
    (hv : ∀ r ∈ rs, Move.Valid V W r)
    {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ j, V[j]? = some y ∧ ∃ r ∈ rs,
       Img r.map (insert y (fromMask V m)) = fromMask W (imageMask r.pairs (m ||| (1 <<< j))) := by
  obtain ⟨j,hj,r,hr,hf⟩ := movePick hn hm0 hs hc hx hy ha
  refine ⟨j,hj,r,hr,?_⟩
  rw [← insertMask hj]
  exact imageMask_eq r.map r.pairs (hv r hr) _ hf


private def checkPair (V W : Array Plane) (r : Move) (ij : ℕ × ℕ) : Bool :=
  match V[ij.1]?, W[ij.2]? with
  | some p, some q => decide (q = r.map p)
  | _, _ => false

private theorem checkMove_sound {V W : Array Plane} {r : Move}
    (h : r.pairs.all (checkPair V W r) = true) : Move.Valid V W r := by
  intro ij hij
  have t := List.all_eq_true.mp h ij hij
  unfold checkPair at t
  cases hs : V[ij.1]? with
  | none => simp [hs] at t
  | some p =>
    cases ht : W[ij.2]? with
    | none => simp [hs,ht] at t
    | some q =>
      simp only [hs,ht,decide_eq_true_eq] at t
      exact ⟨p,rfl,congrArg some t⟩

private def fullMask (k : ℕ) : ℕ := (1 <<< k) - 1

private theorem fullBit {i k : ℕ} : (fullMask k).testBit i = true ↔ i < k := by
  rw [fullMask,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

private def checkNearEntry (V : Array Plane) (i : ℕ) (nm : ℕ) : Bool :=
  match V[i]? with
  | none => false
  | some p => (rawNear p.val).all fun q => (List.range V.size).any fun j =>
      nm.testBit j && (V[j]?.map Subtype.val == some q)

private def checkNear (V : Array Plane) (k : ℕ) (N : Neighbors) : Bool :=
  (List.range k).all fun i => N.any fun ij => (i == ij.1) && checkNearEntry V i ij.2

private theorem checkNear_sound {V : Array Plane} {k : ℕ} {N : Neighbors}
    (h : checkNear V k N = true) : NeighborOK V N (fullMask k) := by
  intro i p hi hp
  have t := List.all_eq_true.mp h i (List.mem_range.mpr (fullBit.mp hi))
  obtain ⟨⟨j,nm⟩,hj,hq⟩ := List.any_eq_true.mp t
  simp only [Bool.and_eq_true,beq_iff_eq] at hq
  obtain ⟨rfl,hq⟩ := hq
  refine ⟨nm,hj,?_⟩
  intro q hq'
  unfold checkNearEntry at hq
  rw [hp] at hq
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp (List.all_eq_true.mp hq q.val hq')
  simp only [Bool.and_eq_true,beq_iff_eq] at hl
  refine ⟨l,?_,hl.1⟩
  cases hl' : V[l]? with
  | none => simp [hl'] at hl
  | some r =>
    have he : r.val = q.val := by simpa [hl'] using hl.2
    exact congrArg some (Subtype.ext he)


private def checkChild (accept : ℕ → Bool) (bound m : ℕ) (r : Move) (j : ℕ) : Bool :=
  let occ := m ||| (1 <<< j)
  let image := imageMask r.pairs occ
  (occ &&& r.domain == occ) && (image &&& bound == image) && accept image

private def checkRow (accept : ℕ → Bool) (N : Neighbors) (bound size m : ℕ)
    (rs : List Move) : Bool :=
  (List.range size).all fun j =>
    if (fringe N m).testBit j && !(m.testBit j) then rs.any (fun r => checkChild accept bound m r j)
    else true

private theorem checkedStep {V W : Array Plane} {N : Neighbors} {m core bound : ℕ}
    {rs : List Move} {accept : ℕ → Bool}
    (hn : NeighborOK V N core) (hm0 : m &&& core = m)
    (hc : checkRow accept N bound V.size m rs = true)
    (hv : ∀ r ∈ rs, Move.Valid V W r)
    {x y : Plane} (hx : x ∈ fromMask V m) (hy : y ∉ fromMask V m)
    (ha : lattice.Adj x y) :
    ∃ r : Move, ∃ t : ℕ, t &&& bound = t ∧ accept t = true ∧
      Img r.map (insert y (fromMask V m)) = fromMask W t := by
  obtain ⟨j,hj,hz,hb⟩ := adjacentFringe hn hm0 hx hy ha
  have jlt : j < V.size := by
    by_contra hn
    rw [getElem?_neg V j hn] at hj
    contradiction
  have h := List.all_eq_true.mp hc j (List.mem_range.mpr jlt)
  simp only [hb,hz,Bool.not_false,Bool.and_self,if_true] at h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  simp only [checkChild,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨r, _, h.1.2, h.2, ?_⟩
  rw [← insertMask hj]
  exact imageMask_eq r.map r.pairs (hv r hr) _ h.1.1

private def findMask (A : Array ℕ) (v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match A[mid]? with
      | none => false
      | some x => if x == v then true else
        if v < x then findMask A v fuel lo mid else findMask A v fuel (mid+1) hi
    else false

private theorem findMask_sound {A : Array ℕ} {v fuel lo hi : ℕ}
    (h : findMask A v fuel lo hi = true) : ∃ i : ℕ, A[i]? = some v := by
  induction fuel generalizing lo hi with
  | zero => simp [findMask] at h
  | succ k ih =>
    unfold findMask at h
    split at h <;> try contradiction
    dsimp only at h
    cases hx : A[(lo + hi) / 2]? with
    | none => simp [hx] at h
    | some x =>
      simp only [hx] at h
      by_cases hv : x = v
      · exact ⟨_,hv ▸ hx⟩
      · simp only [beq_iff_eq, hv, if_false] at h
        split at h <;> exact ih h

private theorem connOne (x : Plane) : (lattice.induce ({x} : Set Plane)).Connected := by
  rw [SimpleGraph.induce_singleton_eq_top]
  exact SimpleGraph.connected_top

private theorem connInsert {S : Finset Plane} {x y : Plane}
    (hc : (lattice.induce (S : Set Plane)).Connected) (hx : x ∈ S) (ha : lattice.Adj x y) :
    (lattice.induce ((insert y S : Finset Plane) : Set Plane)).Connected := by
  rw [Finset.coe_insert,Set.insert_eq,Set.union_comm]
  exact SimpleGraph.connected_induce_union hc.preconnected (connOne y).preconnected hx rfl ha

private def stepAdj (p q : Plane) : Bool :=
  rawNear p.val |>.contains q.val

private theorem stepAdj_sound {p q : Plane} (h : stepAdj p q = true) : lattice.Adj p q := by
  have hm : q.val ∈ rawNear p.val := by simpa [stepAdj] using h
  have hp := p.property
  change height p.val = 0 ∨ height p.val = 1 at hp
  rw [lattice,SimpleGraph.fromRel_adj]
  constructor
  · intro he; subst q
    by_cases hz : height p.val = 0 <;>
      simp only [rawNear,hz,if_pos,if_neg,List.mem_cons,List.mem_nil_iff,or_false,Prod.ext_iff] at hm <;>
      rcases hm with hm|hm|hm <;> omega
  · by_cases hz : height p.val = 0
    · left
      simpa only [rawNear,hz,if_true,List.mem_cons,List.mem_nil_iff,or_false,delta,Prod.ext_iff] using hm
    · right
      simp only [rawNear,hz,if_false,List.mem_cons,List.mem_nil_iff,or_false,delta,Prod.ext_iff] at hm ⊢
      rcases hm with hm|hm|hm
      · exact Or.inl ⟨by omega,hm.2.1.symm,hm.2.2.symm⟩
      · exact Or.inr (Or.inl ⟨hm.1.symm,by omega,hm.2.2.symm⟩)
      · exact Or.inr (Or.inr ⟨hm.1.symm,hm.2.1.symm,by omega⟩)

private def checkConn (W : Array Plane) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | m, [], goal => m == goal
  | m, (i,j) :: rs, goal =>
    match W[i]?, W[j]? with
    | some x, some y => m.testBit i && stepAdj x y && checkConn W (m ||| (1 <<< j)) rs goal
    | _,_ => false

private theorem checkConn_sound {W : Array Plane} {m goal : ℕ} {es : List (ℕ × ℕ)}
    (h : checkConn W m es goal = true) (hc : (lattice.induce (fromMask W m : Set Plane)).Connected) :
    (lattice.induce (fromMask W goal : Set Plane)).Connected := by
  induction es generalizing m with
  | nil =>
    have he : m = goal := by simpa [checkConn] using h
    exact he ▸ hc
  | cons ij es ih =>
    rcases ij with ⟨i,j⟩
    unfold checkConn at h
    split at h
    · rename_i _ _ x y hx hy
      simp only [Bool.and_eq_true] at h
      apply ih h.2
      rw [insertMask hy]
      exact connInsert hc (memMask.mpr ⟨i,h.1.1,hx⟩) (stepAdj_sound h.1.2)
    · contradiction

private theorem connFromZero {W : Array Plane} {x : Plane} (h : W[0]? = some x) :
    (lattice.induce (fromMask W 1 : Set Plane)).Connected := by
  have ht := fromMask_single h
  change fromMask W 1 = {x} at ht
  rw [ht,Finset.coe_singleton]
  exact connOne x

private theorem cardMask_bound (W : Array Plane) (m : ℕ) : (fromMask W m).card ≤ W.size := by
  unfold fromMask
  apply le_trans Finset.card_image_le
  exact le_trans (Finset.card_filter_le _ _) (by simp)

private structure Layer where
  vertices : Array Plane
  cells : ℕ
  masks : ℕ → Prop

private def Layer.core (L : Layer) : ℕ := fullMask L.cells
private def Layer.container (L : Layer) : Finset Plane := fromMask L.vertices L.core
private def Layer.rows (L : Layer) : Set (Finset Plane) :=
  {S | ∃ m : ℕ, L.masks m ∧ m &&& L.core = m ∧ S = fromMask L.vertices m}

private theorem Layer.rowsSub {L : Layer} {S : Finset Plane} (h : S ∈ L.rows) :
    S ⊆ L.container := by
  obtain ⟨m,_,hs,rfl⟩ := h
  exact bits_subset hs

private def CanGrow (A B : Layer) : Prop :=
  ∀ R ∈ A.rows, ∀ x ∈ R, ∀ y ∉ R, lattice.Adj x y →
    ∃ f : lattice ≃g lattice, Img f (insert y R) ∈ B.rows

private theorem canGrowRows {A B : Layer} {N : Neighbors} {ok : ℕ → Bool}
    (hn : NeighborOK A.vertices N A.core)
    (hOk : ∀ t, ok t = true → B.masks t)
    (h : ∀ m, A.masks m → ∃ rs : List Move,
      checkRow ok N B.core A.vertices.size m rs = true ∧
      ∀ r ∈ rs, Move.Valid A.vertices B.vertices r) : CanGrow A B := by
  intro R hr x hx y hy ha
  obtain ⟨m,hm,hm0,rfl⟩ := hr
  obtain ⟨rs,hck,hv⟩ := h m hm
  obtain ⟨r,t,ht,hb,he⟩ := checkedStep hn hm0 hck hv hx hy ha
  exact ⟨r.map,t,hOk t hb,ht,he⟩

private theorem imageBelow {d m : ℕ} {ts : IndexPairs}
    (h : ∀ ij ∈ ts, d.testBit ij.2 = true) : imageMask ts m &&& d = imageMask ts m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases hb : (imageMask ts m).testBit i
  · rfl
  · obtain ⟨ij,hij,rfl⟩ := List.mem_map.mp (bitMask.mp hb)
    rw [h ij (List.mem_filter.mp hij).1]
    rfl

private theorem canGrowFinal {A B : Layer} {N : Neighbors}
    (hn : NeighborOK A.vertices N A.core)
    (hOk : ∀ t, B.masks t)
    (h : ∀ m, A.masks m → ∃ rs : List Move,
      (∀ r ∈ rs, Move.fits m r = true) ∧
      fringe N m &&& moveCover m rs = fringe N m ∧
      ∀ r ∈ rs, Move.Valid A.vertices B.vertices r ∧
        ∀ ij ∈ r.pairs, B.core.testBit ij.2 = true) : CanGrow A B := by
  intro R hr x hx y hy ha
  obtain ⟨m,hm,hm0,rfl⟩ := hr
  obtain ⟨rs,hs,hc,hv⟩ := h m hm
  obtain ⟨j,hj,r,hr,he⟩ := exactMove hn hm0 hs hc (fun r hr => (hv r hr).1) hx hy ha
  exact ⟨r.map,_,hOk _,imageBelow (hv r hr).2,he⟩

set_option maxHeartbeats 450000 in
private theorem layerCover (L : ℕ → Layer) (cap : ℕ)
    (hZero : (L 1).vertices[0]? = some zeroPt)
    (hOne : (L 1).masks 1) (hOneCore : 1 &&& (L 1).core = 1)
    (h : ∀ k, 1 ≤ k → k < cap → CanGrow (L k) (L (k+1)))
    (n : ℕ) (hn : n ≤ cap) (P : Finset Plane) (hp : P.card = n)
    (hc : (lattice.induce (P : Set Plane)).Connected) :
    ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ (L n).container := by
  have one (x : Plane) : ∃ f : lattice ≃g lattice, Img f {x} ∈ (L 1).rows := by
    obtain ⟨f,hf⟩ := transitivePts x
    refine ⟨f,1,hOne,hOneCore,?_⟩
    change Img f {x} = fromMask (L 1).vertices (1 <<< 0)
    rw [fromMask_single hZero]
    simp [Img,hf]
  have grow (R : Finset Plane) (hR : R ∈ (L R.card).rows) (hLt : R.card < cap) :
      ∀ x ∈ R, ∀ y ∉ R, lattice.Adj x y →
        ∃ f : lattice ≃g lattice, Img f (insert y R) ∈ (L (R.card+1)).rows := by
    intro x hx y hy ha
    exact h R.card (Finset.card_pos.mpr ⟨x,hx⟩) hLt R hR x hx y hy ha
  obtain ⟨f,himg⟩ := classify lattice cap (fun k => (L k).rows) one grow hc (hp.symm ▸ hn)
  rw [hp] at himg
  exact ⟨f,fun x hx => Layer.rowsSub himg (Finset.mem_map.mpr ⟨x,hx,rfl⟩)⟩

private def regionLayer (V : Array Plane) (k : ℕ) (D : Set ℕ) : Layer :=
  ⟨V,k,fun m => ∃ g ∈ D, m &&& g = m⟩

private theorem maskTrans {m g d : ℕ} (hm : m &&& g = m) (hg : g &&& d = g) :
    m &&& d = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases hi : m.testBit i
  · rfl
  · rw [subsetBit hg (subsetBit hm hi)]
    rfl

private theorem fringeMono {N : Neighbors} {m g i : ℕ} (hm : m &&& g = m)
    (hi : (fringe N m).testBit i = true) : (fringe N g).testBit i = true := by
  obtain ⟨t,ht,hi⟩ := orListBit.mp hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp,hb⟩ := List.mem_filter.mp hp
  exact orListBit.mpr ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,subsetBit hm hb⟩,rfl⟩,hi⟩

private def coverDomains (rs : List Move) : ℕ := (rs.map Move.domain).foldr (· ||| ·) 0

private theorem growRegions {V W : Array Plane} {k l : ℕ} {S T : Set ℕ} {N : Neighbors}
    (hn : NeighborOK V N (fullMask k))
    (h : ∀ g ∈ S, ∃ rs : List Move,
      (∀ r ∈ rs, Move.fits g r = true) ∧
      fringe N g &&& coverDomains rs = fringe N g ∧
      ∀ r ∈ rs, ∃ t ∈ T, t &&& fullMask l = t ∧ Move.Valid V W r ∧
        ∀ ij ∈ r.pairs, t.testBit ij.2 = true) :
    CanGrow (regionLayer V k S) (regionLayer W l T) := by
  intro R hR x hx y hy ha
  obtain ⟨m,⟨g,hg,hm⟩,hm0,rfl⟩ := hR
  obtain ⟨rs,hs,hc,hv⟩ := h g hg
  obtain ⟨j,hj,_,hb⟩ := adjacentFringe hn hm0 hx hy ha
  have ht := subsetBit hc (fringeMono hm hb)
  obtain ⟨d,hd,hd'⟩ := orListBit.mp ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  obtain ⟨t,ht,ht0,hvalid,himg⟩ := hv r hr
  have hfit : m &&& r.domain = m := maskTrans hm (beq_iff_eq.mp (hs r hr))
  have he := imageMask_eq r.map r.pairs hvalid _ (fits_add hfit hd')
  rw [insertMask hj] at he
  have hb' := imageBelow (m := m ||| (1 <<< j)) himg
  exact ⟨r.map,_,⟨t,ht,hb'⟩,maskTrans hb' ht0,he⟩

private def trimMove (r : Move) (g : ℕ) : Move :=
  { r with pairs := r.pairs.filter fun ij => g.testBit ij.2 }

private theorem trimMove_valid {V W : Array Plane} {r : Move} {g : ℕ}
    (h : Move.Valid V W r) : Move.Valid V W (trimMove r g) := by
  intro ij hij
  exact h ij (List.mem_filter.mp hij).1

private theorem trimMove_bit {r : Move} {g : ℕ} {ij : ℕ × ℕ}
    (h : ij ∈ (trimMove r g).pairs) : g.testBit ij.2 = true :=
  (List.mem_filter.mp h).2

private abbrev Route := ℕ × ℕ
private abbrev RegionRow := ℕ × List Route
private structure Registry where
  count : ℕ
  word : ℕ

private def guardAt (A : Registry) (j : ℕ) : ℕ := (A.word >>> (45*j)) &&& fullMask 45
private def registered (A : Registry) : Set ℕ := {g | ∃ j < A.count, guardAt A j = g}

private def chooseMove (M : Array Move) (B : Registry) (l : ℕ) (rt : Route) : Option (Move × ℕ) :=
  match M[rt.1]? with
  | none => none
  | some r =>
    let t := guardAt B rt.2
    if rt.2 < B.count && t &&& fullMask l == t then some (trimMove r t,t) else none

private theorem chooseMove_sound {V W : Array Plane} {M : Array Move} {B : Registry}
    {l : ℕ} {rt : Route} {r : Move} {t : ℕ}
    (hv : ∀ q ∈ M, Move.Valid V W q)
    (h : chooseMove M B l rt = some (r,t)) :
    t ∈ registered B ∧ t &&& fullMask l = t ∧ Move.Valid V W r ∧
      ∀ ij ∈ r.pairs, t.testBit ij.2 = true := by
  unfold chooseMove at h
  cases hm : M[rt.1]? with
  | none => simp [hm] at h
  | some a =>
    simp only [hm] at h
    split at h
    · rename_i htest
      obtain ⟨eq₁,eq₂⟩ := Prod.mk.inj (Option.some.inj h)
      subst r; subst t
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htest
      exact ⟨⟨rt.2,htest.1,rfl⟩,htest.2,trimMove_valid (hv a (Array.mem_of_getElem? hm)),
        fun _ hi => trimMove_bit hi⟩
    · contradiction

private def gatherMoves (M : Array Move) (B : Registry) (l : ℕ) : List Route → Option (List (Move × ℕ))
  | [] => some []
  | q :: qs => do
    let r ← chooseMove M B l q
    let rs ← gatherMoves M B l qs
    return r :: rs

private theorem gatherMoves_sound {V W : Array Plane} {M : Array Move} {B : Registry}
    {l : ℕ} {qs : List Route} {out : List (Move × ℕ)}
    (hv : ∀ r ∈ M, Move.Valid V W r)
    (h : gatherMoves M B l qs = some out) :
    ∀ rt ∈ out, rt.2 ∈ registered B ∧ rt.2 &&& fullMask l = rt.2 ∧
      Move.Valid V W rt.1 ∧ ∀ ij ∈ rt.1.pairs, rt.2.testBit ij.2 = true := by
  induction qs generalizing out with
  | nil => simp_all [gatherMoves]
  | cons q qs ih =>
    cases hq : chooseMove M B l q with
    | none => simp [gatherMoves,hq] at h
    | some rt =>
      cases hs : gatherMoves M B l qs with
      | none => simp [gatherMoves,hq,hs] at h
      | some rs =>
        simp only [gatherMoves,hq,hs] at h
        change some (rt :: rs) = some out at h
        obtain rfl := Option.some.inj h
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact chooseMove_sound hv hq
        · exact ih hs _ hz

private def checkRegion (M : Array Move) (B : Registry) (l : ℕ) (N : Neighbors) (row : RegionRow) : Bool :=
  match gatherMoves M B l row.2 with
  | none => false
  | some rs =>
    let ds := rs.map (fun x => x.1.domain)
    let f := fringe N row.1
    ds.all (fun d => row.1 &&& d == row.1) && (f &&& ds.foldr (· ||| ·) 0 == f)

private theorem regionRow_sound {V W : Array Plane} {M : Array Move} {B : Registry}
    {N : Neighbors} {l : ℕ} {row : RegionRow}
    (hM : ∀ r ∈ M, Move.Valid V W r) (h : checkRegion M B l N row = true) :
    ∃ rs : List Move, (∀ r ∈ rs, Move.fits row.1 r = true) ∧
      fringe N row.1 &&& coverDomains rs = fringe N row.1 ∧
      ∀ r ∈ rs, ∃ t ∈ registered B, t &&& fullMask l = t ∧ Move.Valid V W r ∧
        ∀ ij ∈ r.pairs, t.testBit ij.2 = true := by
  unfold checkRegion at h
  cases hr : gatherMoves M B l row.2 with
  | none => simp [hr] at h
  | some rs =>
    simp only [hr,Bool.and_eq_true,beq_iff_eq,List.all_map] at h
    refine ⟨rs.map Prod.fst,?_,?_,?_⟩
    · intro r hr
      obtain ⟨rt,ht,rfl⟩ := List.mem_map.mp hr
      exact List.all_eq_true.mp h.1 _ ht
    · simpa only [coverDomains,List.map_map,Function.comp_def] using h.2
    · intro r hr'
      obtain ⟨rt,ht,rfl⟩ := List.mem_map.mp hr'
      exact ⟨rt.2,gatherMoves_sound hM hr rt ht⟩

private def checkShard (M : Array Move) (A B : Registry) (l : ℕ) (N : Neighbors)
    (o : ℕ) (rows : List (List Route)) : Bool :=
  (List.range 16).all fun j =>
    if 16*o+j < A.count then
      match rows[j]? with
      | some rs => checkRegion M B l N (guardAt A (16*o+j),rs)
      | none => false
    else true

set_option maxHeartbeats 450000 in
private theorem checkRegions_sound {V W : Array Plane} {N : Neighbors} {k l : ℕ}
    {M : Array Move} {A B : Registry} {parts : ℕ → List (List Route)}
    (hn : checkNear V k N = true)
    (hM : M.all (fun r => r.pairs.all (checkPair V W r)) = true)
    (hparts : ∀ o, 16*o < A.count → checkShard M A B l N o (parts o) = true) :
    CanGrow (regionLayer V k (registered A)) (regionLayer W l (registered B)) := by
  apply growRegions (checkNear_sound hn)
  rintro g ⟨i,hi,rfl⟩
  have he : 16*(i/16)+i%16 = i := by omega
  have ho : 16*(i/16)<A.count := by omega
  have h := List.all_eq_true.mp (hparts (i/16) ho) (i%16) (List.mem_range.mpr (by omega))
  rw [he, if_pos hi] at h
  cases hr : (parts (i/16))[i%16]? with
  | none => simp [hr] at h
  | some rs =>
    simp only [hr] at h
    exact regionRow_sound (fun r hr => checkMove_sound (Array.all_eq_true_iff_forall_mem.mp hM _ hr)) h

private theorem cardCore (V : Array Plane) (k : ℕ) :
    (fromMask V (fullMask k)).card ≤ k := by
  unfold fromMask
  refine le_trans Finset.card_image_le (le_trans ?_ (Finset.card_range k).le)
  apply Finset.card_le_card_of_injOn (fun i : Fin V.size => i.val)
  · intro i hi
    exact Finset.mem_range.mpr (fullBit.mp (Finset.mem_filter.mp hi).2)
  · intro i _ j _ he
    exact Fin.ext he

private theorem containerEvidence (V : Array Plane) (k : ℕ) (D : Set ℕ) (bs : List (ℕ × ℕ))
    {x : Plane} (hx : V[0]? = some x) (ht : checkConn V 1 bs (fullMask k) = true) :
    (regionLayer V k D).container.card ≤ k ∧
      (lattice.induce ((regionLayer V k D).container : Set Plane)).Connected :=
  ⟨cardCore V k,checkConn_sound ht (connFromZero hx)⟩

private theorem coverFromLayers (L : ℕ → Layer) (cap : ℕ)
    (hZero : (L 1).vertices[0]? = some zeroPt) (hOne : (L 1).masks 1)
    (hOneCore : 1 &&& (L 1).core = 1)
    (hg : ∀ k, 1 ≤ k → k < cap → CanGrow (L k) (L (k + 1)))
    (ht : ∀ n : ℕ, 2 ≤ n → n ≤ cap →
      (L n).container.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
        (lattice.induce ((L n).container : Set Plane)).Connected) :
    ∀ n : ℕ, 2 ≤ n → n ≤ cap →
      ∃ S : Finset Plane, S.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      (lattice.induce (S : Set Plane)).Connected ∧
      ∀ P : Finset Plane, P.card = n → (lattice.induce (P : Set Plane)).Connected →
        ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ S := by
  intro n hn hcap
  exact ⟨(L n).container,(ht n hn hcap).1,(ht n hn hcap).2,
    layerCover L cap hZero hOne hOneCore hg n hcap⟩
private def packedPairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, w => (w%64,(w >>> 6)%1024) :: packedPairs n (w >>> 16)

private def v1 : Array Plane := #[⟨(0,0,0),by decide⟩, ⟨(0,0,1),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(1,0,0),by decide⟩]

private def b1 : Registry := ⟨1, 0x1⟩

private def m1 : Array Move := #[⟨0,0,0,packedPairs 2 0x430000⟩, ⟨2,0,0,packedPairs 2 0x420000⟩, ⟨4,0,0,packedPairs 2 0x410000⟩]

private def n1 : Neighbors := [(0,14)]

private def x1_0 : List (List Route) := [packedPairs 3 0x200010000]

private def parts1 : ℕ → List (List Route)
  | 0 => x1_0
  | _ => []

private def L1 : Layer := regionLayer v1 1 (registered b1)

private def v2 : Array Plane := #[⟨(0,0,0),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(0,0,1),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,0,(-1)),by decide⟩]

private def b2 : Registry := ⟨1, 0x3⟩

private def m2 : Array Move := #[⟨0,0,0,packedPairs 3 0x4300810000⟩, ⟨1,0,0,packedPairs 3 0x4200810000⟩, ⟨6,0,0,packedPairs 3 0x4400010080⟩, ⟨7,0,0,packedPairs 3 0x4500010080⟩]

private def n2 : Neighbors := [(0,14), (1,49)]

private def x2_0 : List (List Route) := [packedPairs 4 0x3000200010000]

private def parts2 : ℕ → List (List Route)
  | 0 => x2_0
  | _ => []

private def tree2 : List (ℕ × ℕ) := [(0,1)]

private def L2 : Layer := regionLayer v2 2 (registered b2)

private def v3 : Array Plane := #[⟨(0,0,0),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨((-1),1,0),by decide⟩, ⟨(0,0,1),by decide⟩, ⟨(0,1,(-1)),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,0,(-1)),by decide⟩]

private def b3 : Registry := ⟨1, 0x7⟩

private def m3 : Array Move := #[⟨0,1,0,packedPairs 5 0x840003010200c10040⟩, ⟨5,1,0,packedPairs 5 0x50104008200c10040⟩, ⟨8,0,1,packedPairs 5 0x8701060042000100c0⟩]

private def n3 : Neighbors := [(0,22), (1,41), (2,193)]

private def x3_0 : List (List Route) := [packedPairs 5 0x10002004200800040]

private def parts3 : ℕ → List (List Route)
  | 0 => x3_0
  | _ => []

private def tree3 : List (ℕ × ℕ) := [(0,2), (0,1)]

private def L3 : Layer := regionLayer v3 3 (registered b3)

private def v4 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(0,0,0),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,0,(-2)),by decide⟩]

private def b4 : Registry := ⟨3, 0x78000000000360000000000f⟩

private def m4 : Array Move := #[⟨0,-1,1,packedPairs 5 0xca0144008300420001⟩, ⟨0,0,0,packedPairs 7 0x87004601840143010200c10000⟩, ⟨1,-1,2,packedPairs 5 0xcb0144004300820001⟩, ⟨1,0,1,packedPairs 6 0x46000501840103014200c1⟩, ⟨3,0,2,packedPairs 5 0xc90044014300820001⟩, ⟨3,1,1,packedPairs 5 0x801040183014200c1⟩, ⟨6,1,1,packedPairs 7 0x4b008a0109000400c301410180⟩, ⟨9,0,0,packedPairs 7 0x8901880105000300c201410040⟩]

private def n4 : Neighbors := [(0,200), (1,28), (2,290), (3,515), (4,3074)]

private def x4_0 : List (List Route) := [packedPairs 6 0x700c70047008100410141, packedPairs 6 0xc601060146010100c10141, packedPairs 6 0x14500040143000200000141]

private def parts4 : ℕ → List (List Route)
  | 0 => x4_0
  | _ => []

private def tree4 : List (ℕ × ℕ) := [(0,3), (3,1), (1,4), (1,2)]

private def L4 : Layer := regionLayer v4 5 (registered b4)

private def v5 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨((-1),1,0),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨(0,0,0),by decide⟩, ⟨(0,2,(-2)),by decide⟩, ⟨(1,(-1),0),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,0,(-2)),by decide⟩]

private def b5 : Registry := ⟨6, 0xf20000000006d000000000358000000000f4000000000760000000002f⟩

private def m5 : Array Move := #[⟨0,1,0,packedPairs 10 0x89004800070246020501c401830142010100c0⟩, ⟨1,0,2,packedPairs 8 0x18e008c004902060105014400c30000⟩, ⟨2,1,0,packedPairs 10 0x4d000b008901460205010400c3024201c10180⟩, ⟨3,0,2,packedPairs 8 0x8c018a0049010500030202014100c0⟩, ⟨4,2,0,packedPairs 9 0x4e000c018901460105020400c301c10080⟩, ⟨5,2,0,packedPairs 9 0xc004a0189010501c400830142020100c0⟩, ⟨6,1,2,packedPairs 8 0x10c01ca0248004600c5014301820200⟩, ⟨8,1,2,packedPairs 8 0x1ce024d010c018600c5020300420140⟩, ⟨9,1,0,packedPairs 9 0x14c024b01c900c501840203000200810100⟩]

private def n5 : Neighbors := [(0,38), (1,641), (2,1281), (3,112), (4,2568), (5,4105), (6,24584)]

private def x5_0 : List (List Route) := [packedPairs 7 0x8300c30140010000c003400240, packedPairs 6 0x14802c801c0018003800240, packedPairs 7 0x20000050045028202c203420382, packedPairs 7 0x2020044000402c0028003800340, packedPairs 7 0x2070302034201060206030603c2, packedPairs 7 0xc10081010200c2014203420242]

private def parts5 : ℕ → List (List Route)
  | 0 => x5_0
  | _ => []

private def tree5 : List (ℕ × ℕ) := [(0,5), (0,2), (0,1), (5,3), (3,6), (3,4)]

private def L5 : Layer := regionLayer v5 7 (registered b5)

private def v6 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(0,2,(-2)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,0,(-3)),by decide⟩]

private def b6 : Registry := ⟨16, 0x1f4000000000f60000000006f00000000036a000000001ae000000000d64000000003f0000000001ea000000000ee000000000764000000002f80000000017a000000000bc8000000004f40000000017c000000000bd⟩

private def m6 : Array Move := #[⟨0,-1,0,packedPairs 9 0x2520190008e028901c8014600c500440003⟩, ⟨0,-1,1,packedPairs 11 0x251014f004d02c9020801c70186010500c400830002⟩, ⟨0,0,0,packedPairs 13 0x10c00cb004a030902c802870246020501c40183014200810000⟩, ⟨2,0,-1,packedPairs 9 0x920190024e00c901c80047000602850143⟩, ⟨2,0,0,packedPairs 13 0x4d030c028b0109020800c7008602c501c40183000202410140⟩, ⟨2,1,-1,packedPairs 10 0x91000f020902c801c701860305028402430142⟩, ⟨3,0,2,packedPairs 11 0xcd030c02cb020a0047028501c40143000202410180⟩, ⟨3,0,3,packedPairs 11 0x150024e010d004901c800c7000602c5020401830082⟩, ⟨5,2,0,packedPairs 11 0x28d010c020b02ca004800c501c40003014200810180⟩, ⟨6,1,2,packedPairs 12 0x50010f024b0008008700c60145018401c30202028102c0⟩, ⟨6,2,2,packedPairs 10 0xd2011101d0028e008901880206024502c30301⟩, ⟨7,1,-1,packedPairs 10 0xd0020e024b000800460185014401c302c10280⟩, ⟨7,2,-1,packedPairs 11 0xd20051021000090188014701c6024402c302820300⟩, ⟨8,1,2,packedPairs 12 0x30f004e008b0148024702860005018401c302c200c10200⟩, ⟨9,1,-1,packedPairs 11 0x210030f00ce0188024702c60005014401c302820041⟩, ⟨10,-2,2,packedPairs 10 0x29002ce008b01480185000401c30042020100c0⟩, ⟨10,-2,3,packedPairs 11 0x29202d0004f01490188000701c60084020300c20100⟩]

private def n6 : Neighbors := [(0,3088), (1,6176), (2,8336), (3,304), (4,13), (5,16394), (6,896), (7,32836), (8,65608), (9,393280)]

private def x6_0 : List (List Route) := [packedPairs 8 0x146018609cd04cd050d060d080d054d, packedPairs 8 0x8cd03cd03c408c40704054404040484, packedPairs 8 0x148014f020f03820302068206020342, packedPairs 8 0x14b018b054204c209c2080206020502, packedPairs 8 0x20b030b05c205820a02084206420502, packedPairs 7 0x3470507024402c4028405040344, packedPairs 7 0x2d00050070206c20a8208020742, packedPairs 6 0x9028900c1000102810081, packedPairs 8 0x7c207820ac204ce088e03ce044e06ce, packedPairs 7 0xb020802060e090e048e074e044e, packedPairs 8 0x8cc088c09cc08c208820a8209c20902, packedPairs 7 0x4402c4070c06cc080c074c0a8c, packedPairs 8 0x94a098a0a0a0aca098209420ac20a02, packedPairs 8 0xac501c0014001000b020a420a0209c2, packedPairs 7 0x8050b05048c044c060c074c090c, packedPairs 8 0xac20103014301c30a0509c50b050a45]

private def parts6 : ℕ → List (List Route)
  | 0 => x6_0
  | _ => []

private def tree6 : List (ℕ × ℕ) := [(0,4), (4,2), (4,3), (2,7), (3,8), (3,5), (7,6), (5,1), (6,9)]

private def L6 : Layer := regionLayer v6 10 (registered b6)

private def v7 : Array Plane := #[⟨(0,1,(-1)),by decide⟩, ⟨(0,1,0),by decide⟩, ⟨(0,2,(-2)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨((-1),1,0),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨(0,0,0),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,0,(-3)),by decide⟩]

private def b7 : Registry := ⟨45, 0x1fc000000000fa2000000007b04000000037c000000001bc400000000de0800000006d500000000369800000001ae100000000d64800000006b0c00000001f8800000000fc1000000007aa000000003d3000000001dc200000000ec900000000761800000003784000000017c800000000be1000000005ea000000002f300000000179200000000bc5000000005e1800000002ba4000000015c600000000acd000000005658000000027a4000000013ca000000009e3000000004ea8000000027340000000138e000000008eb0000000035580000000178c000000009d6000000004af000000000f6800000000774000000003ae000000001cf⟩

private def m7 : Array Move := #[⟨0,1,0,packedPairs 13 0x2d501930091000f038c030b028a024901c80147010600c40042⟩, ⟨0,1,1,packedPairs 14 0x2540152000e03cc034b030a02c9020801c70186010500c300820040⟩, ⟨0,2,0,packedPairs 14 0x292008f004e03cb038a0348030702c60245020401c3018201410100⟩, ⟨1,1,3,packedPairs 14 0x25502120090000d03cc030b034a02c9014801c70106018500c10040⟩, ⟨1,2,2,packedPairs 12 0x3520190004d038b03ca02880307024602c5014301c10100⟩, ⟨2,1,0,packedPairs 13 0x970016019502d300cc01cb0049030801470106038402830242⟩, ⟨2,1,1,packedPairs 14 0x14024e020b00ca0089034801c70186004503c4030302c201410100⟩, ⟨2,2,0,packedPairs 14 0x9600540152020c034b01ca018903c8030702c60105038302810240⟩, ⟨3,1,3,packedPairs 13 0x25300d20090014b030801c70106004503c4034302c202010180⟩, ⟨4,3,1,packedPairs 13 0x15035202d0024d00cb020a008901c700460185014303010100⟩, ⟨4,4,0,packedPairs 14 0x97005503d2020c01cb034a018901480307010602c5028303810240⟩, ⟨4,4,1,packedPairs 12 0x950053024e020b01c80347018601440303010203c102c0⟩, ⟨5,3,1,packedPairs 12 0x13031202d0014a00c801c7004601050203008203410180⟩, ⟨5,4,0,packedPairs 14 0x5303920091014b028a01c803070106024502040343018203c102c0⟩, ⟨5,4,1,packedPairs 12 0x550254009303d2014c01cb030a010902080347018602c5⟩, ⟨6,1,3,packedPairs 12 0x920210028f030e034d000a004700c501030142018101c0⟩, ⟨6,2,3,packedPairs 16 0x1530291038f03ce000c004b008a00c90108018701c60205024402c303020340⟩, ⟨6,3,2,packedPairs 14 0xd6015502140293004c010b018a01c9024802c703060345038203c0⟩, ⟨7,2,0,packedPairs 14 0xd50213029003ce038d004b0188010701c6014502c3034202410300⟩, ⟨8,1,4,packedPairs 11 0x15703160354010c004b018a01c90008008700c60205⟩, ⟨8,2,2,packedPairs 13 0x39402d2035000ce020d024a02890107014603050043018101c0⟩, ⟨8,2,3,packedPairs 16 0x2970396015503d4024c010b02ca03090048018701c603450004008300c20200⟩, ⟨8,3,2,packedPairs 14 0x295015300cf020e024b0389010802c7030603c50044018301c20340⟩, ⟨9,3,0,packedPairs 14 0x21300d10390014e028d018802c7034603c50044010301c202410300⟩, ⟨10,-1,3,packedPairs 12 0x29703150353010b01490188004701c600830202000100c0⟩, ⟨10,0,2,packedPairs 14 0x39503d3020e00cd024b028902c801070306014501830342004101c0⟩, ⟨11,-1,3,packedPairs 12 0x355031300120291018b008a02090108004701c600c50142⟩, ⟨11,0,2,packedPairs 13 0x3d502140393005202cb018a034902480107030601c502820140⟩]

private def n7 : Neighbors := [(0,138), (1,73729), (2,280), (3,16389), (4,163844), (5,263296), (6,2432), (7,97), (8,524356), (9,7168), (10,1049120), (11,2097728), (12,12583424)]

private def x7_0 : List (List Route) := [packedPairs 7 0x1002119212121b92169210d21112, packedPairs 8 0xf821ac211571097165711d71b5710d7, packedPairs 7 0x10021110121016901b9010d01190, packedPairs 7 0x10c8120210c21b82168211821102, packedPairs 9 0xf008f0a8f0606080606460f0607061786, packedPairs 9 0x1b0418c4184400c602c6018601060c860706, packedPairs 9 0xa8c0a860c860b860b030ac30a830c830b83, packedPairs 9 0x148701460646145409d40e5404d405540514, packedPairs 9 0x18421b0218c200c90c89070902c901890109, packedPairs 8 0xbc61a060d520dd20e5216120d9210d2, packedPairs 7 0x100612161116119616961b9610d6, packedPairs 8 0xbcb1a0b0d900e5016100d500dd010d0, packedPairs 9 0x184d1b0d18cd02c30183010300c30c830703, packedPairs 8 0xb150cd5088d154d0a0d094d110d18cd, packedPairs 8 0xb010cc1155918d909590a1911190899, packedPairs 9 0x148a064901491459055904d909d905190e59]

private def x7_1 : List (List Route) := [packedPairs 7 0x15800581a900f500fd010900ed0, packedPairs 7 0x1090843068317c3070307430ec3, packedPairs 8 0x19d00fd009ca194a0a4a120a0a0a15ca, packedPairs 9 0xa980018009808030643060317830f030703, packedPairs 7 0x19800980c900c100cd00d500ed0, packedPairs 8 0x19c10fc115d919590a590a19121909d9, packedPairs 7 0x505071017d00690085007500ed0, packedPairs 9 0x80002d004d0135002500290039008500d50, packedPairs 8 0xb100cd0088a18ca094a110a0a0a154a, packedPairs 7 0x19a009a0c950d550c150cd50ed5, packedPairs 8 0xcc60b0618db095b155b089b111b0a1b, packedPairs 7 0x11c716c710430e831a430f030ec3, packedPairs 7 0x49014910810f411a810fc10ec1, packedPairs 7 0x10c310c7110711871b8716871207, packedPairs 8 0x65517550650175005d007d007500ed0, packedPairs 9 0x61517150210049012d001d00290031007d0]

private def x7_2 : List (List Route) := [packedPairs 8 0xd060b4618d11911195118911b911bd1, packedPairs 7 0x500071517d5085506950ed50755, packedPairs 9 0x124713ca148a1803174317031a43178317c3, packedPairs 9 0x1981148a059513d50455091503550e1503d5, packedPairs 8 0x1a51090a08ca190a118a094a0a4a158a, packedPairs 9 0x6101710049512d5021507d5029501d50315, packedPairs 9 0x12c51285140514c0134012c0128014001300, packedPairs 9 0xa90178305551395041508d50dd503550395, packedPairs 9 0x80504d5135502d508550d55025502950395, packedPairs 8 0xbce1a0e0e5516150d9510d50d550dd5, packedPairs 8 0x1a430a5515950955191508d511950915, packedPairs 9 0x1440099514d50815181508551055079507d5, packedPairs 8 0x130851089108d109d110d115111891]

private def parts7 : ℕ → List (List Route)
  | 0 => x7_0
  | 1 => x7_1
  | 2 => x7_2
  | _ => []

private def tree7 : List (ℕ × ℕ) := [(0,7), (0,3), (0,1), (7,5), (7,6), (3,2), (5,10), (6,11), (6,8), (2,4), (10,9), (9,12)]

private def L7 : Layer := regionLayer v7 13 (registered b7)

private def v8 : Array Plane := #[⟨(0,3,(-3)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,1,(-5)),by decide⟩]

private def b8 : Registry := ⟨112, 0x6d6800000002eb40000000175840000000bab000000005cb800000002e328000000171340000000a9f0000000054e500000002a32c00000013da000000009bd000000004d78000000026b480000001356400000009a9a00000004c6d0000000262e80000001313c0000000989b00000003f6000000001eb400000000f584000000072d200000002f68000000016f400000000b5e000000005ad200000002d4d000000015f400000000ada40000000569a000000029ea000000014f480000000a5b4000000052ba0000000294f000000014a6c00000007e8800000003ed000000001f6100000000ef400000000778400000003af000000001d6900000000eb2800000007534000000039f000000001ce500000000e5d000000007196000000038ba00000001c6f00000000e26c00000006da4000000033d4000000019e900000000cbc8000000065b4000000031dc000000018ed00000000c3e8000000061bc000000030db000000014fa00000000a3e8000000043f8000000021fa0000000107f0000000083ec00000003fa000000001ef000000000f69000000007a68000000037e000000001bd400000000de9000000006bc8000000035b400000001aba00000000d4f000000006a6c000000033bc000000018fa00000000c6f00000000636c0000000317c000000018bb00000000c4f800000005f5000000002fa4000000016f200000000b6d000000005a78000000027e8000000013f2000000009ee000000004f68000000027ac0000000139e0000000097d000000004b78000000025b6000000012be0000000094f8000000047e80000000237c000000010fe0000000087d8000000007ec0000000037e000000000ff⟩

private def m8 : Array Move := #[⟨0,-2,1,packedPairs 15 0x35a02d9015703cf038e028d024c020b01ca0189010800c7008600450004⟩, ⟨0,-1,0,packedPairs 19 0x41a015501140053048f044e03cd038c034b030a02c902880247020601c5018400c300820001⟩, ⟨0,-1,1,packedPairs 14 0x41902d7019500d30012048e03cc038a034902870245020401030081⟩, ⟨0,0,-1,packedPairs 18 0x29401d3015200d1005004cf048d044c040b03c803870346030502c40243020201810000⟩, ⟨0,0,0,packedPairs 15 0x2d502530192011100d004ce048c044a040903c703850344028302010080⟩, ⟨1,-1,4,packedPairs 15 0x41a021500530012044f048e030d038c02cb03ca034901c7014602450184⟩, ⟨1,-1,5,packedPairs 16 0x41b02d8015600d30092048f038d03cc034b01c8024701860285020400430001⟩, ⟨1,0,4,packedPairs 15 0x2530212005004cf044d048c040b0308038702c603c5034401c301420181⟩, ⟨2,-1,0,packedPairs 17 0x49401d304510310010f028d00cc008b03c8024702060045000403830342018102c0⟩, ⟨2,0,-1,packedPairs 19 0x9a04d403130152028f00ce03cd024c020b004a000904880387034601c501840443040202c1⟩, ⟨3,-1,5,packedPairs 15 0x15802d604940293009201cd004c03880247018600c5000403c303420201⟩, ⟨3,0,4,packedPairs 16 0x1504d403d30212030d01cc014b004a0448038702c602450184048304020341⟩, ⟨3,0,5,packedPairs 16 0x15b02d80416009501cf004e038d024c018b00ca0009048803c7034602850204⟩, ⟨4,5,-1,packedPairs 16 0x9b001804530412028f024d03cc020b01c803870186048503440303014202c1⟩, ⟨5,4,1,packedPairs 15 0x15902d70355004f01ce00cd024c000b038a018901080287008603c50204⟩, ⟨5,5,-1,packedPairs 15 0x1602940493041201cd030c014b024803870186044502c403c302020341⟩, ⟨5,5,0,packedPairs 16 0x15a00180096041501cf030e024d038c018b044a02c9028803c7020604850344⟩, ⟨6,1,4,packedPairs 14 0x11501540213029202d1035000070046008500c4018301c202410380⟩, ⟨6,2,3,packedPairs 18 0x1170295035303d20410000c004b008a00c90148018701c60205024402c3030203810440⟩, ⟨6,2,4,packedPairs 16 0x5801d602d40411000d008c00cb010901880207024602840343038203c10480⟩, ⟨6,3,2,packedPairs 17 0x5a00d9029703d504130492000e014d018c01cb020a024902c70306034503840441⟩, ⟨6,3,3,packedPairs 19 0x5b00da011901d80316000f008e018d020c024b028902c80347038603c404030442048104c0⟩, ⟨7,2,-2,packedPairs 16 0xd8029602d303120410000d004b020801870246014501c4034303c203810480⟩, ⟨7,2,-1,packedPairs 13 0x11801d503530392008d000c00cb0049020702860185024403c1⟩, ⟨7,3,-2,packedPairs 17 0xdb005a0298031504130452000f020d018c024b014a01c9034703c602c503840481⟩, ⟨8,1,4,packedPairs 17 0x31a0459049703d500930292014f02ce018c01cb034a0389000700460205024400c1⟩, ⟨8,1,5,packedPairs 14 0x1db039a04990058018f034e000d020c024b03c9008700c602840101⟩, ⟨8,2,3,packedPairs 18 0x4d70495021303d20090014d02cc030b040a0449018701c60345038400030042024100c0⟩, ⟨8,2,4,packedPairs 19 0x31b045a04d901d8005602cf040e018d034c038b048900080207024603c4008300c202810100⟩, ⟨8,3,3,packedPairs 16 0x31801d60014009102cd040c044b04c901880347038604840203024203c10280⟩, ⟨9,1,-1,packedPairs 14 0x1180497039501d2008d020c028b034a03c9000700c6018502440041⟩, ⟨9,2,-2,packedPairs 18 0x29804d700d6045501530312020d034c03cb040a048900080187024602c50384004201c1⟩, ⟨9,2,-1,packedPairs 13 0x116049501930392008802070286034503c4000300c202410040⟩, ⟨10,-3,3,packedPairs 16 0x458049600130052009002cd014c030b03480187038601c4020303c202410280⟩, ⟨10,-3,4,packedPairs 17 0x45b031a04980055009300d202cf014e034d018c038b01c9020703c6000502440281⟩, ⟨11,-4,4,packedPairs 13 0x3d803960154020d008c028b010901880007024600c401c20041⟩, ⟨11,-3,2,packedPairs 16 0x49b03da0299045800d70055034f020e02cd018c038b000a02490147030601c4⟩, ⟨11,-3,3,packedPairs 18 0x4980117045600d50052034d020c03cb008a028902c801870386000502440143030201c1⟩]

private def n8 : Neighbors := [(0,196616), (1,524424), (2,1048840), (3,7), (4,4256), (5,2359312), (6,8576), (7,82), (8,4194372), (9,21504), (10,10486272), (11,45056), (12,2576), (13,16779328), (14,100663808), (15,201328640)]

private def x8_0 : List (List Route) := [packedPairs 8 0x1113c31383134313033d0330432483, packedPairs 8 0x15a03e201d831d431d031cc332032483, packedPairs 8 0x16203ea02443240323c3440333c32483, packedPairs 10 0x2a52285230032fc32f832f43488336c333c33043, packedPairs 8 0x8118410a9213921d5208522c9207d2, packedPairs 8 0x20ca40ca0a1213521d1208122c5207d2, packedPairs 8 0x33cf340f06120f921a920292289207d2, packedPairs 10 0x4b95435348532f9236122ad22b122b522b922c12, packedPairs 10 0x1012701095213121cd207520792081208522c12, packedPairs 10 0x4b5547933f132e12351226d22712275228522b92, packedPairs 8 0x2b92014127c119c10781040102010e41, packedPairs 10 0x1a522852028101c128411a410f41084105410201, packedPairs 8 0x41d3030102c128c1088103411fd30fc1, packedPairs 8 0x230441038129411b01090105010fc1, packedPairs 8 0x3e9c3f1c03c129811b41094105410fc1, packedPairs 8 0x3e1c3e5c048129c11b81098105810fc1]

private def x8_1 : List (List Route) := [packedPairs 10 0x2a6504e5060104c12a411c0110810a8105410501, packedPairs 10 0x5c12a812ce5096508e513e51da509250a250aa5, packedPairs 10 0x6922b1206c1068106412b0111c1088107810701, packedPairs 10 0x1122712080107412c011cc11301094108410781, packedPairs 8 0x9218522c811d4113810a81084107c1, packedPairs 10 0x5e52aa50a0108c12cc11d8113c10a8109410901, packedPairs 10 0x4a1f455f0a4109c12d011dc114010ac109810901, packedPairs 9 0x2ad23a080e882dc811c80e080fc820880e48, packedPairs 10 0x360349c33c5b131b23db11db125b2f9b129b119b, packedPairs 9 0x239b119b0b810b410b010e8138011e010d81, packedPairs 8 0x26d2020827c80788040819c801480e48, packedPairs 4 0xe480e410d011e01, packedPairs 8 0x4d20f121a1201d2281238011e0107d2, packedPairs 8 0x1f9341930d41390120010fc10d010d81, packedPairs 10 0x4b9d435c485c2c1b2b1b2b5b361b2b9b2f9b2adb, packedPairs 9 0x2ad20e013a012dc111c10e8120810e410fc1]

private def x8_2 : List (List Route) := [packedPairs 10 0x2a492849489b305b33db2fdb36db301b2f5b2f9b, packedPairs 8 0x26d20ec13a812e4113010f4120810fc1, packedPairs 9 0xf890f810f013ac12e812141138110810f41, packedPairs 8 0x155310013b012ec1234113c110810fc1, packedPairs 8 0x40dc10413b412f01140110c121c10fc1, packedPairs 9 0x394931a51b651ae523651b251da51c253809, packedPairs 10 0x49db361b124111813c412f8123c11301128111c1, packedPairs 8 0x1213413d01304113c1138113012481, packedPairs 7 0xc890f091b0e188e194e190e200e, packedPairs 8 0x148000801be531e51b251de51c6521e5, packedPairs 10 0x385b38563cc33c833c433c034883468344033d03, packedPairs 9 0x3be511253dc33d833d43490346c344833d03, packedPairs 9 0x488b48cb0cd60dd60f9611560c961f5638d6, packedPairs 8 0x450344433ca52fe51265136524251225, packedPairs 9 0x3bdb111b3d0d490d46cd3dcd448d3d8d3d4d, packedPairs 8 0x3e881608442533e523e52425246524a5]

private def x8_3 : List (List Route) := [packedPairs 8 0x3e933f130548298809481b4803c80fc8, packedPairs 7 0x179c171c180117c119c118c11e01, packedPairs 9 0x48c3488338e50ce50ca51f650de50fa51165, packedPairs 7 0x48c749471653175316d33f532013, packedPairs 7 0x13650d930fd30d130d5320133913, packedPairs 8 0x16133f13198131011cc11b411a412081, packedPairs 9 0x151718971a811a01314121411d411c011a41, packedPairs 9 0x395f381f1ac1318123411d811c011b411b01, packedPairs 8 0x14a300a31bc131c11dc11c411b0121c1, packedPairs 8 0x159e3e1e1d0132011d811d411cc12481, packedPairs 8 0x41dc034828c80888030802c81fdc0fc8, packedPairs 8 0x1f9c419c39080d880d4820080d080fc8, packedPairs 8 0x444d450d3c9b135b241b2fdb125b121b, packedPairs 8 0x3e133e53058829c8098804881b880fc8, packedPairs 8 0x42014465346524e526251fc124a52525, packedPairs 7 0x13610d9c0fdc391c201c0d1c0d5c]

private def x8_4 : List (List Route) := [packedPairs 7 0x14c0235f209f32df431f215f249f, packedPairs 8 0x421c41dc32093189310930c931493709, packedPairs 8 0x15933e5320c142c1328124c123012081, packedPairs 7 0x14d3430132c12341214120812481, packedPairs 7 0x234c1f492049414921491e09200c, packedPairs 9 0x14531493228143c1338126012341230122c1, packedPairs 8 0x235021d0424941094149480943094049, packedPairs 8 0x422544413441260124c11fe525012481, packedPairs 7 0x3ede15de1ecc208c1e0c404c200c, packedPairs 8 0x475f4a5f471f258144c1348125c12541, packedPairs 10 0x4a954ad54b154b554b954b044ac44a844b844b44, packedPairs 10 0x49954b9534c1268126412dc12b0128c127c12701, packedPairs 10 0x4b4447823f023501274126c12e012b8128412701, packedPairs 10 0x48554b553541278131012e412c012981284127c1, packedPairs 10 0x435544d53581290131812ec12cc12a4129812941, packedPairs 10 0x3315349535c12a0131c12f012d012a8129c12941]

private def x8_5 : List (List Route) := [packedPairs 10 0x4b844842434236012b412ac12f812c012b812b01, packedPairs 10 0x2c142cd436412c412bc1320130412cc12c812c01, packedPairs 10 0x470c0100004036812d41324130812d812d012cc1, packedPairs 10 0x47954b1527c92c092989310927892e4928493549, packedPairs 8 0x2b9413090ec93a890f492e490fc92089, packedPairs 8 0x28191a1904d90f1901d91e09380907d9, packedPairs 8 0x388946093a8921952555390940493809, packedPairs 8 0x1840008008540a941d5413942c9407d4, packedPairs 8 0x41d5421530c132013181314131013701, packedPairs 8 0x3e5a159a24c9230920c942c932892089, packedPairs 7 0x3eda15da1ec9200940491e092089, packedPairs 8 0x40c920c91d240a242c640824136407e4, packedPairs 9 0x259c331c435c010826880688030800c80e48, packedPairs 9 0x458137413a01255c219c4041390137813801, packedPairs 9 0x49c347463e8645c1384137c140813a413801, packedPairs 8 0x460138813a81255c219c404139013801]

private def x8_6 : List (List Route) := [packedPairs 10 0x44dc435c29492cc92989318929092ec92a493589, packedPairs 10 0x3a583cd805090a89060905491c0904c910892a49, packedPairs 8 0x409813c9234910093b0910892ec90fc9, packedPairs 9 0x188e150e31621d621a221a621aa221621c22, packedPairs 9 0x1480144022952315261522d52355339543d5, packedPairs 9 0x3be4112446c13d41490144813dc13d813d01, packedPairs 10 0x9dc2a1c05dc05c82a0809c804881bc804481048, packedPairs 8 0x37c6091c295c051c039c1b1c045c0fdc, packedPairs 9 0x47c13fc13f8146463b8639c6398642863946, packedPairs 8 0x4001408125dc335c225c439c221c21dc, packedPairs 8 0x40c1141c2f1c10dc3b5c105c21dc0fdc, packedPairs 9 0x3f893fc947c939cc3b8c464c398c394c428c, packedPairs 9 0x48c50f580f18109813982e980f9821583ad8, packedPairs 9 0x149a145a22c926092309228943c923493389, packedPairs 7 0x23491f4c214c414c204c1e0c2009, packedPairs 7 0x179a171a19c018c0180017c01e00]

private def parts8 : ℕ → List (List Route)
  | 0 => x8_0
  | 1 => x8_1
  | 2 => x8_2
  | 3 => x8_3
  | 4 => x8_4
  | 5 => x8_5
  | 6 => x8_6
  | _ => []

private def tree8 : List (ℕ × ℕ) := [(0,3), (3,1), (3,2), (1,7), (2,8), (7,4), (7,6), (4,12), (4,5), (6,13), (12,9), (12,11), (9,14), (9,10), (11,15)]

private def L8 : Layer := regionLayer v8 16 (registered b8)

private def v9 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(1,0,(-1)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,1,(-1)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(2,0,(-2)),by decide⟩, ⟨(2,0,(-1)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨((-1),2,(-1)),by decide⟩, ⟨((-1),3,(-2)),by decide⟩, ⟨((-1),4,(-3)),by decide⟩, ⟨(0,1,(-1)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(1,0,0),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(2,(-1),(-1)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(3,(-1),(-2)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,0,(-4)),by decide⟩]

private def b9 : Registry := ⟨303, 0x3e9410000001bca08000000da7040000006d28a000000369430000001b4606000000d62430000005ad208000001e9450000000df18000000067b4000000033d6000000019e904000000bca280000005e3410000002d3e0000000169c50000000b4e060000005a30b0000002bda000000015e904000000acf80000000563490000002b164800000158934000000ac4960000004ff0000000027e8200000013ed000000009f6020000004fa410000002778080000013b5100000009da280000004eb4100000027584800000139f000000009ce820000004e5c4000000272aa000000139d300000009c7820000004e34300000027185800000138b240000009c69a0000004e24b000000253f0000000129f1000000094e8a0000004a71500000025386800000129c1c0000009463a0000004a30f00000023fa000000011ef000000008f6c000000047b4100000023d6080000011e9840000008f49200000047a430000002397080000011bf000000008de8800000046f41000000235e080000011ad240000008d59200000046a4d000000233f0000000119f100000008cf820000004674d000000231f0800000118d2c0000008c5d2000000463cd00000023165800000118d740000008c49e0000003eb410000001bd208000000d7d000000006b68200000035a490000001a7a20000000d3d040000006969200000034ac90000001a5268000000bf4100000005f6020000002fac000000017d208000000bbc040000005da880000002ed14000000175a08000000bac240000005be800000002db41000000167a20000000b3d04000000597820000002cb49000000165a180000009fd000000004f68200000027ac100000013d3080000009e9240000004f48600000026f44000000137a080000009af040000004d69200000026ac900000013526800000097f000000004bec000000025f4400000012fa0800000096f040000004b6c200000025b4900000012da1800000096b240000004b4d200000025a4d00000012d25800000093f1000000049f8200000024f54000000127a6000000093d2400000049e8a00000024f4300000012726800000092f840000004979200000024bc3000000125a6800000092d2c000000495d200000024acd000000125658000000929740000004949e0000000ff0100000007eb200000003f4500000001fe180000000fb6100000007d8480000003ed0c0000001f5820000000fa6100000007d2480000003e90c0000001de820000000ef090000000778280000003bc0c0000001db880000000ed54000000077a600000003bc700000001d7820000000eb430000000758580000003ad340000001cf820000000e74d000000073ea000000039f300000001c7c20000000e3c3000000071a5800000038c740000001c61e0000000e3cd00000006fa2000000037d040000001b7820000000db6100000006da4800000036d0c00000019f880000000cfc1000000067aa000000033d3000000019e920000000cf45000000067a1800000032f84000000197920000000cbc3000000065a6800000032d2c00000018f8a0000000c755000000063a6800000031d1c0000001879a0000000c35d000000061a7800000029f3000000014f8a0000000a75c000000053aa800000029d3400000014e8e0000000a71700000005387800000028c7c00000010fb8000000087570000000438f800000020f74000000106be00000007f4400000003fa080000001ef040000000f6c200000007b4900000003da180000001eb240000000f4d200000007ae300000003d2680000001e92c0000000e7c2000000072e9000000037e200000001bf040000000dea800000006f43000000037a680000001af840000000d79200000006bc3000000035a580000001ab340000000d6ba00000006a4f000000033f0800000019f340000000ceba0000000674f000000031f4800000018f8c0000000c79a0000000635d000000031a7800000018bb40000000c5ba000000062cf00000002fe2000000017f040000000bec800000005f6100000002faa000000017d300000000be9200000005f4500000002fa18000000179340000000b79200000005b6900000002df1800000016d340000000b69600000005acd00000002d368000000169740000000b49e00000004fe1000000027ea000000013f3000000009f9200000004fc5000000027e1800000013d7000000009eaa00000004f4d000000027a5800000013d1c00000009d9a00000004e5d00000002727800000012fa4000000097c600000004bcd000000025e5800000012d740000000969e00000004add0000000252f800000010f74000000085fa000000042df⟩

private def m9 : Array Move := #[⟨0,0,1,packedPairs 20 0x4e0045f03de031d029c0017051304120391035002cf024e020d01cb018a0149010800c700860042⟩, ⟨0,1,0,packedPairs 23 0x56004de03dc029a005600140593051204910450040f038e034d030b02ca0249020801c601840143010200c10080⟩, ⟨0,1,1,packedPairs 20 0x55f045d031b0097005505d3051104d0040e03cd038c034b02c902880247020601c5018301410100⟩, ⟨0,2,-1,packedPairs 18 0x55e04dc03da0298011600950592050f048e044d040a03890348030602c40243020201c0⟩, ⟨0,2,0,packedPairs 19 0x1d70115009405d205910550050e04cd048c044b040903c803870346030502c3028202410200⟩, ⟨0,3,-1,packedPairs 15 0x3170296021501d405cf058e054d050904c804870446040303c203810340⟩, ⟨1,0,4,packedPairs 19 0x46004df031e03dd029b01990513039204110350024e01cd02cc020b00c90147008601050000⟩, ⟨1,0,5,packedPairs 16 0x4e0035e01dc0057041203d0024f02ce020d028b00ca01490088018701060002⟩, ⟨1,1,4,packedPairs 20 0x560045e031c0117001505d3051204d0038f040e034d03cb024901c802c70206028500c301410080⟩, ⟨1,2,4,packedPairs 17 0x55e045c031a02970095011405d2050f04cd038a0409034803c6024301c202c10200⟩, ⟨1,3,3,packedPairs 14 0x3d701d50214058f05ce054d048a0509044804c60383030204010340⟩, ⟨2,-1,2,packedPairs 15 0x29a03d80017035601d5018f004d02ca0149010804040243020200c10080⟩, ⟨2,0,1,packedPairs 20 0x29c03da04d8045603150192005002cf014e010d040a0249020800c70086000505040383034201c0⟩, ⟨2,1,0,packedPairs 23 0x5f029e03dc001b04da0558019302d201510110040f024e020d00cc008b050a0389034801c60584048304420300⟩, ⟨2,1,1,packedPairs 21 0x5d00d901d7055604550314019102ce028d014c010b040903c802470206008505c4050304c203810340⟩, ⟨2,2,0,packedPairs 19 0x11d009b031702d10290040e03cd024c020b05ca050904c80387034601c50583054204810440⟩, ⟨3,-1,5,packedPairs 15 0x1da0358005703d6029500cf000d024a01490088040402c3020201810100⟩, ⟨3,0,4,packedPairs 18 0x31a0458011704d603d5029400ce000b038a024901c80147008605040403034202c10200⟩, ⟨3,0,5,packedPairs 16 0x1dc035a04d800d20010024f014e008d040a02c9020801870106004503c20280⟩, ⟨3,1,4,packedPairs 21 0x1d031c045a01990558029700d1038f024e01cd014c008b050a0409034802c70206010505c404c203c0⟩, ⟨3,2,3,packedPairs 17 0x9b02d903d7048f038e030d024c01cb058a0509044804070346020505c3054204c0⟩, ⟨3,3,3,packedPairs 14 0x1dd021b049203910310058f050e044d040c034b05c9054804c603c5⟩, ⟨4,4,1,packedPairs 17 0x5e001a035703140192014f02ce010d028b00ca024900880407020603c5038101c0⟩, ⟨4,6,0,packedPairs 15 0x29e021c01da0557040f03cd038a0509034805c704c60483030205810440⟩, ⟨5,4,0,packedPairs 18 0x1c049900580357029503d400cf014a02490088038701c60305018402c3010204010200⟩, ⟨5,4,1,packedPairs 18 0x1e031b005a051903d700d2014f024e008d038c01cb018a02c901080407020603450280⟩, ⟨5,5,0,packedPairs 17 0x9c011a059904d7024f038e01cd048c030b02ca04090208050703460445028203c0⟩, ⟨5,6,-1,packedPairs 15 0x1dc021a02980557038f048e030d040a050903480587044603c205c104c0⟩, ⟨6,2,3,packedPairs 17 0x19b02990417049505140012008e00cd010c014b01c90207024602c5030303410380⟩, ⟨6,2,4,packedPairs 18 0xdc049605150051008f010e014d018b01ca02090248028702c603040343038203c10400⟩, ⟨6,3,3,packedPairs 21 0xde019d059505d400920111015001cf020e024d028c02cb030a0349038803c704060443048204c10500⟩, ⟨6,3,4,packedPairs 18 0x15e025c039a0498059605d5005301120190020f028e02cd034a03c90408044404c30502⟩, ⟨6,4,2,packedPairs 19 0xe0015f02dd05d7009301d202110250030f034e038d03cc040b0449048804c7050605410580⟩, ⟨7,2,0,packedPairs 16 0x19c039705140011010f008e014d00cb028a020902c801c7024603c303410400⟩, ⟨7,3,-1,packedPairs 19 0x15e02dc049705d505940013009200d0020f01ce024d03ca034904080307038604c304410500⟩, ⟨7,4,-1,packedPairs 19 0x16000df02de05970093021201d1025003cf034e040d030c038b04c9044705060485054105c0⟩, ⟨8,2,3,packedPairs 17 0x49d051b03d902d70194031101ce034c038b000a008900c802070246040501010140⟩, ⟨8,2,4,packedPairs 18 0x49f051d00dc031301d203510390008f020e024d03cc040b01090148028702c600430180⟩, ⟨8,3,3,packedPairs 21 0x59d05db00da019503120451049001cf034e038d04cc050b008a0209024803c7040601030142028102c0⟩, ⟨8,3,4,packedPairs 18 0x4a0059f039e05dd025c015a0453035204d10510020f03ce040d010a028902c800440182⟩, ⟨8,4,2,packedPairs 19 0xd8015602d5030f044e048d054c058b01ca0349038804c7050605c500840203024203c10400⟩, ⟨8,4,3,packedPairs 18 0x49e039c025a01580196045205510590034f04ce050d05cb020a03c904080104028302c2⟩, ⟨9,2,0,packedPairs 17 0x19c051b0319029203d1010f020e02cd034c040b0089014801c702460385000300c0⟩, ⟨9,3,-1,packedPairs 19 0x5dd02dc059b015a03d204d1020f034e040d044c050b008a01c90248030703860485000400c2⟩, ⟨9,4,-1,packedPairs 19 0x2da0158049700d603cf04ce054c05cb020a03490408044705060585008401c3024203010380⟩, ⟨10,-2,4,packedPairs 14 0x39e041c01d2020f008e024d000c00cb028a010902c8014600410180⟩, ⟨10,-1,3,packedPairs 18 0x49e051c0019015701940312034f01ce038d03ca020904080087024600c50283010102c0⟩, ⟨10,-1,4,packedPairs 17 0x4a0051e00db01970313035201d1039003cf020e040d008c024b0289010702c60145⟩, ⟨11,-2,4,packedPairs 14 0x41c039a0292020f010e02cd004c018b01ca008902480146000100c0⟩, ⟨11,-1,3,packedPairs 17 0x51c019b049a00d703d20291034f020e040d010c02cb030a01c90388008702460145⟩, ⟨11,-1,4,packedPairs 18 0x51a00590498015700d403cf028e034a02090408010702c60185030401c3038200810240⟩, ⟨11,0,3,packedPairs 17 0x5dc059a0119025704cf03ce028c044a034905080207040602c50303048201c10380⟩]

private def n9 : Neighbors := [(0,522), (1,9437185), (2,1048), (3,2097157), (4,20971524), (5,33558656), (6,17024), (7,8388704), (8,34304), (9,321), (10,67109124), (11,151552), (12,134219808), (13,311296), (14,10304), (15,268443904), (16,917504), (17,536938496), (18,1073815552), (19,6442516480)]

private def x9_0 : List (List Route) := [packedPairs 8 0x840e7ace2f9122117c4e744e740e748e, packedPairs 9 0x434c210c76ce830e7d8e774e770e740e784e, packedPairs 7 0x552856286da87e285aa85168748e, packedPairs 9 0x3051231183ce7e4e7a4e798e794e744e79ce, packedPairs 9 0x2e5121d1834e7dce77ce778e770e744e788e, packedPairs 8 0x9c100c1584e50ce4f8e4f4e4fce79ce, packedPairs 9 0x18c165e8662872686da8682868a862686228, packedPairs 8 0x129d131d3a8e2a0e2ace2b4e4fce290e, packedPairs 7 0x86548bd4574e49ce4d8e4fce788e, packedPairs 8 0x141613d615ce178e158e168e154e290e, packedPairs 9 0x86d4270e378e280e809426ce268e4d8e290e, packedPairs 8 0x8a4f8a0f16110dd123110f910b918a8f, packedPairs 9 0x63e871286c6866e801411901626862286928, packedPairs 9 0x86ac7c2c36e627e680ac26e6292626a64da6, packedPairs 9 0x860f01c1008119410a010341010100c1858f, packedPairs 8 0x81108d120a632e64926282620261ce6]

private def x9_1 : List (List Route) := [packedPairs 6 0x1f2662282fa6472626a61ce6, packedPairs 9 0x792c78ec7bec83ac7e2c7a2c1901742c0381, packedPairs 8 0x6028606870686b280141190162286128, packedPairs 8 0x8d60a560956818f820f880f858f808f, packedPairs 9 0x850f854f7fac84ec872c7e2c7eec80ac7c6c, packedPairs 9 0x86ec37a62726282680ac26e6292626a64da6, packedPairs 9 0x8b0f6ba886a86b280e518b4f6ea86b687368, packedPairs 9 0x435121117d93831376d37753771378537413, packedPairs 9 0x86cf379328132713808f26d3291326934d93, packedPairs 10 0x8a0f4b4e4b8e4f4e794e72cf554e4c8e448e4ace, packedPairs 10 0x5e8d5ecd70a870e871e8712873a8896872a872e8, packedPairs 9 0x710f898f474e488e760e530e4d8e470e4ace, packedPairs 8 0x724f89cf484e498e778e530e448e4d8e, packedPairs 9 0x54a6492649a6298e2b4e290e78a649e64566, packedPairs 8 0x89e8726877a6486649a6532644a64da6, packedPairs 8 0xfc28b6c178e158e168e154e290e892c]

private def x9_2 : List (List Route) := [packedPairs 9 0x7c14869436ce27ce809426ce268e4d8e290e, packedPairs 7 0x866c8bec576678a64fe649e64da6, packedPairs 9 0x89a871287626476648a653264ae647264da6, packedPairs 9 0x48e6810f87cf860f7b1e80cf814f461e808f, packedPairs 8 0x83ac776649668aec5326472644664da6, packedPairs 8 0x86947726482649265326472644264da6, packedPairs 7 0x7068756646a652a64da6472688a8, packedPairs 11 0x5f8d702870687cd382937513791375d3775375537b93, packedPairs 9 0x8b2c6b146b9486940e648b6c6e946b547354, packedPairs 7 0x705452934693755347134d938894, packedPairs 9 0x852c856c7e0f7ecf7f8f870f84cf7c4f808f, packedPairs 8 0x838f495377538acf5313471344534d93, packedPairs 8 0x4544450451c44604169d16dd185d7484, packedPairs 9 0x5ae81c0c5ba85ca86ee85b285aa880e8748e, packedPairs 9 0x48ce8128862887e87b04816880a8460480e8, packedPairs 5 0x6e9e5b9e809e5c9e748e]

private def x9_3 : List (List Route) := [packedPairs 6 0x3ea868a85aa841a81bc14068, packedPairs 5 0x5ba86ea85ca880a87484, packedPairs 7 0x82e08ae0a2e136e092e0c6e168e, packedPairs 8 0x8ee096e0a6e81a88828822885a880a8, packedPairs 9 0x85ca02c102016f5e815e5cde5d1e5c9e5e5e, packedPairs 8 0x3011c413da83f2869285b2842284068, packedPairs 8 0xfdd8b5415a617a62926156616a68914, packedPairs 9 0x146e13ee136e38d32793289327134e532993, packedPairs 9 0x6f1e811e5bde5c5e79ce5c1e5d1e454e5b9e, packedPairs 10 0x1d011a0168e869e86aa872e8692868a86ee86ae8, packedPairs 9 0x548e498e490e2b6629a6292649ce454e788e, packedPairs 8 0x578458de6b5e7c5e519e51de521e5b9e, packedPairs 8 0x996091658047f846e44590458c45d84, packedPairs 8 0x128213022a263aa62ae62b664fe62926, packedPairs 8 0x1156111610d6120e12ce128e280e168e, packedPairs 8 0x6928222622a624e634664ae629261ce6]

private def x9_4 : List (List Route) := [packedPairs 9 0x567ade511e59de4c9e02d6459e461e521e, packedPairs 8 0x6b0d704d604d600d191d015d620d610d, packedPairs 9 0x2853271329e62ba63a662a6650262aa62926, packedPairs 8 0x2b265153451343d34453441329267413, packedPairs 9 0x8628011c01dc0a1c195c009c00dc035c85a8, packedPairs 7 0x80445a0459146e147ed45c945214, packedPairs 9 0x5bc481046f045c4479e65c045b8445665d04, packedPairs 10 0x8a2879664b664f664ba672e84ca655664ae644a6, packedPairs 9 0x85e3021c02dc5cc481446f445e445c845d04, packedPairs 8 0x8a688a28232a0dea162a8aa80faa0baa, packedPairs 8 0x9dc00dc4fa650e658664f6679e64fe6, packedPairs 8 0x1842168216c2455e451e461e51de749e, packedPairs 8 0x27ce746644e651a644264fe64ca64566, packedPairs 7 0x7f4f5dcf222a0d2a156a0baa0f2a, packedPairs 8 0x9190999590f58cf7f8f580f6e4f5d8f, packedPairs 9 0x7f4f5026742645a6516643e6442644664526]

private def x9_5 : List (List Route) := [packedPairs 9 0x46d375d379264a664c6655264f264aa64466, packedPairs 8 0x14b2147217dd2b9d189d1af21add179d, packedPairs 9 0x4c68562859687a2850a8001802184c2845a8, packedPairs 7 0x4cb04c1108b048b050110810601, packedPairs 8 0x145d149d2bb217f218b21add1af217b2, packedPairs 8 0x23cc29cc350c230c021843cc25cc220c, packedPairs 9 0x40b044b05811e010b0105c1108b11810601, packedPairs 6 0xb8151494589060174094e89, packedPairs 9 0x5500410078106c1118106411f4106010c01, packedPairs 8 0x879711c107c11f8106c173d706810c41, packedPairs 5 0x68115cc0c8c0f0c1ccc, packedPairs 7 0x6c1270c310c1fcc1f8c440c1ccc, packedPairs 7 0x440c290c344c24cc228c220c1ccc, packedPairs 8 0x879b07cc11cc06cc1f8c73db068c0c4c, packedPairs 7 0x85d70d0c154c0c0c0b8c220c0f0c, packedPairs 8 0x143213f2291d155d159d15dd169d179d]

private def x9_6 : List (List Route) := [packedPairs 7 0x1a9d105d3b4324dd0f5d179d0f1d, packedPairs 7 0x80735a336e287ee8592852285ca8, packedPairs 8 0x5a2c592c1341090108010a0108810c41, packedPairs 5 0x9810c9d15dd1cdd0f1d, packedPairs 8 0x1381502c4f2c7bec57ec50ac4eec0c81, packedPairs 7 0x582c592c511358d350134fd37493, packedPairs 9 0x589e11a115616b5e7c5e519e51de521e5c1e, packedPairs 8 0x44a60c1d229d0bdd0c9d0d5d0f5d159d, packedPairs 8 0x87a806e11fa107e111e173e80c6106a1, packedPairs 9 0x1448134813c827a638e64e66272628a629a6, packedPairs 8 0x13c8140817931593169315d315532913, packedPairs 8 0x20e607a107e145260d21202107611ce6, packedPairs 8 0x139d509357d34f1350137bd30c9d4ed3, packedPairs 7 0x14811fa61fe63126272644261ce6, packedPairs 8 0x1e6646e61c5d029d021d031d039d0c9d, packedPairs 9 0x7a137e13839378d379137bd3191d039d7413]

private def x9_7 : List (List Route) := [packedPairs 9 0x10e107e12b933a532a9329d32a5350132913, packedPairs 9 0x5013031d45935153451343d3445344137413, packedPairs 7 0x430455e461e51de74a6892c749e, packedPairs 8 0x56a746644e651a6442644a60aaa4566, packedPairs 7 0xb2a14ea8bac216a0eaa0baa892c, packedPairs 6 0x4e264e6617931693155374a6, packedPairs 8 0x2b137426516643e64426446629134526, packedPairs 9 0x75e646e64c5355134a534a9379134f134453, packedPairs 9 0x85d402cc020c5d286f685ce881685ca85e68, packedPairs 7 0x14c10b018b8521410e810b818905, packedPairs 7 0x3bc315010ec10b013c430bc12181, packedPairs 7 0x581e11a115616b5e7c5e521e5b1e, packedPairs 5 0x9960cae15ee1cee0f2e, packedPairs 6 0x86a0cee166e0e2e022a0f2e, packedPairs 8 0x88d40d0c154c0c0c0b8c220c89140f0c, packedPairs 9 0x7413200c268c470c2f8c1f4c1ecc220c7493]

private def x9_8 : List (List Route) := [packedPairs 5 0xc9d15dd0f261cdd0f1d, packedPairs 8 0x2a5a3ada166618262a6617664e9a15e6, packedPairs 9 0x3f1e3c5e0c1d229d0c9d0bdd0d5d0f5d159d, packedPairs 9 0x5a5e11a115616b5e7c5e519e51de521e515e, packedPairs 6 0x621741e459e0ba14e9e515e, packedPairs 7 0x16532a5318082a48164815c815d3, packedPairs 10 0x1a1d1d1d6acd6ecd72cd69cd68cd688d690d6a8d, packedPairs 8 0x1c5d031d420d5b0d3f0d3d8d690d404d, packedPairs 9 0x66cd6c4d710d63cd191d015d624d620d690d, packedPairs 9 0x1ade1b9e459351534513445343d344137413, packedPairs 8 0x17c11a41452602d610010f8125c10f01, packedPairs 7 0x10411a813b5e178124c10f410f01, packedPairs 7 0x1ca61d662c66442617811c661ce6, packedPairs 6 0x18012a6625e6316643e61ce6, packedPairs 7 0x42d462651e64566749e892374a6, packedPairs 9 0x62a0baa746644e64d2651a64fe644a64566]

private def x9_9 : List (List Route) := [packedPairs 7 0x85e30c2a222a0d2a156a0baa0f2a, packedPairs 8 0x87a006ea1faa07ea11ea73e00c6a06aa, packedPairs 9 0x4ad455e461e451e51de74a68920749e8928, packedPairs 9 0x45e6062a0baa746644e651a6442644a64566, packedPairs 8 0x88e80c2a222a0d2a156a0baa0f2a8928, packedPairs 9 0x6fe8418d5a8d3e8d3ccd3c8d688d88a8404d, packedPairs 9 0x6fa8664d614d6bcd708d634d618d8868688d, packedPairs 9 0x6fd43eab68ab3ceb41ab5aab3cab8894406b, packedPairs 9 0x1ada1b9a742645a6516643e6442644664526, packedPairs 10 0x730f8a4f4b0e558e4cce4bce4b4e4f8e798e44ce, packedPairs 10 0x6f8d5f0d764e82ce7d4e768e77ce798e684d780e, packedPairs 8 0x4842240e2a0e31ce254e224e44ce228e, packedPairs 9 0x426636e647ce53ce484e480e77ce44ce49ce, packedPairs 9 0x1fce208e480e44c21f4e300e1f0e26ce228e, packedPairs 10 0x1621559e6dde7e5e55de565e585e5d5e555e519e, packedPairs 9 0x18c131a63826336662a630263de634665326]

private def x9_10 : List (List Route) := [packedPairs 8 0xe409e44f9e4f5e50de585e79de4fde, packedPairs 9 0x278e67e6386638e637a63826392626ce42e6, packedPairs 9 0x588f11931553518f520f51cf7c4f6b4f5c0f, packedPairs 9 0x36e63226190162a630263de634662fa65326, packedPairs 10 0x19c10de14cde7a5e4d5e50de565e599e4d1e4c9e, packedPairs 8 0x37e63326190162a63de62fa631665326, packedPairs 9 0x312637a632e662a630263de634662fa65326, packedPairs 8 0x61e62ee63d2652a636a619012fa62f66, packedPairs 9 0x198174d37c93825378d3751376d31b411901, packedPairs 9 0x375329d37e4f7f0f874f850f818f7e8f7c4f, packedPairs 9 0x8b0f4793539348d376d34dd3844f43d34713, packedPairs 10 0x6a444b422942238269c434c225422282224222c2, packedPairs 10 0x474e768e6ca67d2653665b6656e6542655665326, packedPairs 9 0x2582204e474e44c21f4e300e26ce1f0e228e, packedPairs 9 0x484e2a02240231c244c225422282224222c2, packedPairs 9 0x5bcf5c4f810f6f0f79de5d0f5b8f455e5c0f]

private def x9_11 : List (List Route) := [packedPairs 8 0x6d667de653e65be654a626ce51a65326, packedPairs 9 0x14d3578f1193518f51cf7c4f514f6b4f5c0f, packedPairs 8 0x58cf1553518f520f51cf7c4f5b8f6b4f, packedPairs 8 0x6d267da653a654665ba67c4f51665326, packedPairs 10 0x465375136c267ce652665ae652e6552656a65326, packedPairs 8 0x2e931e1346532153740f1ed32693748f, packedPairs 8 0x7acf840f2f932213744f740f7c4f748f, packedPairs 9 0x3ede5bde1a016a1e401e415e3f5e3dde42de, packedPairs 9 0x2782385e67de379e381e38de391e26c242de, packedPairs 8 0x361e3a9e31de641e2d9e3f5e345e519e, packedPairs 8 0x280228822a1e2ade3a9e291e2b5e4fde, packedPairs 7 0x65e635e63a6651663ea6346633e6, packedPairs 8 0x600d35a6552639a662662f663ce63166, packedPairs 9 0x491e499e549e2b4229022982789e49de455e, packedPairs 10 0x204e6de67e6655a656665d66586655e651a65566, packedPairs 8 0x3a0229ea17ea172a162a4fc22982156a]

private def x9_12 : List (List Route) := [packedPairs 9 0x281e289e3a822ac22a024fc22b4229022982, packedPairs 8 0x578f58e66b667c66522651a65ba651e6, packedPairs 7 0x6da67e26562655265aa65166748f, packedPairs 9 0x6210ba144de745e449e455e4d1e4fde519e, packedPairs 9 0x312638e631a6065d642631e63f6651a62da6, packedPairs 8 0x3a1e161317d3171329d3299e4fde1553, packedPairs 9 0x63e630e638a631261ac13f265166316633e6, packedPairs 9 0x54d34a5378d33da62f664a134c1343d34ed3, packedPairs 9 0x14ea57a611aa6b667c665c26516651a651e6, packedPairs 9 0x210d21d34a5328d3214d24532f1322132153, packedPairs 9 0x59d2d1e609e2c5e2cde2e1e3c1e2d9e519e, packedPairs 7 0x49d261e22de299e2d9e441e1cde, packedPairs 9 0x74eb82e9668d6c0d70cd618d624d628d68cd, packedPairs 9 0x78eb4a6b54eb2f4d3d8d4eeb43eb4c2b4a2b, packedPairs 9 0x60662c262de63be62c662d661ac151663166, packedPairs 9 0x58a611aa156a6b667c6652265c2651a651e6]

private def x9_13 : List (List Route) := [packedPairs 8 0x10ef116f112f2825122512e512a516a5, packedPairs 9 0x5a6611aa156a6b667c665226516651a651e6, packedPairs 8 0x7cab364d2e4d524d618d5aab2f8d3ccd, packedPairs 9 0x5f011b013e5e695e3f9e425e5b5e3dde40de, packedPairs 9 0x36de425e53c2480247c277c2484249c244c2, packedPairs 9 0x3ee65be678026a2641663f6642e63de64026, packedPairs 9 0x1d0d69e641263f263ea65ba642a63de63fe6, packedPairs 9 0x5ae65f411b4168e640a63da63ce641e63de6, packedPairs 10 0x8a44730455824cc24b0279824f824bc24b4244c2, packedPairs 9 0x6f2681265be65c6679c25d265c2645425ba6, packedPairs 9 0x5ae61c0d6ee680e65ca65b265aa65ba6748f, packedPairs 8 0xcd09cd584250c24f824f4279c24fc2, packedPairs 9 0x3f263c6622a50c250f650ca515a50d650be5, packedPairs 9 0x5ade1c016ede80de5b1e5b9e5c9e5a9e7484, packedPairs 10 0x438c1d0c1c0c43812bc121811d011c411bc11c01, packedPairs 8 0x84047ac42f882208744474047c447484]

private def x9_14 : List (List Route) := [packedPairs 9 0x1c0c7b046ade41de421e429e431e419e7484, packedPairs 10 0x19ee01ae03ee7a847a44848480047f047ac47b04, packedPairs 7 0x6d9e7e1e551e561e5a9e515e7484, packedPairs 8 0x799284820c820190d1933c845081cc8, packedPairs 8 0x1c416a9e409e411e431e5c9e1cc1405e, packedPairs 8 0x14ae146e17e62ba618a61aee1ae617a6, packedPairs 9 0x4000440058c1e0c0b0c05cc1080118c060c, packedPairs 9 0x40c054c06d9079906591f59119906190c19, packedPairs 9 0x1d0169de3f1e3fde411e3e9e429e3dde5b9e, packedPairs 9 0x374829c87e448744850481847f047c447e84, packedPairs 7 0x65de35de3a5e33de345e3e9e515e, packedPairs 9 0x2708284829de2a5e2a9e2b9e3a5e501e291e, packedPairs 8 0x265e2b9e35de3b9e458d25de24de459e, packedPairs 9 0x4402d4d2c4d2c0d604d3bcd2dcd514d314d, packedPairs 8 0x147114b117de189e2b9e1af1179e1ade, packedPairs 8 0x80047fc40dd923d91719858410190d19]

private def x9_15 : List (List Route) := [packedPairs 9 0x48de87c4860481047b2680c48084451e8144, packedPairs 10 0xdea19cd7a664ce6566659a650e64d664d264ca6, packedPairs 8 0x80237fe323ea172a0dea85a3102a0d2a, packedPairs 9 0x8d90a590959880482048184858480848144, packedPairs 8 0x1d923de265e2a9e02d933de451e1cde, packedPairs 7 0x25903591c9902190c5985d502d9, packedPairs 7 0x8190a19135908990919169e0c59, packedPairs 9 0x7a265626596650a64c66001902194c2645a6, packedPairs 8 0x46412e811e012141740926811ec17489, packedPairs 8 0x604346812ec11e0160c326c11f012181, packedPairs 8 0x4701268120012f8122011f411ec17489, packedPairs 6 0x6203470126811f012f811cc1, packedPairs 9 0x480120811fc144cc26c1300122811f011f41, packedPairs 7 0x6cc270131011fc11f8144011cc1, packedPairs 9 0x5470407078c06cc118c064c060c1f4c0c0c, packedPairs 9 0x719050c048c060c06591f59119906190c19]

private def x9_16 : List (List Route) := [packedPairs 8 0x210121c84a4828c82f08244822082141, packedPairs 8 0x30c1c4c691e3d9e3f1e421e5b1e405e, packedPairs 8 0x3508230829c823c8020c25c8220843c8, packedPairs 9 0x21084a4128c121c121482f01244122012141, packedPairs 6 0x39e23d62622243de51623562, packedPairs 6 0x4cc2a48314825c843c81cc8, packedPairs 9 0x3c4d3f0d0d4c158c0f4c0bcc0c0c228c0c8c, packedPairs 9 0x2581204c474c44c126cc300c1f0c1f4c228c, packedPairs 9 0x70c060704870507118c064c060c1f4c0c0c, packedPairs 6 0x4cc2a4143c1314125c11cc1, packedPairs 7 0x4cc04c0108c108005000480048c, packedPairs 9 0x2b012c1e605e2c5e2d5e2dde3bde315e515e, packedPairs 6 0x180d2a5e25de315e43de1cde, packedPairs 9 0x7d6964cd678d6d0d71cd634d63cd628d69cd, packedPairs 9 0x388d310d30cd63cd050733cd514d314d3f0d, packedPairs 8 0x2b8126413b8135c125cd458124c125c1]

private def x9_17 : List (List Route) := [packedPairs 8 0x7aa20de285e202a0d2a33de451e1cde, packedPairs 8 0x17cd1a4d451e02d9100d0f8d25cd0f0d, packedPairs 6 0x8590e0d164d0ccd02190f0d, packedPairs 8 0x328d374d304d538d634d41ab2f8d3e8d, packedPairs 8 0x23cd29cd230d350d021943cd220d25cd, packedPairs 10 0x46487508525e6c1e7cde52de551e569e5ade531e, packedPairs 9 0x5ade1b4d5f4d68de3d9e409e3cde3dde41de, packedPairs 9 0x8b045388478876c84dc848c88444470843c8, packedPairs 8 0x6001359e399e551e625e2f5e3cde315e, packedPairs 9 0x40c044c1e000b0005c00580108c11800600, packedPairs 9 0x860401cd008d010d00cd0a0d034d194d8584, packedPairs 7 0x24d1c8d034d02cd020d85c40c4d, packedPairs 9 0x7ca2524136412e4161815aa23cc12f812f01, packedPairs 8 0x5381374132813041634141a23e812f81, packedPairs 9 0x47cc53c138413381308163813ec131c13001, packedPairs 9 0x70006120492051211801f400c0006000640]

private def x9_18 : List (List Route) := [packedPairs 7 0x39c143c862013d41354151412f01, packedPairs 9 0x3481650d67cd6d4d720d638d640d628d6a0d, packedPairs 8 0x8c60806209e281e32de491e201e1cde, packedPairs 8 0x117110f11131121e129e12de281e169e, packedPairs 7 0x105e859585d50d5e0d1e169e1cde, packedPairs 8 0x10de115e111e283112b1123112f116b1, packedPairs 10 0x3e017667644d670d6c8d714d630d654d694d628d, packedPairs 9 0x3046230683c27e427a427982794279c27442, packedPairs 11 0x5f817020706082887cc8754879087b8875c877487508, packedPairs 10 0x6fa070816bc16641614163416181886068816201, packedPairs 10 0x765f3e0d71416c81670164416941654163016281, packedPairs 11 0x62cd718d71816cc16741648162c16981658163816301, packedPairs 9 0x348d72016d4167c1650163816a0164016281, packedPairs 9 0x47c0308d338d384d53cd638d3ecd300d31cd, packedPairs 10 0x4b0025002fcd324d370d534d630d3e4d300d34cd]

private def parts9 : ℕ → List (List Route)
  | 0 => x9_0
  | 1 => x9_1
  | 2 => x9_2
  | 3 => x9_3
  | 4 => x9_4
  | 5 => x9_5
  | 6 => x9_6
  | 7 => x9_7
  | 8 => x9_8
  | 9 => x9_9
  | 10 => x9_10
  | 11 => x9_11
  | 12 => x9_12
  | 13 => x9_13
  | 14 => x9_14
  | 15 => x9_15
  | 16 => x9_16
  | 17 => x9_17
  | 18 => x9_18
  | _ => []

private def tree9 : List (ℕ × ℕ) := [(0,9), (0,3), (0,1), (9,6), (9,8), (3,2), (6,14), (6,7), (8,15), (8,10), (2,4), (14,11), (14,13), (7,5), (11,17), (11,12), (13,18), (17,16), (16,19)]

private def L9 : Layer := regionLayer v9 20 (registered b9)

private def v10 : Array Plane := #[⟨(0,2,(-2)),by decide⟩, ⟨(0,4,(-4)),by decide⟩, ⟨(1,2,(-3)),by decide⟩, ⟨(1,2,(-2)),by decide⟩, ⟨(1,3,(-4)),by decide⟩, ⟨(1,3,(-3)),by decide⟩, ⟨(1,4,(-4)),by decide⟩, ⟨(2,1,(-3)),by decide⟩, ⟨(2,2,(-4)),by decide⟩, ⟨(2,2,(-3)),by decide⟩, ⟨(2,3,(-5)),by decide⟩, ⟨(2,3,(-4)),by decide⟩, ⟨(3,0,(-3)),by decide⟩, ⟨(3,1,(-4)),by decide⟩, ⟨(3,1,(-3)),by decide⟩, ⟨(3,2,(-5)),by decide⟩, ⟨(3,2,(-4)),by decide⟩, ⟨(4,0,(-4)),by decide⟩, ⟨(4,0,(-3)),by decide⟩, ⟨(4,1,(-5)),by decide⟩, ⟨(4,1,(-4)),by decide⟩, ⟨(5,0,(-5)),by decide⟩, ⟨(5,0,(-4)),by decide⟩, ⟨(5,1,(-5)),by decide⟩, ⟨(0,2,(-1)),by decide⟩, ⟨(0,3,(-3)),by decide⟩, ⟨(0,3,(-2)),by decide⟩, ⟨(0,4,(-3)),by decide⟩, ⟨(0,5,(-4)),by decide⟩, ⟨(1,1,(-2)),by decide⟩, ⟨(1,4,(-5)),by decide⟩, ⟨(2,1,(-2)),by decide⟩, ⟨(2,4,(-5)),by decide⟩, ⟨(3,0,(-2)),by decide⟩, ⟨(3,3,(-5)),by decide⟩, ⟨(4,(-1),(-3)),by decide⟩, ⟨(4,2,(-5)),by decide⟩, ⟨(5,(-1),(-4)),by decide⟩, ⟨(5,1,(-6)),by decide⟩, ⟨(6,0,(-5)),by decide⟩]

private def b10 : Registry := ⟨560, 0x7db040000003ef840000001f6e20000000f96900000007db180000003fe840000001ee520000000f723000000079b180000003cc8e0000001e6460800000fff000000007bb840000003d9ce0000001eca50800000df6100000006f91800000036fc00000001b6d20000000db6300000006db0c0000003698e00000017ec10000000bf2300000005ff800000002fdc4000000177c20000000bb6900000005db180000002e5e4000000173da0000000b96b00000005cb488000002e58c100000172562000000b92b04000005c94a8000002e48c9000001724618000009fe100000004fd1800000027da400000013ee600000009f2b00000004fb1820000027d8e00000013be200000009d7900000004eb9800000026f8c0000001374700000009b7900000004db9800000026fb4000000136d220000009b6304000004d95880000026cac10000013652a0000009b2930000004d91920000026c8c300000136d700000009a6384000004cf182000002668c90000013346180000099fd00000004cbd8000000265e6000000132f22000000997304000004cf68800000265a5400000132d26000000996324000004cb18600000266bc4000001335e080000099ad50000004c95a800000264acc00000132564800000992b14000004c958600000264a5c0000013252a400000992934000004c91d2000002648e30000013246680000099232c000004c918680000267be000000132d72000000996b84000003ff800000001ec8c1000000f6c70000000772d00000003bb182000001ce8c1000000e6c60800000732b1000000399582000001cca54000000e652600000073238400000399192000001cc8c3000000e4c708000007262a400000333dc0000001994a9000000bee600000005f2b00000002fb1820000017d8e0000000b7c600000005b7300000002db4880000016d8c1000000b65620000005b2b04000002d94a80000016ca4c000000b64708000005b2324000002d918600000169ce0000000b6d700000005a6384000002bf1820000015dcc1000000ae5e0000000576b10000002bb5820000015ca54000000ae526000000576384000002bb1920000015d8c3000000ace5480000053e3040000029d5880000014eac1000000a752a00000053a9300000029d1c20000014e8c9000000a74618000005373040000029b5820000014da54000000a6d26000000532f10000002997820000014cb54000000a65a6000000536b90000002995c20000014cad4000000a6561800000532970000002994a90000014cacd000000a6c7480000053638c0000029919a0000014c8cb000000a6461a000005673840000029b7c000000149ae4000000a4d708000005263a4000002931c6000001498a34000008cf720000004652b400000232956000001194a34000003fe600000001fab00000000ff1c00000007f8c10000003ed220000001f7b00000000fb9c00000007dcc10000003e5e00000001f6b80000000f95880000007dac10000003e5260000001f6384000000f91920000007d8c30000003cd700000001df300000000ebd8000000075e440000003ae608000001bf300000000df5800000006fa6000000037d220000001be380000000df1820000006eae0000000375620000001bab04000000dd4980000006e8c900000036f220000001b7304000000db6880000006da5400000036d660000001b6324000000db1860000006cbc4000000365e08000001b2d30000000d95a80000006cac30000003652e0000001b2b34000000d91d20000006c8cd000000364658000001b7b80000000db7c00000006dae400000036d7080000019fb00000000cfc8800000067cc100000033da200000019eb04000000cf5c800000067a5400000033d2600000019e324000000cf1c600000067be00000003357200000019ab84000000cd58600000066acd00000032fa2000000197b90000000cbca800000065ecc00000032e6480000019738c000000cb6a800000065b4c00000032d2e000000196952000000cb59a000000658cd00000032c6580000019638d000000cd7a800000064bcc000000325e4800000192f14000000c978600000064b4d0000003256e000000192b54000000c95a900000064ac34000003252e800000192b3c000000c91da000000648dd00000032467800000197f80000000c3dc800000065ee100000032df2000000196f84000000cb5e800000065aec00000032d74800000196b94000000cb5c6000000618fd00000030c55a0000017f304000000bf5880000005fac10000002f52600000017e384000000bf1920000005f8c30000002ef62000000177b04000000bbc980000005dcc90000002ee71800000176f10000000bb7820000005cb4c0000002ed72000000176b84000000b95a80000005dac30000002e52e000000172952000000b959a0000005d8e90000002ec71800000172334000000bb1960000005d8c34000002edf0000000166b90000000b35c200000055ec10000002aff000000013f3040000009f5c00000004fac400000027d6080000013e9900000009f1c20000004f8c900000027c6180000013af100000009d5c80000004eae10000002756a00000013ab300000009d5920000004eac50000002756180000013a9700000009d49a0000004e8cd00000027465800000137b100000009bd820000004dcc900000026e71800000136b0c0000009b5b80000004da5480000026d6680000013638d0000009b7c20000004cbd4000000265e6000000132f240000009978a0000004cbc3000000265ae000000132d340000009b5e80000004caec00000026d74800000132b94000000995c60000004cad480000026561a00000132b74000000994b90000004cacf00000026c768000001363ac000000991ba0000004c8cf00000026465a00000127b9000000093dc20000004dbe400000024df0800000126bd0000000935d800000049ae900000024d72800000126b8c000000931fa00000047ec100000023f6600000011f3240000008f78800000047bc100000023d7080000011eb500000008f58600000047aec00000023d2e00000011eb340000008f19600000046be4000000235f080000011af140000008d69a00000046af40000002357600000011ab940000008d5ba00000046acf00000022fe0800000117b900000008bdc600000045e7400000022f6e0000001179520000008bd9a00000045ccd00000022e75800000116f500000008b78600000045b5c00000022d71800000116b0d0000008b5f800000045add00000022d6e400000116b3c0000008b196800000458fd00000022c778000001162ad000000897c600000044bd5000000225ae800000112f3c000000895ea00000044ae70000002256f800000112b760000008959e800000448fd0000002247780000011237c000000891bb000000448cf40000020f728000001073f40000008b7da00000041ae700000020d7e8000001063fc000000831fb0000001fee00000000cf7a0000000652f40000002fdc200000015ec50000000af618000000473f400000022fc6000000116f480000008b73800000045bf4000000229fa00000007fc100000003fe600000001fb840000000fd8600000007ecd00000003df080000001ef0c0000000f7d800000007bcd00000003d7180000001eb0d0000000f5da00000007add00000003d6780000001e3740000000f19e000000076e900000003b7180000001cfa40000000e7c6000000072f50000000397380000001afd00000000d7ca00000006bd5000000035e680000001af1c0000000d5ce00000006adf000000031fa800000018fb40000000c7ce000000062df80000002fe2800000017f8c0000000bfd800000005ee340000002f6e800000017bbc0000000b9ba00000005cef00000002e75a00000016f8c0000000b78680000005bed00000002dee800000016f3c0000000b5c680000005afd00000002d77800000016b7c0000000b5bb00000005acf40000002c7e80000001637c0000000b1bb000000058ef40000002bf1800000015b9c0000000a9de000000053ed000000029f5800000014f9c0000000a7c6800000052f700000002977800000014b9d000000097ce00000004bd7000000025e7a00000012d7c000000095ee00000004aef4000000256fc00000012b7d000000091fe000000048df8000000246fa00000010f7d000000085fe000000042dfc000000207fc0000001037f00000003fc600000001efd00000000f73800000006ff4000000037de00000001afd80000000d73a00000006bfc00000002fce000000017e340000000bfe800000005bdc00000002dde000000016e7400000009f3a00000004bfd⟩

private def tree10 : List (ℕ × ℕ) := [(0,3), (3,2), (2,9), (2,5), (9,7), (9,8), (5,4), (7,14), (8,16), (8,11), (4,6), (14,12), (14,13), (16,15), (11,10), (6,1), (12,18), (13,20), (18,17), (20,19), (17,22), (19,23), (22,21)]

private def L10 : Layer := regionLayer v10 24 (registered b10)





private theorem near1 : checkNear v1 1 n1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv1 : m1.all (fun r => r.pairs.all (checkPair v1 v2 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck1_0 : checkShard m1 b1 b2 2 n1 0 x1_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck1 (o : ℕ) (ho : 16*o < b1.count) : checkShard m1 b1 b2 2 n1 o (parts1 o) = true := by

  change 16*o < 1 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck1_0

private theorem grow1 : CanGrow L1 L2 := by
  exact checkRegions_sound (V := v1) (W := v2) (A := b1) (B := b2) near1 mv1 ck1


private theorem ec2 : L2.container.card ≤ (2 ^ 2 + 2 * 2 + 4) / 5 ∧ (lattice.induce (L2.container : Set Plane)).Connected := by
  have h := containerEvidence v2 2 (registered b2) tree2 (x := ⟨(0,0,0),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near2 : checkNear v2 2 n2 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv2 : m2.all (fun r => r.pairs.all (checkPair v2 v3 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck2_0 : checkShard m2 b2 b3 3 n2 0 x2_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck2 (o : ℕ) (ho : 16*o < b2.count) : checkShard m2 b2 b3 3 n2 o (parts2 o) = true := by

  change 16*o < 1 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck2_0

private theorem grow2 : CanGrow L2 L3 := by
  exact checkRegions_sound (V := v2) (W := v3) (A := b2) (B := b3) near2 mv2 ck2


private theorem ec3 : L3.container.card ≤ (3 ^ 2 + 2 * 3 + 4) / 5 ∧ (lattice.induce (L3.container : Set Plane)).Connected := by
  have h := containerEvidence v3 3 (registered b3) tree3 (x := ⟨(0,0,0),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near3 : checkNear v3 3 n3 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv3 : m3.all (fun r => r.pairs.all (checkPair v3 v4 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck3_0 : checkShard m3 b3 b4 5 n3 0 x3_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck3 (o : ℕ) (ho : 16*o < b3.count) : checkShard m3 b3 b4 5 n3 o (parts3 o) = true := by

  change 16*o < 1 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck3_0

private theorem grow3 : CanGrow L3 L4 := by
  exact checkRegions_sound (V := v3) (W := v4) (A := b3) (B := b4) near3 mv3 ck3


private theorem ec4 : L4.container.card ≤ (4 ^ 2 + 2 * 4 + 4) / 5 ∧ (lattice.induce (L4.container : Set Plane)).Connected := by
  have h := containerEvidence v4 5 (registered b4) tree4 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near4 : checkNear v4 5 n4 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv4 : m4.all (fun r => r.pairs.all (checkPair v4 v5 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck4_0 : checkShard m4 b4 b5 7 n4 0 x4_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck4 (o : ℕ) (ho : 16*o < b4.count) : checkShard m4 b4 b5 7 n4 o (parts4 o) = true := by

  change 16*o < 3 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck4_0

private theorem grow4 : CanGrow L4 L5 := by
  exact checkRegions_sound (V := v4) (W := v5) (A := b4) (B := b5) near4 mv4 ck4


private theorem ec5 : L5.container.card ≤ (5 ^ 2 + 2 * 5 + 4) / 5 ∧ (lattice.induce (L5.container : Set Plane)).Connected := by
  have h := containerEvidence v5 7 (registered b5) tree5 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near5 : checkNear v5 7 n5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv5 : m5.all (fun r => r.pairs.all (checkPair v5 v6 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck5_0 : checkShard m5 b5 b6 10 n5 0 x5_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck5 (o : ℕ) (ho : 16*o < b5.count) : checkShard m5 b5 b6 10 n5 o (parts5 o) = true := by

  change 16*o < 6 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck5_0

private theorem grow5 : CanGrow L5 L6 := by
  exact checkRegions_sound (V := v5) (W := v6) (A := b5) (B := b6) near5 mv5 ck5


private theorem ec6 : L6.container.card ≤ (6 ^ 2 + 2 * 6 + 4) / 5 ∧ (lattice.induce (L6.container : Set Plane)).Connected := by
  have h := containerEvidence v6 10 (registered b6) tree6 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near6 : checkNear v6 10 n6 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv6 : m6.all (fun r => r.pairs.all (checkPair v6 v7 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck6_0 : checkShard m6 b6 b7 13 n6 0 x6_0 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck6 (o : ℕ) (ho : 16*o < b6.count) : checkShard m6 b6 b7 13 n6 o (parts6 o) = true := by

  change 16*o < 16 at ho

  have h : o < 1 := by omega

  interval_cases o

  · exact ck6_0

private theorem grow6 : CanGrow L6 L7 := by
  exact checkRegions_sound (V := v6) (W := v7) (A := b6) (B := b7) near6 mv6 ck6


private theorem ec7 : L7.container.card ≤ (7 ^ 2 + 2 * 7 + 4) / 5 ∧ (lattice.induce (L7.container : Set Plane)).Connected := by
  have h := containerEvidence v7 13 (registered b7) tree7 (x := ⟨(0,1,(-1)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near7 : checkNear v7 13 n7 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv7 : m7.all (fun r => r.pairs.all (checkPair v7 v8 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck7_0 : checkShard m7 b7 b8 16 n7 0 x7_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck7_1 : checkShard m7 b7 b8 16 n7 1 x7_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck7_2 : checkShard m7 b7 b8 16 n7 2 x7_2 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck7 (o : ℕ) (ho : 16*o < b7.count) : checkShard m7 b7 b8 16 n7 o (parts7 o) = true := by

  change 16*o < 45 at ho

  have h : o < 3 := by omega

  interval_cases o

  · exact ck7_0

  · exact ck7_1

  · exact ck7_2

private theorem grow7 : CanGrow L7 L8 := by
  exact checkRegions_sound (V := v7) (W := v8) (A := b7) (B := b8) near7 mv7 ck7


private theorem ec8 : L8.container.card ≤ (8 ^ 2 + 2 * 8 + 4) / 5 ∧ (lattice.induce (L8.container : Set Plane)).Connected := by
  have h := containerEvidence v8 16 (registered b8) tree8 (x := ⟨(0,3,(-3)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near8 : checkNear v8 16 n8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv8 : m8.all (fun r => r.pairs.all (checkPair v8 v9 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_0 : checkShard m8 b8 b9 20 n8 0 x8_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_1 : checkShard m8 b8 b9 20 n8 1 x8_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_2 : checkShard m8 b8 b9 20 n8 2 x8_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_3 : checkShard m8 b8 b9 20 n8 3 x8_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_4 : checkShard m8 b8 b9 20 n8 4 x8_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_5 : checkShard m8 b8 b9 20 n8 5 x8_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck8_6 : checkShard m8 b8 b9 20 n8 6 x8_6 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck8 (o : ℕ) (ho : 16*o < b8.count) : checkShard m8 b8 b9 20 n8 o (parts8 o) = true := by

  change 16*o < 112 at ho

  have h : o < 7 := by omega

  interval_cases o

  · exact ck8_0

  · exact ck8_1

  · exact ck8_2

  · exact ck8_3

  · exact ck8_4

  · exact ck8_5

  · exact ck8_6

private theorem grow8 : CanGrow L8 L9 := by
  exact checkRegions_sound (V := v8) (W := v9) (A := b8) (B := b9) near8 mv8 ck8


private theorem ec9 : L9.container.card ≤ (9 ^ 2 + 2 * 9 + 4) / 5 ∧ (lattice.induce (L9.container : Set Plane)).Connected := by
  have h := containerEvidence v9 20 (registered b9) tree9 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private theorem near9 : checkNear v9 20 n9 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem mv9 : m9.all (fun r => r.pairs.all (checkPair v9 v10 r)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_0 : checkShard m9 b9 b10 24 n9 0 x9_0 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_1 : checkShard m9 b9 b10 24 n9 1 x9_1 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_2 : checkShard m9 b9 b10 24 n9 2 x9_2 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_3 : checkShard m9 b9 b10 24 n9 3 x9_3 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_4 : checkShard m9 b9 b10 24 n9 4 x9_4 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_5 : checkShard m9 b9 b10 24 n9 5 x9_5 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_6 : checkShard m9 b9 b10 24 n9 6 x9_6 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_7 : checkShard m9 b9 b10 24 n9 7 x9_7 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_8 : checkShard m9 b9 b10 24 n9 8 x9_8 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_9 : checkShard m9 b9 b10 24 n9 9 x9_9 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_10 : checkShard m9 b9 b10 24 n9 10 x9_10 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_11 : checkShard m9 b9 b10 24 n9 11 x9_11 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_12 : checkShard m9 b9 b10 24 n9 12 x9_12 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_13 : checkShard m9 b9 b10 24 n9 13 x9_13 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_14 : checkShard m9 b9 b10 24 n9 14 x9_14 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_15 : checkShard m9 b9 b10 24 n9 15 x9_15 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_16 : checkShard m9 b9 b10 24 n9 16 x9_16 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_17 : checkShard m9 b9 b10 24 n9 17 x9_17 = true := by
  decide +kernel


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in

private theorem ck9_18 : checkShard m9 b9 b10 24 n9 18 x9_18 = true := by
  decide +kernel


set_option maxHeartbeats 6000000 in

private theorem ck9 (o : ℕ) (ho : 16*o < b9.count) : checkShard m9 b9 b10 24 n9 o (parts9 o) = true := by

  change 16*o < 303 at ho

  have h : o < 19 := by omega

  interval_cases o

  · exact ck9_0

  · exact ck9_1

  · exact ck9_2

  · exact ck9_3

  · exact ck9_4

  · exact ck9_5

  · exact ck9_6

  · exact ck9_7

  · exact ck9_8

  · exact ck9_9

  · exact ck9_10

  · exact ck9_11

  · exact ck9_12

  · exact ck9_13

  · exact ck9_14

  · exact ck9_15

  · exact ck9_16

  · exact ck9_17

  · exact ck9_18

private theorem grow9 : CanGrow L9 L10 := by
  exact checkRegions_sound (V := v9) (W := v10) (A := b9) (B := b10) near9 mv9 ck9


private theorem ec10 : L10.container.card ≤ (10 ^ 2 + 2 * 10 + 4) / 5 ∧ (lattice.induce (L10.container : Set Plane)).Connected := by
  have h := containerEvidence v10 24 (registered b10) tree10 (x := ⟨(0,2,(-2)),by decide⟩) rfl (by decide +kernel)
  exact ⟨le_trans h.1 (by decide),h.2⟩


private def layers : ℕ → Layer
  | 1 => L1
  | 2 => L2
  | 3 => L3
  | 4 => L4
  | 5 => L5
  | 6 => L6
  | 7 => L7
  | 8 => L8
  | 9 => L9
  | 10 => L10
  | _ => regionLayer #[] 0 ∅

private theorem allGrow : ∀ k, 1≤k → k<10 → CanGrow (layers k) (layers (k+1)) := by
  intro k hk hl
  interval_cases k
  · exact grow1
  · exact grow2
  · exact grow3
  · exact grow4
  · exact grow5
  · exact grow6
  · exact grow7
  · exact grow8
  · exact grow9

private theorem allContainers (n : ℕ) (hn : 2≤n) (ht : n≤10) : (layers n).container.card ≤ (n^2+2*n+4)/5 ∧ (lattice.induce ((layers n).container : Set Plane)).Connected := by
  interval_cases n
  · exact ec2
  · exact ec3
  · exact ec4
  · exact ec5
  · exact ec6
  · exact ec7
  · exact ec8
  · exact ec9
  · exact ec10

private theorem initialRegion : (layers 1).masks 1 := by
  change ∃ g ∈ registered b1, 1 &&& g = 1
  exact ⟨1,⟨0,by decide,by decide +kernel⟩,by decide⟩

private theorem finalCoverage : ∀ n : ℕ, 2 ≤ n → n ≤ 10 →
    ∃ S : Finset Plane, S.card ≤ (n ^ 2 + 2 * n + 4) / 5 ∧
      (lattice.induce (S : Set Plane)).Connected ∧
      ∀ P : Finset Plane, P.card = n → (lattice.induce (P : Set Plane)).Connected →
        ∃ g : lattice ≃g lattice, ∀ x ∈ P, g x ∈ S :=
  coverFromLayers layers 10 rfl initialRegion rfl allGrow allContainers


theorem upperWitness (n : ℕ) (hn : 1≤n) (ht : n≤10) :
    ∃ S : Finset Plane, S.card ≤ (n^2+2*n+4)/5 ∧
      (lattice.induce (S : Set Plane)).Connected ∧
      ∀ P : Finset Plane, P.card=n → (lattice.induce (P : Set Plane)).Connected →
        ∃ g : lattice ≃g lattice, ∀ x∈P, g x∈S := by
  by_cases he : n=1
  · subst n
    refine ⟨{zeroPt},by decide,?_,?_⟩
    · rw [Finset.coe_singleton,SimpleGraph.induce_singleton_eq_top]
      exact SimpleGraph.connected_top
    · intro P hp _
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hp
      obtain ⟨g,hg⟩ := transitivePts x
      exact ⟨g,by simp [hx,hg]⟩
  · exact finalCoverage _ (by omega) ht
end A392363Cube

namespace PolyiamondLower
open A392363Cube
namespace Case4
def lowerCell (x y t : ℕ) : Plane := ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩
def anchor : List Plane := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 0, lowerCell 0 1 1]
def q0 : List Plane := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 1, lowerCell 1 0 1]
def patterns : Array (List Plane) := #[q0]
def lookup (j : ℕ) : Option (List ℕ) := (patterns[j]?).map (options 31 6)
def bank0 : Array ℕ := #[64]
def banks : Array (Array ℕ) := #[bank0]
def node (id : ℕ) : ℕ × ℕ := let a:=(banks[id/128]!)[id%128]!; (a%64,a/64)
def start := mark (anchor.map (slot 31 6 0))
theorem start_exact : start = 306953821386526938890305 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem ruled_out : check 4 lookup node 1 0 306953821386526938890305 = true := by decide +kernel
end Case4
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube
namespace Case5
def lowerCell (x y t : ℕ) : Plane := ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩
def anchor : List Plane := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 0 2 1]
def q0 : List Plane := [lowerCell 0 0 0, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 1 0 0, lowerCell 1 0 1]
def patterns : Array (List Plane) := #[q0]
def lookup (j : ℕ) : Option (List ℕ) := (patterns[j]?).map (options 31 6)
def bank0 : Array ℕ := #[64]
def banks : Array (Array ℕ) := #[bank0]
def node (id : ℕ) : ℕ × ℕ := let a:=(banks[id/128]!)[id%128]!; (a%64,a/64)
def start := mark (anchor.map (slot 31 6 0))
theorem start_exact : start = 1427247692705959881058592923270881663321636929 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem ruled_out : check 6 lookup node 1 0 1427247692705959881058592923270881663321636929 = true := by decide +kernel
end Case5
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube
namespace Case6
def lowerCell (x y t : ℕ) : Plane := ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩
def anchor : List Plane := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 0 2 0, lowerCell 0 2 1]
def q0 : List Plane := [lowerCell 0 0 0, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 1 0 0, lowerCell 1 0 1, lowerCell 1 1 1]
def q1 : List Plane := [lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 0 2 1, lowerCell 1 0 0, lowerCell 1 1 0, lowerCell 1 1 1]
def patterns : Array (List Plane) := #[q0, q1]
def lookup (j : ℕ) : Option (List ℕ) := (patterns[j]?).map (options 43 7)
def bank0 : Array ℕ := #[64,321,321,321,321]
def banks : Array (Array ℕ) := #[bank0]
def node (id : ℕ) : ℕ × ℕ := let a:=(banks[id/128]!)[id%128]!; (a%64,a/64)
def start := mark (anchor.map (slot 43 7 0))
theorem start_exact : start = 24319387245186224558909316873681801846289059209543745 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem ruled_out : check 9 lookup node 2 0 24319387245186224558909316873681801846289059209543745 = true := by decide +kernel
end Case6
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube OMA.S_oeis_a392363

theorem bound4 (S : Finset Plane) (c : Cover S 4) : 4<S.card := by
  apply certificate_bound (M:=31) (skew:=6) (by decide) Case4.anchor (by decide +kernel)
    Case4.patterns (by decide +kernel) Case4.node 1 _ S c
  change check 4 Case4.lookup Case4.node 1 0 Case4.start=true
  rw [Case4.start_exact]; exact Case4.ruled_out

theorem bound5 (S : Finset Plane) (c : Cover S 5) : 6<S.card := by
  apply certificate_bound (M:=31) (skew:=6) (by decide) Case5.anchor (by decide +kernel)
    Case5.patterns (by decide +kernel) Case5.node 1 _ S c
  change check 6 Case5.lookup Case5.node 1 0 Case5.start=true
  rw [Case5.start_exact]; exact Case5.ruled_out

theorem bound6 (S : Finset Plane) (c : Cover S 6) : 9<S.card := by
  apply certificate_bound (M:=43) (skew:=7) (by decide) Case6.anchor (by decide +kernel)
    Case6.patterns (by decide +kernel) Case6.node 2 _ S c
  change check 9 Case6.lookup Case6.node 2 0 Case6.start=true
  rw [Case6.start_exact]; exact Case6.ruled_out

theorem first_six (n : ℕ) (hn : 1≤n) (ht : n≤6) : a n=(n^2+2*n+4)/5 := by
  obtain ⟨S,hs,hc,hu⟩ := upperWitness n hn (by omega)
  apply minimum_from_witnesses S hs hc hu
  intro T c
  by_cases h : n≤3
  · exact small_bounds n hn h T c
  have rem : n=4 ∨ n=5 ∨ n=6 := by omega
  rcases rem with rfl|rfl|rfl
  · exact bound4 T c
  · exact bound5 T c
  · exact bound6 T c
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

def turnMask (M off m : ℕ) : ℕ :=
  ((m <<< (12*off)) % 2^(12*M)) ||| (m >>> (12*(M-off)))

theorem turn_join (M t a b : ℕ) : turnMask M t (a ||| b) =
    turnMask M t a ||| turnMask M t b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [turnMask,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  generalize decide (i<12*M)=h
  generalize decide (i≥12*t)=g
  cases h <;> cases g <;> simp [Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

def turnKey (M off j : ℕ) : ℕ := (j+2*off)%(2*M)

theorem turn_bit (M off j : ℕ) (ho : off<M) (hj : j<2*M) :
    turnMask M off (2^(6*j))=2^(6*turnKey M off j) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [turnMask,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Nat.testBit_two_pow]
  by_cases h : j+2*off<2*M
  · rw [turnKey,Nat.mod_eq_of_lt h]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  · have hw : j+2*off≥2*M := by omega
    rw [turnKey,Nat.mod_eq_sub_mod hw,Nat.mod_eq_of_lt (by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega

theorem turn_mark (M off : ℕ) (ho : off<M) (l : List ℕ) (h : ∀ j∈l,j<2*M) :
    turnMask M off (mark l)=mark (l.map (turnKey M off)) := by
  induction l with
  | nil => simp [mark,turnMask]
  | cons j xs ih =>
    change turnMask _ _ ((2^(6*j)) ||| mark xs) = _
    rw [turn_join,turn_bit _ _ _ ho (h _ (by simp)),ih (fun z hz => h _ (by simp [hz]))]
    rfl

theorem turn_comp (M s t j : ℕ) :
    turnKey M t (turnKey M s j) = turnKey M ((s+t)%M) j := by
  unfold turnKey
  rw [Nat.mod_add_mod,← Nat.mul_mod_mul_left,Nat.add_mod_mod,Nat.mul_add]
  congr 1;omega

theorem slot_shifted (M skew off : ℕ) (hM : 0<M) (p : Plane) :
    slot M skew (off:ℤ) p=turnKey M off (slot M skew 0 p) := by
  let z := p.val.1+(skew:ℤ)*p.val.2.1
  have h0 : 0≤z%(M:ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  have h1 : 0≤(z+off)%(M:ℤ) := Int.emod_nonneg _ (by exact_mod_cast hM.ne')
  have ht : (height p.val).toNat<2 := by rcases p.property with h|h <;> simp [h]
  have hm : ((z+off)%(M:ℤ)).toNat = ((z%(M:ℤ)).toNat+off)%M := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg h0,Int.toNat_of_nonneg h1,Int.emod_add_emod]
  change 2*((z+off)%(M:ℤ)).toNat+_ = (2*((z+0)%(M:ℤ)).toNat+_+2*off)%(2*M)
  rw [add_zero,hm]
  let a := (z%(M:ℤ)).toNat+off
  have he : 2*(z%(M:ℤ)).toNat+(height p.val).toNat+2*off = (height p.val).toNat+2*a := by dsimp [a];omega
  rw [he]
  change 2*(a%M)+_ = _
  rw [← Nat.add_mod_mod (height p.val).toNat (2*a) (2*M), Nat.mul_mod_mul_left,
    Nat.mod_eq_of_lt (Nat.mod_lt a hM |> fun h => show (height p.val).toNat+2*(a%M)<2*M by omega)]
  omega
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

def packedSlots : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, w => w%256 :: packedSlots n (w >>> 8)

def packedPairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, w => (w%64,(w >>> 6)%1024) :: packedPairs n (w >>> 16)

def fastOptions (M : ℕ) (bases : List ℕ) : List ℕ :=
  bases.flatMap fun a => (List.range M).map fun t => turnMask M t a

structure OrbitData where
  pts : List Plane
  reps : List (List ℕ)
  bases : List ℕ
  rules : Array (ℕ × ℕ)

def registration (M skew : ℕ) (q : OrbitData) (i : ℕ) (b : Bool) : Bool :=
  match q.rules[2*i+b.toNat]? with
  | none => false
  | some (r,s) =>
    match q.reps[r]?,q.bases[r]? with
    | some l, some a =>
      s<M && l.all (· < 2*M) && (a == mark l) &&
      l.all (fun j => (q.pts.map (fun p => slot M skew 0 (oriented i b p))).contains (turnKey M s j))
    | _,_ => false

def registeredOrbit (M skew : ℕ) (q : OrbitData) : Bool :=
  (List.range 6).all fun i => [false,true].all fun b => registration M skew q i b

theorem fast_cover {M skew : ℕ} (hM : 0<M) (q : OrbitData) (hr : registeredOrbit M skew q=true)
    {S : Finset Plane} (f : lattice ≃g lattice) (hf : ∀ p∈q.pts,f p∈S) :
    ∃ m∈fastOptions M q.bases, Supported (slot M skew 0) S m := by
  obtain ⟨i,hi,b,off,ho,eq⟩ := quotient_complete M skew hM f
  have iok := List.all_eq_true.mp hr i (List.mem_range.mpr (Finset.mem_range.mp hi))
  have ok := List.all_eq_true.mp iok b (by cases b <;> simp)
  unfold registration at ok
  cases ruleEq : q.rules[2*i+b.toNat]? with
  | none => simp [ruleEq] at ok
  | some pair =>
    obtain ⟨r,s⟩ := pair
    cases lEq : q.reps[r]? with
    | none => simp [ruleEq,lEq] at ok
    | some l =>
      cases aEq : q.bases[r]? with
      | none => simp [ruleEq,lEq,aEq] at ok
      | some a =>
        simp only [ruleEq,lEq,aEq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        obtain ⟨⟨⟨hs,hbound⟩,ha⟩,hmatch⟩ := ok
        let t := (s+off)%M
        have ht : t<M := Nat.mod_lt _ hM
        refine ⟨turnMask M t a,List.mem_flatMap.mpr ⟨a,List.mem_iff_getElem?.mpr ⟨_,aEq⟩,
          List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩⟩,?_⟩
        rw [ha,turn_mark M t ht l (fun j hj => by simpa using List.all_eq_true.mp hbound j hj)]
        apply mark_supported
        intro j hj
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
        have hp := List.all_eq_true.mp hmatch k hk
        obtain ⟨p,hp',he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
        refine ⟨f p,hf _ hp',?_⟩
        rw [eq,slot_shifted M skew off hM,he,turn_comp]

end PolyiamondLower

namespace PolyiamondLower
open A392363Cube

theorem fast_bound {M skew k n : ℕ} (hM : 0<M)
    (A : List Plane) (hA : shape n A=true)
    (P : Array OrbitData) (hP : P.all (fun q => shape n q.pts)=true)
    (hR : P.all (registeredOrbit M skew)=true)
    (node : ℕ → ℕ × ℕ) (d : ℕ)
    (pass : check k (fun j => (P[j]?).map (fun q => fastOptions M q.bases)) node d 0
      (mark (A.map (slot M skew 0))) = true) (S : Finset Plane) (c : Cover S n) :
    k<S.card := by
  by_contra! hk
  obtain ⟨f,hf⟩ := embedded c A hA
  let U := Img f.symm S
  have small : U.card≤k := (Finset.card_map _).le.trans hk
  have contains (x : Plane) (hx : x∈A) : x∈U :=
    Finset.mem_map.mpr ⟨f x,hf _ hx,f.symm_apply_apply x⟩
  have hU : Cover U n := cover_img c _
  have hs : Supported (slot M skew 0) U (mark (A.map (slot M skew 0))) := by
    apply mark_supported
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact ⟨x,contains x hx,rfl⟩
  have good (j : ℕ) (row : List ℕ) (hr : (P[j]?).map (fun q => fastOptions M q.bases)=some row) :
      ∃ m∈row, Supported (slot M skew 0) U m := by
    cases he : P[j]? with
    | none => simp [he] at hr
    | some p =>
      simp only [he,Option.map_some,Option.some.injEq] at hr
      subst row
      have hp : p∈P := Array.mem_iff_getElem?.mpr ⟨_,he⟩
      obtain ⟨g,hg⟩ := embedded hU p.pts (Array.all_eq_true_iff_forall_mem.mp hP p hp)
      exact fast_cover hM p (Array.all_eq_true_iff_forall_mem.mp hR p hp) g hg
  exact Bool.noConfusion ((check_sound small good node d 0 _ hs).symm.trans pass)
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube
namespace Fast7
def lowerCell (x y t : ℕ) : Plane := ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩
def packedCells : ℕ → ℕ → List Plane
  | 0, _ => []
  | n+1, w => lowerCell (w%16) ((w >>> 4)%16) ((w >>> 8)%2) :: packedCells n (w >>> 9)
def anchor := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 0 2 0, lowerCell 0 2 1, lowerCell 0 3 1]
def q0 : OrbitData := let reps := [packedSlots 7 0x25151312030100, packedSlots 7 0x77767464030200, packedSlots 7 0x15130503020100, packedSlots 7 0x84767403020100, packedSlots 7 0x79777613030100, packedSlots 7 0x76131210030200]; ⟨packedCells 7 0x4460320880420000,reps,reps.map mark,(packedPairs 12 0xec5020400431082000500040003000202410e8000010000).toArray⟩
def q1 : OrbitData := let reps := [packedSlots 7 0x25151413120100, packedSlots 7 0x77767574640302, packedSlots 7 0x77757464130100, packedSlots 7 0x76251514120302, packedSlots 7 0x15140503020100, packedSlots 7 0x84757403020100, packedSlots 7 0x79777664130300, packedSlots 7 0x76251312100300, packedSlots 7 0x8584110e030100, packedSlots 7 0x7b780504030200, packedSlots 7 0x231311100e0300, packedSlots 7 0x7b797876660300]; ⟨packedCells 7 0x4442320880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q2 : OrbitData := let reps := [packedSlots 7 0x15131203020100, packedSlots 7 0x77767403020100, packedSlots 7 0x77767413030100, packedSlots 7 0x76151312030200, packedSlots 7 0x84131110030100, packedSlots 7 0x79787605030200]; ⟨packedCells 7 0x4460201880420000,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q3 : OrbitData := let reps := [packedSlots 7 0x15141312020100, packedSlots 7 0x77767574030201, packedSlots 7 0x77767464130100, packedSlots 7 0x76251513120302, packedSlots 7 0x15141203020100, packedSlots 7 0x77757403020100, packedSlots 7 0x77767464130300, packedSlots 7 0x76251513120300, packedSlots 7 0x8411100e030100, packedSlots 7 0x7b797805030200, packedSlots 7 0x841311100e0300, packedSlots 7 0x7b797876050300]; ⟨packedCells 7 0x4442201880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q4 : OrbitData := let reps := [packedSlots 7 0x15131205020100, packedSlots 7 0x84777674030201, packedSlots 7 0x79777674130100, packedSlots 7 0x76151312100302, packedSlots 7 0x25151203020100, packedSlots 7 0x77746403020100]; ⟨packedCells 7 0x40a2201880420000,reps,reps.map mark,(packedPairs 12 0x4110800ec3020202450e84000500040003000200010000).toArray⟩
def q5 : OrbitData := let reps := [packedSlots 7 0x27151413120100, packedSlots 7 0x77767574620302, packedSlots 7 0x77746564130100, packedSlots 7 0x76252415120302, packedSlots 7 0x17151403020100, packedSlots 7 0x75747203020100, packedSlots 7 0x77766764130300, packedSlots 7 0x76252213120300, packedSlots 7 0x84110f0e030100, packedSlots 7 0x7b7a7805030200, packedSlots 7 0x211311100e0300, packedSlots 7 0x7b797876680300]; ⟨packedCells 7 0x4862211880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q6 : OrbitData := let reps := [packedSlots 7 0x17151413120100, packedSlots 7 0x77767574720302, packedSlots 7 0x77746764130100, packedSlots 7 0x76252215120302, packedSlots 7 0x27151403020100, packedSlots 7 0x75746203020100, packedSlots 7 0x77766564130300, packedSlots 7 0x76252413120300, packedSlots 7 0x8421110e030100, packedSlots 7 0x7b786805030200, packedSlots 7 0x1311100f0e0300, packedSlots 7 0x7b7a7978760300]; ⟨packedCells 7 0x44a2211880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q7 : OrbitData := let reps := [packedSlots 7 0x27252413120300, packedSlots 7 0x77766564620300, packedSlots 7 0x17130504030200, packedSlots 7 0x85847672030100, packedSlots 7 0x79766766030100, packedSlots 7 0x23221310030200]; ⟨packedCells 7 0x4860320104402000,reps,reps.map mark,(packedPairs 12 0xcc5040400831042000500040003000204810c4000010000).toArray⟩
def q8 : OrbitData := let reps := [packedSlots 7 0x27151413120502, packedSlots 7 0x84777675746201, packedSlots 7 0x79777674656401, packedSlots 7 0x25241513121002]; ⟨packedCells 7 0x40a4311088062010,reps,reps.map mark,(packedPairs 12 0xcc304020081104004810c400c4304820003000200010000).toArray⟩
def patterns : Array OrbitData := #[q0,q1,q2,q3,q4,q5,q6,q7,q8]
def lookup (j : ℕ) : Option (List ℕ) := (patterns[j]?).map (fun q => fastOptions 67 q.bases)
def bank0 : Array ℕ := #[72,1863,1863,2304,2304,2306,2311,2308,2944,2949,3008,3015,3463,3460,3776,3776,3776,3783,4231,4228,4871,4866,4871,5312,5317,5376,5376,5380,5703,5698,5696,5696,5700,5825,5824,5827,5831,5831,5826,5831,5824,5824,5831,5826,5831,5831,5831,5830,5824,5824,5828,5954,5952,5952,5952,5952,5952,5959,5954,5954,5952,5952,5953,5956,6083,6080,6080,6087,6080,6087,6082,6087,6082,6087,6087,6087,6086,6080,6080,6082,6084,6208,6208,6215,6208,6208,6208,6215,6210,6208,6209,6208,6211,6208,6209,6208,6211]
def banks : Array (Array ℕ) := #[bank0]
def node (id : ℕ) : ℕ × ℕ := let a:=(banks[id/128]!)[id%128]!; (a%64,a/64)
def start := mark (anchor.map (slot 67 9 0))
theorem start_exact : start = 2187250724783011924372502227117628210652127887110347801097570045009147433368374696156649848574050369 := by decide +kernel
theorem registered : patterns.all (registeredOrbit 67 9) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem ruled_out : check 12 lookup node 4 0 2187250724783011924372502227117628210652127887110347801097570045009147433368374696156649848574050369 = true := by decide +kernel
end Fast7
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube
namespace Fast8
def lowerCell (x y t : ℕ) : Plane := ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩
def packedCells : ℕ → ℕ → List Plane
  | 0, _ => []
  | n+1, w => lowerCell (w%16) ((w >>> 4)%16) ((w >>> 8)%2) :: packedCells n (w >>> 9)
def anchor := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 0 2 0, lowerCell 0 2 1, lowerCell 0 3 0, lowerCell 0 3 1]
def q0 : OrbitData := let reps := [packedSlots 8 0x2515131203020100, packedSlots 8 0x7776746403020100, packedSlots 8 0x1513120503020100, packedSlots 8 0x8477767403020100, packedSlots 8 0x7977767413030100, packedSlots 8 0x7615131210030200]; ⟨packedCells 8 0x88c040320880420000,reps,reps.map mark,(packedPairs 12 0xec5020400431082000500040003000202410e8000010000).toArray⟩
def q1 : OrbitData := let reps := [packedSlots 8 0x2513120503020100, packedSlots 8 0x8477766403020100, packedSlots 8 0x7976757413030100, packedSlots 8 0x7615141310030200, packedSlots 8 0x8584231310030100, packedSlots 8 0x7976660504030200]; ⟨packedCells 8 0x814040320880420000,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q2 : OrbitData := let reps := [packedSlots 8 0x1514131203020100, packedSlots 8 0x7776746413030100, packedSlots 8 0x841311100e030100]; ⟨packedCells 8 0x888460201880420000,reps,reps.map mark,(packedPairs 12 0xf0200020f020002024100010e800000024100010e800000).toArray⟩
def q3 : OrbitData := let reps := [packedSlots 8 0x2726151413120100, packedSlots 8 0x7774656452130100, packedSlots 8 0x1716151403020100, packedSlots 8 0x7776676454130300, packedSlots 8 0x84110f0e0c030100, packedSlots 8 0x211e1311100e0300]; ⟨packedCells 8 0x908862211880420000,reps,reps.map mark,(packedPairs 12 0xd0500050f440004044300030e420002048100010c400000).toArray⟩
def q4 : OrbitData := let reps := [packedSlots 8 0x2524151413120200, packedSlots 8 0x7776757465640301, packedSlots 8 0x1514120504030200, packedSlots 8 0x8584777574030100, packedSlots 8 0x7977767466640300, packedSlots 8 0x2523151312100300]; ⟨packedCells 8 0x888440320104402000,reps,reps.map mark,(packedPairs 12 0xcc5040400831042000500040003000204810c4000010000).toArray⟩
def q5 : OrbitData := let reps := [packedSlots 8 0x2725241513120300, packedSlots 8 0x7776746564620300, packedSlots 8 0x1715130504030200, packedSlots 8 0x8584767472030100, packedSlots 8 0x7977766766030100, packedSlots 8 0x2322131210030200]; ⟨packedCells 8 0x90c460320104402000,reps,reps.map mark,(packedPairs 12 0xcc5040400831042000500040003000204810c4000010000).toArray⟩
def q6 : OrbitData := let reps := [packedSlots 8 0x2927262524131200, packedSlots 8 0x7776656463626003, packedSlots 8 0x7574656255520100, packedSlots 8 0x3734272415140302, packedSlots 8 0x8584821f0f0c0100, packedSlots 8 0x7d7a6a0705040302]; ⟨packedCells 8 0x914844320104402000,reps,reps.map mark,(packedPairs 12 0xd4403850005000406820a430c0004c10003000200010000).toArray⟩
def q7 : OrbitData := let reps := [packedSlots 8 0x2724151413120300, packedSlots 8 0x7774656462030100, packedSlots 8 0x1715141304030200, packedSlots 8 0x7776676664030100, packedSlots 8 0x848213110f0e0100, packedSlots 8 0x21201311100e0100]; ⟨packedCells 8 0x90c442301104402000,reps,reps.map mark,(packedPairs 12 0xd0500050f440004044300030e420002048100010c400000).toArray⟩
def q8 : OrbitData := let reps := [packedSlots 8 0x2517151413120400, packedSlots 8 0x8577767574726403, packedSlots 8 0x7775746766640100, packedSlots 8 0x2523221514120302, packedSlots 8 0x2724151405030200, packedSlots 8 0x8475746562030100, packedSlots 8 0x7977766564620300, packedSlots 8 0x2725241312100300, packedSlots 8 0x85842120110e0100, packedSlots 8 0x7b78696805040302, packedSlots 8 0x82231311100f0e00, packedSlots 8 0x7b7a797876660703]; ⟨packedCells 8 0x8900a2211904402000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q9 : OrbitData := let reps := [packedSlots 8 0x2927261514131200, packedSlots 8 0x7776757463626003, packedSlots 8 0x7774656455520100, packedSlots 8 0x3734252415120302, packedSlots 8 0x841f110f0e0c0100, packedSlots 8 0x7d7b7a786a050302]; ⟨packedCells 8 0x91484431108c402000,reps,reps.map mark,(packedPairs 12 0xd4403850005000406820a430c0004c10003000200010000).toArray⟩
def q10 : OrbitData := let reps := [packedSlots 8 0x2917161514131200, packedSlots 8 0x7774676455540100, packedSlots 8 0x2927261514030200, packedSlots 8 0x7776656455520300, packedSlots 8 0x84211f1e110e0100, packedSlots 8 0x1f1311100f0e0c00]; ⟨packedCells 8 0x91448251108c402000,reps,reps.map mark,(packedPairs 12 0xd4500050d440004068300030c020002068100010c000000).toArray⟩
def q11 : OrbitData := let reps := [packedSlots 8 0x2515141312050302, packedSlots 8 0x8477767574640100, packedSlots 8 0x7977767574640301, packedSlots 8 0x2515141312100200, packedSlots 8 0x8584231311100e01, packedSlots 8 0x7b79787666050402]; ⟨packedCells 8 0x81444230100c822010,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q12 : OrbitData := let reps := [packedSlots 8 0x2517151413120502, packedSlots 8 0x8477767574726401, packedSlots 8 0x2725151412050302, packedSlots 8 0x8477757464620100, packedSlots 8 0x7977767574656403, packedSlots 8 0x2524151413121000]; ⟨packedCells 8 0x8940a221100c822010,reps,reps.map mark,(packedPairs 12 0xcc5040400831042000500040003000204810c4000010000).toArray⟩
def q13 : OrbitData := let reps := [packedSlots 8 0x2517161514131204, packedSlots 8 0x7775746766645401, packedSlots 8 0x2726241514050302, packedSlots 8 0x7977766564625203, packedSlots 8 0x858421201e110e01, packedSlots 8 0x82231311100f0e0c]; ⟨packedCells 8 0x89048051108c822010,reps,reps.map mark,(packedPairs 12 0xd4500050d440004068300030c020002068100010c000000).toArray⟩
def q14 : OrbitData := let reps := [packedSlots 8 0x2726151413120502, packedSlots 8 0x8477767574636201, packedSlots 8 0x7977767465645201, packedSlots 8 0x3725241513121002, packedSlots 8 0x2517161514120302, packedSlots 8 0x7775747372640100, packedSlots 8 0x7776757467645403, packedSlots 8 0x3525221514131200, packedSlots 8 0x842311100f0e0c01, packedSlots 8 0x7d7b7a7978660502, packedSlots 8 0x8584211e1311100e, packedSlots 8 0x7b7978766b680504]; ⟨packedCells 8 0x814844311088062010,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q15 : OrbitData := let reps := [packedSlots 8 0x2726171514131202, packedSlots 8 0x7776757472636201, packedSlots 8 0x7776746765645201, packedSlots 8 0x3725242215131202, packedSlots 8 0x842111100f0e0c01, packedSlots 8 0x7d7b7a7978680502]; ⟨packedCells 8 0x894844311088062010,reps,reps.map mark,(packedPairs 12 0xd4403850005000406820a430c0004c10003000200010000).toArray⟩
def patterns : Array OrbitData := #[q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15]
def lookup (j : ℕ) : Option (List ℕ) := (patterns[j]?).map (fun q => fastOptions 67 q.bases)
def bank0 : Array ℕ := #[66,2634,3398,4294,5194,5953,6984,6977,6977,6984,6977,8001,8454,8778,9546,10442,11338,12102,12417,12869,12864,12864,12869,12873,13193,13504,13504,13513,13897,14272,14272,14281,14601,14912,14912,14917,14980,14980,14981,15040,15040,15045,15045,15052,15041,15041,15043,15109,15119,15233,15233,15238,15624,15621,15617,15621,15617,15809,15818,16266,16321,16325,16321,16325,16321,16325,16330,16458,16897,16906,16965,16961,16965,16961,17153,17162,17285,17281,17285,17281,17285,17285,17285,17281,17292,17281,17295,17413,17411,17480,17478,17857,17857,17856,17862,17861,17920,17925,17925,18048,18054,18181,18240,18240,18245,18374,18373,18432,18437,18565,18560,18565,18693,18758,18752,18757,18880,18880,18886,19008,19013,19077,19200,19205,19270,19269,19268,19269]
def bank1 : Array ℕ := #[19268,19269,19268,19269,19265,19269,19271,19393,19397,19396,19396,19405,19396,19399,19461,19457,19653,19649,19649,19655,20168,20172,20161,20165,20163,20165,20161,20166,20549,20547,20678,20747,20750,20929,20933,20940,20929,20933,20931,20933,20929,20931,21061,21062,21445,21441,21454,21643,21638,21700,21700,21709,21700,21697,21893,21895,21960,21959,22465,22465,22469,22471,22597,22593,22597,22593,22597,22597,22596,22597,22596,22597,22596,22599,22661,22657,22661,22660,22661,22659,22663,22725,22725,22726,22789,22788,22789,22789,22789,22789,22790,22853,22852,22853,22853,22855,22917,22915,22917,22917,22913,22917,22919,22980,22981,22980,22980,22981,22977,22977,22981,22977,22981,22979,23118,23301,23310,23310,23310,23309,23301,23297,23309,23489,23493,23489,23493,23493]
def bank2 : Array ℕ := #[23499,23501,23493,23489,23489,23501,23681,23685,23685,23694,23694,23694,23685,23691,23681,23681,23685,23681,23685,23685,23694,23877,23875,24004,24006,24006,24005,24005,24004,24006,24006,24004,24006,24006,24006,24006,24004,24006,24006,24005,24005,24004,24006,24006,24004,24010,24010,24004,24004,24004,24004,24001,24001,24001,24012,24132,24132,24132,24133,24143,24261,24261,24261,24257,24269,24449,24449,24453,24449,24449,24449,24449,24449,24453,24453,24453,24463,24589,24769,24769,24769,24769,24773,24772,24772,24772,24772,24769,24769,24780,24897,24900,24901,24900,24900,24906,24906,24900,24900,24900,24900,24900,24900,24901,24901,24897,24897,24897,24901,24901,24901,24901,24901,24901,24897,24897,24897,24901,24901,24900,24897,24897,24897,24901,24901,24901,24897,24897]
def bank3 : Array ℕ := #[24901,24901,24901,24900,24897]
def banks : Array (Array ℕ) := #[bank0,bank1,bank2,bank3]
def node (id : ℕ) : ℕ × ℕ := let a:=(banks[id/128]!)[id%128]!; (a%64,a/64)
def start := mark (anchor.map (slot 67 9 0))
theorem start_exact : start = 2221426517357746485690822574416341044485771159468054245416722710734302948980864944957017241965035585 := by decide +kernel
theorem registered : patterns.all (registeredOrbit 67 9) = true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem ruled_out : check 15 lookup node 5 0 2221426517357746485690822574416341044485771159468054245416722710734302948980864944957017241965035585 = true := by decide +kernel
end Fast8
end PolyiamondLower

namespace PolyiamondLower
open A392363Cube OMA.S_oeis_a392363
theorem bound7 (S : Finset Plane) (c : Cover S 7) : 12<S.card := by
  apply fast_bound (M:=67) (skew:=9) (by decide) Fast7.anchor (by decide +kernel)
    Fast7.patterns (by decide +kernel) Fast7.registered Fast7.node 4 _ S c
  change check 12 Fast7.lookup Fast7.node 4 0 Fast7.start=true
  rw [Fast7.start_exact]; exact Fast7.ruled_out

theorem bound8 (S : Finset Plane) (c : Cover S 8) : 15<S.card := by
  apply fast_bound (M:=67) (skew:=9) (by decide) Fast8.anchor (by decide +kernel)
    Fast8.patterns (by decide +kernel) Fast8.registered Fast8.node 5 _ S c
  change check 15 Fast8.lookup Fast8.node 5 0 Fast8.start=true
  rw [Fast8.start_exact]; exact Fast8.ruled_out

theorem first_eight (n : ℕ) (hn : 1≤n) (ht : n≤8) : a n=(n^2+2*n+4)/5 := by
  by_cases h : n≤6
  · exact first_six n hn h
  obtain ⟨S,hs,hc,hu⟩ := upperWitness n hn (by omega)
  apply minimum_from_witnesses S hs hc hu
  intro T c
  have rem : n=7 ∨ n=8 := by omega
  rcases rem with rfl|rfl
  · exact bound7 T c
  · exact bound8 T c
end PolyiamondLower

namespace PolyiamondLower

structure Tip where
  depth : ℕ
  index : ℕ
  state : ℕ
deriving DecidableEq

def clipped (k : ℕ) (lookup : ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ)
    (cuts : List Tip) : ℕ → ℕ → ℕ → Bool
  | 0, id, s => cuts.contains ⟨0,id,s⟩
  | d+1, id, s =>
    if cuts.contains ⟨d+1,id,s⟩ then true else
    match lookup (node id).1 with
    | none => false
    | some r => (children k s r).zipIdx.all fun p => clipped k lookup node cuts d ((node id).2+p.2) p.1

def Pass (k : ℕ) (lookup : ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ) (t : Tip) :=
  check k lookup node t.depth t.index t.state=true

def Checked (k : ℕ) (lookup : ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ) (ts : List Tip) :=
  ∀ t∈ts, Pass k lookup node t

theorem cnil {k lookup node} : Checked k lookup node [] := by intro t ht;simp at ht
theorem ccons {k lookup node t ts} (h : Pass k lookup node t) (hs : Checked k lookup node ts) :
    Checked k lookup node (t::ts) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h
  · exact hs x hx

theorem close_cuts {k lookup node cuts} (hc : Checked k lookup node cuts) (t : Tip)
    (c : clipped k lookup node cuts t.depth t.index t.state=true) : Pass k lookup node t := by
  obtain ⟨d,id,s⟩ := t
  change check k lookup node d id s=true
  induction d generalizing id s with
  | zero => exact hc ⟨0,id,s⟩ (List.contains_iff_mem.mp c)
  | succ d ih =>
    change clipped k lookup node cuts (d+1) id s=true at c
    unfold clipped at c
    split at c
    · rename_i h
      exact hc _ (List.contains_iff_mem.mp h)
    · cases he : lookup (node id).1 with
      | none => simp [he] at c
      | some r =>
        simp only [he] at c
        unfold check; rw [he]
        apply List.all_eq_true.mpr
        intro p hp
        exact ih _ _ (List.all_eq_true.mp c p hp)

end PolyiamondLower

namespace PolyiamondLower.Sieve

def offsets : ℕ → ℕ → ℕ → List ℕ
  | 0, off, f => if f.testBit 0 then [off] else []
  | d+1, off, f => if f=0 then [] else
    let w := 2^d
    offsets d off (f % (2^(12*w))) ++ offsets d (off+w) (f >>> (12*w))

def check (edge : ℕ → ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d+1, id, s =>
    match edge (node id).1 s with
    | none => false
    | some r => r.zipIdx.all fun p => check edge node d ((node id).2+p.2) p.1
end PolyiamondLower.Sieve

namespace PolyiamondLower.Sieve

theorem orbit_positions {M skew : ℕ} (hM : 0<M) (q : OrbitData) (hr : registeredOrbit M skew q=true)
    {S : Finset A392363Cube.Plane} (f : A392363Cube.lattice ≃g A392363Cube.lattice)
    (hf : ∀ p∈q.pts,f p∈S) :
    ∃ l∈q.reps, ∃ t<M, (∀ j∈l,j<2*M) ∧
      ∀ j∈l, ∃ x∈S,turnKey M t j=slot M skew 0 x := by
  obtain ⟨i,hi,b,off,ho,eq⟩ := quotient_complete M skew hM f
  have iok := List.all_eq_true.mp hr i (List.mem_range.mpr (Finset.mem_range.mp hi))
  have ok := List.all_eq_true.mp iok b (by cases b <;> simp)
  unfold registration at ok
  cases ruleEq : q.rules[2*i+b.toNat]? with
  | none => simp [ruleEq] at ok
  | some pair =>
    obtain ⟨r,s⟩ := pair
    cases lEq : q.reps[r]? with
    | none => simp [ruleEq,lEq] at ok
    | some l =>
      cases aEq : q.bases[r]? with
      | none => simp [ruleEq,lEq,aEq] at ok
      | some a =>
        simp only [ruleEq,lEq,aEq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
        obtain ⟨⟨⟨hs,hbound⟩,ha⟩,hmatch⟩ := ok
        refine ⟨l,List.mem_iff_getElem?.mpr ⟨_,lEq⟩,(s+off)%M,Nat.mod_lt _ hM,
          fun j hj => by simpa using List.all_eq_true.mp hbound j hj,?_⟩
        intro k hk
        obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp hmatch k hk))
        exact ⟨f p,hf _ hp,by rw [eq,slot_shifted M skew off hM,he,turn_comp]⟩

theorem group_hits {α : Type*} {key : α → ℕ} {S : Finset α} {M t s k : ℕ}
    (hs : Supported key S s) (hk : S.card≤k) (l : List ℕ) (hu : l.Nodup)
    (hb : ∀ j∈l,j<2*M) (hc : ∀ j∈l, ∃ x∈S,turnKey M t j=key x)
    (hbig : k < s%63 + l.length) : ∃ j∈l, s.testBit (6*turnKey M t j)=true := by
  classical
  let a := s.bitIndices.toFinset
  let b := l.toFinset.image (fun j => 6*turnKey M t j)
  let z := S.image (fun x => 6*key x)
  have ha : a ⊆ z := by
    intro j hj
    obtain ⟨x,hx,he⟩ := hs j (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hj))
    exact Finset.mem_image.mpr ⟨x,hx,he.symm⟩
  have hbs : b ⊆ z := by
    intro w hw
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x,hx,he⟩ := hc j (List.mem_toFinset.mp hj)
    exact Finset.mem_image.mpr ⟨x,hx,by rw [he]⟩
  have ax : s%63≤a.card := by
    have eq := six_power_sum s.bitIndices (fun j hj => by
      obtain ⟨x,_,he⟩ := hs j (Nat.mem_bitIndices.mp hj)
      exact ⟨key x,he⟩)
    rw [Nat.sum_map_two_pow_bitIndices] at eq
    rw [show a.card=s.bitIndices.length from List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    exact eq.le.trans (Nat.mod_le _ _)
  have bx : b.card=l.length := by
    unfold b
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hu]
    intro j hj v hv he
    have e : (j+2*t) ≡ (v+2*t) [MOD 2*M] := by
      change (j+2*t)%(2*M)=(v+2*t)%(2*M)
      change 6*turnKey M t j=6*turnKey M t v at he
      unfold turnKey at he
      omega
    exact (Nat.ModEq.add_right_cancel' _ e).eq_of_lt_of_lt (hb _ (List.mem_toFinset.mp hj)) (hb _ (List.mem_toFinset.mp hv))
  by_contra! hn
  have hd : Disjoint a b := Finset.disjoint_left.mpr (by
    intro j ha' hb'
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb'
    have := Nat.mem_bitIndices.mp (List.mem_toFinset.mp ha')
    simp [hn _ (List.mem_toFinset.mp hw)] at this)
  have total := (Finset.card_le_card (Finset.union_subset ha hbs)).trans (show z.card≤S.card from Finset.card_image_le)
  rw [Finset.card_union_of_disjoint hd,bx] at total
  omega

theorem one_hit {M t j s : ℕ} (ht : t<M) (hj : j<2*M)
    (h : s.testBit (6*turnKey M t j)=true) :
    (((s ||| (s <<< (12*M))) >>> (6*j)).testBit (12*t))=true := by
  rw [Nat.testBit_shiftRight,Nat.testBit_or,Bool.or_eq_true]
  by_cases hlt : j+2*t<2*M
  · left
    rw [turnKey,Nat.mod_eq_of_lt hlt] at h
    rwa [show 6*j+12*t=6*(j+2*t) by omega]
  · right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
    refine ⟨by simp only [decide_eq_true_eq];omega,?_⟩
    rw [turnKey,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
    rwa [show 6*j+12*t-12*M=6*(j+2*t-2*M) by omega]

theorem mem_offsets (d off f t : ℕ) (ht : t<2^d) (hb : f.testBit (12*t)=true) :
    off+t∈offsets d off f := by
  induction d generalizing off f t with
  | zero =>
    have e : t=0 := by simpa using ht
    subst t
    simpa [offsets,hb] using (show True from True.intro)
  | succ d ih =>
    have hf : f≠0 := by intro e; simp [e] at hb
    simp only [offsets,if_neg hf,List.mem_append]
    by_cases lo : t<2^d
    · exact Or.inl (ih _ _ _ lo (by rw [Nat.testBit_mod_two_pow,Bool.and_eq_true];exact ⟨by simp only [decide_eq_true_eq];omega,hb⟩))
    · right
      have bound : t-2^d<2^d := by rw [pow_succ] at ht;omega
      have sub : (f >>> (12*2^d)).testBit (12*(t-2^d))=true := by
        rw [Nat.testBit_shiftRight,show 12*2^d+12*(t-2^d)=12*t by omega];exact hb
      simpa only [show off+2^d+(t-2^d)=off+t by omega] using ih (off+2^d) _ _ bound sub
end PolyiamondLower.Sieve

namespace PolyiamondLower.Sieve
open A392363Cube

theorem check_sound {α : Type*} {key : α→ℕ} {S : Finset α}
    {edge : ℕ → ℕ → Option (List ℕ)} (good : ∀ j s, Supported key S s →
      ∀ r, edge j s=some r → ∃ m∈r, Supported key S m)
    (node : ℕ→ℕ×ℕ) (d id s : ℕ) (hs : Supported key S s) :
    check edge node d id s=false := by
  induction d generalizing id s with
  | zero => rfl
  | succ d ih =>
    unfold check
    cases hr : edge (node id).1 s with
    | none => rfl
    | some row =>
      rw [Bool.eq_false_iff]
      intro pass
      obtain ⟨m,hm,valid⟩ := good _ _ hs _ hr
      obtain ⟨w,hw⟩ := List.mem_iff_getElem?.mp hm
      have yes := List.all_eq_true.mp pass (_,w) (List.mk_mem_zipIdx_iff_getElem?.mpr hw)
      exact Bool.noConfusion ((ih ((node id).2+w) m valid).symm.trans yes)

end PolyiamondLower.Sieve

namespace PolyiamondLower.Sieve


def clipped (edge : ℕ → ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ)
    (cuts : List Tip) : ℕ → ℕ → ℕ → Bool
  | 0, id, s => cuts.contains ⟨0,id,s⟩
  | d+1, id, s =>
    if cuts.contains ⟨d+1,id,s⟩ then true else
    match edge (node id).1 s with
    | none => false
    | some r => r.zipIdx.all fun p => clipped edge node cuts d ((node id).2+p.2) p.1

def Pass (edge : ℕ → ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ) (t : Tip) :=
  check edge node t.depth t.index t.state=true

def Checked (edge : ℕ → ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ) (ts : List Tip) :=
  ∀ t∈ts, Pass edge node t

theorem cnil {edge node} : Checked edge node [] := by intro t ht;simp at ht
theorem ccons {edge node t ts} (h : Pass edge node t) (hs : Checked edge node ts) :
    Checked edge node (t::ts) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact h
  · exact hs x hx

theorem close_cuts {edge node cuts} (hc : Checked edge node cuts) (t : Tip)
    (c : clipped edge node cuts t.depth t.index t.state=true) : Pass edge node t := by
  obtain ⟨d,id,s⟩ := t
  change check edge node d id s=true
  induction d generalizing id s with
  | zero => exact hc ⟨0,id,s⟩ (List.contains_iff_mem.mp c)
  | succ d ih =>
    change clipped edge node cuts (d+1) id s=true at c
    unfold clipped at c
    split at c
    · rename_i h
      exact hc _ (List.contains_iff_mem.mp h)
    · cases he : edge (node id).1 s with
      | none => simp [he] at c
      | some r =>
        simp only [he] at c
        unfold check; rw [he]
        apply List.all_eq_true.mpr
        intro p hp
        exact ih _ _ (List.all_eq_true.mp c p hp)

end PolyiamondLower.Sieve

namespace PolyiamondLower.Correlation

def digit (x i : ℕ) : ℕ := x / 64^i % 64

theorem add_digit {x y : ℕ} (h : ∀ i, digit x i+digit y i<64) (i : ℕ) :
    digit (x+y) i = digit x i+digit y i := by
  unfold digit at h
  have quot (j : ℕ) : (x+y)/64^j = x/64^j+y/64^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih,Nat.add_div (by decide : 0<64),
        if_neg (Nat.not_le_of_lt (h j)),Nat.add_zero,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  unfold digit
  rw [quot,Nat.add_mod,Nat.mod_eq_of_lt (h i)]

theorem digit_bit (x i b : ℕ) (hb : b<6) :
    (digit x i).testBit b = x.testBit (6*i+b) := by
  unfold digit
  rw [show 64^i=2^(6*i) by rw [pow_mul];rfl, show 64=2^6 by decide,
    Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp [hb,Nat.add_comm]

theorem sparse_digit {x : ℕ} (h : ∀ i, x.testBit i=true → 6∣i) (j : ℕ) :
    digit x j=(x.testBit (6*j)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro b
  match b with
  | 0 => rw [digit_bit _ _ _ (by decide),Nat.add_zero]; cases x.testBit (6*j) <;> rfl
  | b+1 =>
    have tiny : (x.testBit (6*j)).toNat < 2^(b+1) := by
      have pos := Nat.two_pow_pos b
      cases x.testBit (6*j) <;> simp [pow_succ] <;> omega
    rw [Nat.testBit_lt_two_pow tiny]
    by_cases hh : b+1<6
    · rw [digit_bit _ _ _ hh]
      cases he : x.testBit (6*j+(b+1)) with
      | false => rfl
      | true => have ⟨v,hv⟩ := h _ he;omega
    · apply Nat.testBit_lt_two_pow
      exact (Nat.mod_lt _ (by decide : 0<64)).trans_le
        (show 2^6≤2^(b+1) from Nat.pow_le_pow_right (by decide) (by omega))

theorem shift_digit (x e i : ℕ) :
    digit (x*64^e) i = if e ≤ i then digit x (i-e) else 0 := by
  unfold digit
  split
  · rename_i he
    conv_lhs => rw [show i=(i-e)+e by omega,pow_add]
    rw [Nat.mul_div_mul_right _ _ (by positivity)]
  · rename_i he
    have he' : e=i+(e-i-1)+1 := by omega
    have hv : 64^e=64^i*(64^(e-i-1)*64) := by
      rw [←Nat.mul_assoc,←pow_add,←pow_succ,←he']
    rw [hv,←Nat.mul_assoc]
    have eq : x*64^i*(64^(e-i-1)*64)=(x*64^(e-i-1)*64)*64^i := by ring
    rw [eq,Nat.mul_div_cancel _ (by positivity),Nat.mul_mod_left]

def weight (B : ℕ) (l : List ℕ) := (l.map (fun j => 64^(B-j))).sum

theorem product_digits {x B : ℕ} (hx : ∀ i,digit x i≤1) (l : List ℕ) (small : l.length<64) :
    (∀ i, digit (x*weight B l) i≤l.length) ∧
    ∀ i, digit (x*weight B l) i =
      (l.map (fun j => if B-j ≤ i then digit x (i-(B-j)) else 0)).sum := by
  induction l with
  | nil => simp [weight,digit]
  | cons a l ih =>
    have tail := ih (by simp at small;omega)
    have lim (c : ℕ) : digit (x*64^(B-a)) c≤1 := by rw [shift_digit];split <;> simp [hx]
    have eq (c : ℕ) : digit (x*weight B (a::l)) c =
        digit (x*64^(B-a)) c+digit (x*weight B l) c := by
      change digit (x*(64^(B-a)+weight B l)) c=_
      rw [Nat.mul_add,add_digit (fun i => by have := lim i;have := tail.1 i;simp at small;omega)]
    constructor
    · intro i;rw [eq];have := lim i;have := tail.1 i;simp;omega
    · intro i;rw [eq,shift_digit,tail.2];rfl
end PolyiamondLower.Correlation

namespace PolyiamondLower.Correlation
open PolyiamondLower.Sieve

theorem digit_drop (x B i : ℕ) : digit (x >>> (6*B)) i = digit x (B+i) := by
  unfold digit
  rw [Nat.shiftRight_eq_div_pow,show 2^(6*B)=64^B by rw [pow_mul];rfl,
    Nat.div_div_eq_div_mul,pow_add]

theorem scale_digits {x : ℕ} (h : ∀ i,digit x i≤1) (a : ℕ) (ha : a<64) (i : ℕ) :
    digit (a*x) i = a*digit x i := by
  induction a generalizing i with
  | zero => simp [digit]
  | succ a ih =>
    rw [Nat.succ_mul,add_digit,ih (by omega),Nat.succ_mul]
    intro j
    rw [ih (by omega)]
    have hj := h j
    interval_cases z : digit x j <;> simp_all

def flag (B need lanes z w : ℕ) : ℕ :=
  ((((z*w) >>> (6*B)) + (16-need)*lanes) >>> 4) &&& lanes

theorem dup_sparse {α : Type*} {key : α→ℕ} {U : Finset α} {s : ℕ} (hs : Supported key U s)
    (M i : ℕ) (h : (s ||| (s <<< (12*M))).testBit i=true) : 6∣i := by
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨hi,h⟩
  · obtain ⟨x,_,he⟩ := hs _ h;exact ⟨_,he⟩
  · obtain ⟨x,_,he⟩ := hs _ h; exact ⟨key x+2*M,by omega⟩

theorem count_missing {α : Type*} {key : α→ℕ} {U : Finset α} {M t s k : ℕ}
    (hs : Supported key U s) (hk : U.card≤k) (l : List ℕ) (hu : l.Nodup)
    (hb : ∀ j∈l,j<2*M) (hc : ∀ j∈l,∃ x∈U,turnKey M t j=key x) :
    l.length-(k-s%63) ≤ (l.filter (fun j => s.testBit (6*turnKey M t j))).length := by
  let hit := fun j => s.testBit (6*turnKey M t j)
  let missing := l.filter fun j => !hit j
  have miss : s%63+missing.length≤k := by
    by_contra! hh
    obtain ⟨j,hj,h⟩ := group_hits hs hk missing (hu.filter _)
      (fun j hj => hb _ (List.mem_filter.mp hj).1) (fun j hj => hc _ (List.mem_filter.mp hj).1) hh
    have no := (List.mem_filter.mp hj).2
    simp [hit,h] at no
  have len := (List.filter_append_perm hit l).length_eq
  change l.length-(k-s%63)≤(l.filter hit).length
  change s%63+(l.filter (fun j => !hit j)).length≤k at miss
  rw [List.length_append] at len
  omega

theorem overlap_le (M t s : ℕ) (ht : t<M) (l : List ℕ) (hb : ∀ j∈l,j<2*M) :
    (l.filter (fun j => s.testBit (6*turnKey M t j))).length ≤
      (l.map (fun j => if 2*M-1-j ≤ (2*M-1)+2*t then
          digit (s ||| (s <<< (12*M))) ((2*M-1)+2*t-(2*M-1-j)) else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hb a (by simp)
    have tail := ih (fun w hw => hb _ (by simp [hw]))
    have le : 2*M-1-a≤(2*M-1)+2*t := by omega
    simp only [List.map_cons,List.sum_cons,if_pos le]
    cases h : s.testBit (6*turnKey M t a) with
    | false =>
      simp only [List.filter_cons,h,Bool.false_eq_true,if_false]
      exact tail.trans (Nat.le_add_left _ _)
    | true =>
      have bit := one_hit ht ha h
      rw [Nat.testBit_shiftRight] at bit
      have eq : (2*M-1)+2*t-(2*M-1-a)=a+2*t := by omega
      rw [eq]
      have positive : 0<digit (s ||| (s <<< (12*M))) (a+2*t) := by
        by_contra! hzero
        have err := digit_bit (s ||| (s <<< (12*M))) (a+2*t) 0 (by decide)
        rw [Nat.eq_zero_of_le_zero hzero,show 6*(a+2*t)+0=6*a+12*t by omega,bit] at err
        contradiction
      simp only [List.filter_cons,h,if_true,List.length_cons]
      omega

theorem flag_hit {α : Type*} {key : α→ℕ} {U : Finset α} {M t s k lanes : ℕ}
    (ht : t<M) (hl : ∀ i,digit lanes i≤1) (hlt : digit lanes (2*t)=1)
    (hs : Supported key U s) (hk : U.card≤k) (l : List ℕ) (h10 : l.length≤10)
    (hu : l.Nodup) (hb : ∀ j∈l,j<2*M) (hc : ∀ j∈l,∃ x∈U,turnKey M t j=key x) :
    (flag (2*M-1) (l.length-(k-s%63)) lanes (s ||| (s <<< (12*M))) (weight (2*M-1) l)).testBit (12*t)=true := by
  let z := s ||| (s <<< (12*M))
  let B := 2*M-1
  let need := l.length-(k-s%63)
  have hz (i : ℕ) : digit z i≤1 := by
    rw [sparse_digit (dup_sparse hs M)];cases z.testBit (6*i) <;> decide
  have dig := product_digits (B:=B) hz l (by omega)
  have localb (j : ℕ) : digit ((z*weight B l) >>> (6*B)) j≤10 := by rw [digit_drop];exact (dig.1 _).trans h10
  have hh : need≤digit ((z*weight B l) >>> (6*B)) (2*t) := by
    rw [digit_drop,dig.2]
    exact (count_missing hs hk l hu hb hc).trans (overlap_le M t s ht l hb)
  have hn : need≤10 := (Nat.sub_le _ _).trans h10
  have bias : 16-need<64 := by omega
  have da (j : ℕ) := scale_digits hl (16-need) bias j
  have db (j : ℕ) : digit ((16-need)*lanes) j≤16 := by
    rw [da];have hj := hl j;interval_cases hj' : digit lanes j <;> simp_all
  have plus := add_digit (x:=(z*weight B l) >>> (6*B)) (y:=(16-need)*lanes)
    (fun i => by have := localb i;have := db i;omega) (2*t)
  rw [da,hlt,Nat.mul_one] at plus
  have hlbit := digit_bit lanes (2*t) 0 (by decide)
  rw [hlt,show 6*(2*t)+0=12*t by omega] at hlbit
  unfold flag
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine ⟨?_,hlbit.symm.trans (by decide)⟩
  change ((((z*weight B l) >>> (6*B)) + (16-need)*lanes) >>> 4).testBit (12*t)=true
  rw [Nat.testBit_shiftRight,show 4+12*t=6*(2*t)+4 by omega,←digit_bit _ _ _ (by decide)]
  rw [plus,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have := localb (2*t)
  omega
end PolyiamondLower.Correlation

namespace PolyiamondLower.Correlation
open A392363Cube PolyiamondLower.Sieve

structure Piece where
  bits : ℕ
  reverseWeight : ℕ
  cells : ℕ
deriving DecidableEq

def piece (M : ℕ) (l : List ℕ) : Piece := ⟨mark l,weight (2*M-1) l,l.length⟩

def moves (M depth lanes k s : ℕ) (pieces : List Piece) : List ℕ :=
  let z := s ||| (s <<< (12*M))
  let free := k-s%63
  pieces.flatMap fun p =>
    (Sieve.offsets depth 0 (flag (2*M-1) (p.cells-free) lanes z p.reverseWeight)).map
      fun t => s ||| turnMask M t p.bits


theorem good_moves {M skew k depth lanes s : ℕ} (hM : 0<M) (hD : M≤2^depth)
    (hL : ∀ i,digit lanes i≤1) (hT : ∀ t<M,digit lanes (2*t)=1) (q : OrbitData)
    (hr : registeredOrbit M skew q=true) (hn : ∀ l∈q.reps,l.Nodup ∧ l.length≤10)
    {U : Finset Plane} (f : lattice ≃g lattice) (hf : ∀ p∈q.pts, f p∈U)
    (hk : U.card≤k) (hs : Supported (slot M skew 0) U s) :
    ∃ v∈moves M depth lanes k s (q.reps.map (piece M)), Supported (slot M skew 0) U v := by
  obtain ⟨l,hl,t,ht,hb,hc⟩ := orbit_positions hM q hr f hf
  have gateOK := flag_hit ht hL (hT t ht) hs hk l (hn _ hl).2 (hn _ hl).1 hb hc
  have enabled := mem_offsets depth 0 _ t (ht.trans_le hD) gateOK
  simp only [Nat.zero_add] at enabled
  have so : Supported (slot M skew 0) U (turnMask M t (mark l)) := by
    rw [turn_mark M t ht l hb]
    apply mark_supported
    intro j hj
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact hc _ hv
  have joined := supported_join hs so
  refine ⟨_,?_,joined⟩
  exact List.mem_flatMap.mpr ⟨piece M l,List.mem_map.mpr ⟨l,hl,rfl⟩,List.mem_map.mpr ⟨t,enabled,rfl⟩⟩

theorem lower_bound {M skew k n : ℕ} (hM : 0<M) (depth lanes : ℕ) (hD : M≤2^depth)
    (hL : ∀ i,digit lanes i≤1) (hT : ∀ t<M,digit lanes (2*t)=1) (A : List Plane) (hA : shape n A=true)
    (P : Array OrbitData) (hP : P.all (fun q => shape n q.pts)=true)
    (hR : P.all (registeredOrbit M skew)=true)
    (hN : P.all (fun q => q.reps.all (fun l => decide (l.Nodup ∧ l.length≤10)))=true)
    (node : ℕ→ℕ×ℕ) (d : ℕ)
    (pass : Sieve.check (fun j s => (P[j]?).map (fun q => moves M depth lanes k s (q.reps.map (piece M)))) node d 0
      (mark (A.map (slot M skew 0)))=true) (S : Finset Plane) (c : Cover S n) : k<S.card := by
  by_contra! hk
  obtain ⟨f,hf⟩ := embedded c A hA
  let U := Img f.symm S
  have small : U.card≤k := (Finset.card_map _).le.trans hk
  have hU : Cover U n := cover_img c _
  have hs : Supported (slot M skew 0) U (mark (A.map (slot M skew 0))) := by
    apply mark_supported
    intro j hj
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
    exact ⟨x,Finset.mem_map.mpr ⟨f x,hf _ hx,f.symm_apply_apply x⟩,rfl⟩
  apply Bool.noConfusion ((Sieve.check_sound (S:=U) (key:=slot M skew 0) ?_ node d 0 _ hs).symm.trans pass)
  intro j s ss row hr
  cases he : P[j]? with
  | none => simp [he] at hr
  | some q =>
    simp only [he,Option.map_some,Option.some.injEq] at hr
    subst row
    have mem : q∈P := Array.mem_iff_getElem?.mpr ⟨_,he⟩
    obtain ⟨g,hg⟩ := embedded hU q.pts (Array.all_eq_true_iff_forall_mem.mp hP q mem)
    exact good_moves hM hD hL hT q (Array.all_eq_true_iff_forall_mem.mp hR q mem)
      (fun l hl => of_decide_eq_true (List.all_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp hN q mem) l hl)) g hg small ss
end PolyiamondLower.Correlation

namespace PolyiamondLower
open A392363Cube
namespace Fast10
def lowerCell (x y t : ℕ) : Plane := ⟨((x:ℤ),(y:ℤ),(if t=0 then 0 else 1)-(x:ℤ)-(y:ℤ)),by unfold height; dsimp only; split <;> omega⟩
def packedCells : ℕ → ℕ → List Plane
  | 0, _ => []
  | n+1, w => lowerCell (w%16) ((w >>> 4)%16) ((w >>> 8)%2) :: packedCells n (w >>> 9)
def anchor := [lowerCell 0 0 0, lowerCell 0 0 1, lowerCell 0 1 0, lowerCell 0 1 1, lowerCell 0 2 0, lowerCell 0 2 1, lowerCell 0 3 0, lowerCell 0 3 1, lowerCell 0 4 0, lowerCell 0 4 1]
def q0 : OrbitData := let reps := [packedSlots 10 0x454443422d2c17160100, packedSlots 10 0xebead5d4bfbebdbc0302, packedSlots 10 0xe9e8d3d2bfbca8170100, packedSlots 10 0xea5945422f2e19180302, packedSlots 10 0x1d1c0706050403020100, packedSlots 10 0xfdfcfbfae5e403020100, packedSlots 10 0xedead9d6c3c2ac170300, packedSlots 10 0xea553f3e2b2817140300, packedSlots 10 0xfdfcfbfaf8110e030100, packedSlots 10 0xf3f00907060504030200, packedSlots 10 0x3f3d3c3a2b2817140300, packedSlots 10 0xedead9d6c7c5c4c20300]; ⟨packedCells 10 0x26231980c24020880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q1 : OrbitData := let reps := [packedSlots 10 0x432d2c19181716020100, packedSlots 10 0xebeae9e8d5d4be030201, packedSlots 10 0x19181607050403020100, packedSlots 10 0xfdfcfaebe9e803020100, packedSlots 10 0xedebeae8d9d6d4170300, packedSlots 10 0xea2d2b28191716140300]; ⟨packedCells 10 0x2221100cc24020880420000,reps,reps.map mark,(packedPairs 12 0x1ac5050400831f42000500040003000205811a4000010000).toArray⟩
def q2 : OrbitData := let reps := [packedSlots 10 0x432f2d2c191716030100, packedSlots 10 0xebeae8d5d4d2be030200, packedSlots 10 0x1b191707050403020100, packedSlots 10 0xfdfcfaeae8e603020100, packedSlots 10 0xedebead9d7d617030100, packedSlots 10 0xea2b2a28171614030200]; ⟨packedCells 10 0x2431180cc24020880420000,reps,reps.map mark,(packedPairs 12 0x1ac5050400831f42000500040003000205811a4000010000).toArray⟩
def q3 : OrbitData := let reps := [packedSlots 10 0x2f2d2c17160503020100, packedSlots 10 0xfcebead5d4d203020100, packedSlots 10 0xedeae9e8d5d217030100, packedSlots 10 0xea2f2c19181714030200, packedSlots 10 0x2d1b1716050403020100, packedSlots 10 0xfdfcebeae6d403020100, packedSlots 10 0xedeae9e8d7d617030100, packedSlots 10 0xea2b2a19181714030200, packedSlots 10 0xfdfcfa2b171413030100, packedSlots 10 0xeeedead6070504030200, packedSlots 10 0xfdfc2b29281714030100, packedSlots 10 0xedead9d8d60504030200]; ⟨packedCells 10 0x20521808064020880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q4 : OrbitData := let reps := [packedSlots 10 0x2d2c1716050403020100, packedSlots 10 0xfdfcebead5d403020100, packedSlots 10 0xedeae9e8d6d217030100, packedSlots 10 0xea2f2b19181714030200, packedSlots 10 0xfdfcfa2b281714030100, packedSlots 10 0xedead9d6070504030200]; ⟨packedCells 10 0x20402808064020880420000,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q5 : OrbitData := let reps := [packedSlots 10 0x2f2d2c1b181716040100, packedSlots 10 0xfdebeae9e6d5d4d20302, packedSlots 10 0xe9e8d7d6d5d4d2170100, packedSlots 10 0xea2f2d2c2b2a19180302, packedSlots 10 0x2f2c1b18050403020100, packedSlots 10 0xfdfce9e6d5d203020100, packedSlots 10 0xedead7d6d5d4d2170300, packedSlots 10 0xea2f2d2c2b2a17140300, packedSlots 10 0xfdfcfa29281312030100, packedSlots 10 0xefeed9d8070504030200, packedSlots 10 0xfa2b2928171413120300, packedSlots 10 0xefeeedead9d8d6070300]; ⟨packedCells 10 0x22402908464020880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q6 : OrbitData := let reps := [packedSlots 10 0x45442f2e2d2c17160100, packedSlots 10 0xebead5d4d3d2bdbc0302, packedSlots 10 0xe9e8d5d2bfbea8170100, packedSlots 10 0xea5943422f2c19180302, packedSlots 10 0x1d1c1b1a050403020100, packedSlots 10 0xfdfce7e6e5e403020100, packedSlots 10 0xedead7d6c3c0ac170300, packedSlots 10 0xea55413e2b2a17140300, packedSlots 10 0xfdfcfa1311100e030100, packedSlots 10 0xf3f1f0ee070504030200, packedSlots 10 0x3d3a2b29282617140300, packedSlots 10 0xedeadbd9d8d6c7c40300]; ⟨packedCells 10 0x26231908864020880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q7 : OrbitData := let reps := [packedSlots 10 0x31302f2e2d2c17160100, packedSlots 10 0xebead5d4d3d2d1d00302, packedSlots 10 0xe9e8d5d2c1beaa170100, packedSlots 10 0xea5743402f2c19180302, packedSlots 10 0xfdfcfa27241310030100, packedSlots 10 0xf1eeddda070504030200]; ⟨packedCells 10 0x24422908864020880420000,reps,reps.map mark,(packedPairs 12 0x1b44048500050004080217c31a0005c10003000200010000).toArray⟩
def q8 : OrbitData := let reps := [packedSlots 10 0x2f2e2c19181716030100, packedSlots 10 0xebe8d5d4d2be17030100, packedSlots 10 0x1b1a1918170403020100, packedSlots 10 0xebead7d6d4c017030100, packedSlots 10 0xfcfa1715131210030100, packedSlots 10 0x29282617151412030100]; ⟨packedCells 10 0x24221888460220880420000,reps,reps.map mark,(packedPairs 12 0x1b0500051dc40004054300031cc20002058100011a400000).toArray⟩
def q9 : OrbitData := let reps := [packedSlots 10 0x2f2c1b19181716040100, packedSlots 10 0xfdebeae9e8e6d5d20302, packedSlots 10 0xebe8d7d6d5d4d2170100, packedSlots 10 0xea2f2d2c2b2a19160302, packedSlots 10 0x2f2c1b19180403020100, packedSlots 10 0xfde9e8e6d5d203020100, packedSlots 10 0xebead7d6d5d4d2170300, packedSlots 10 0xea2f2d2c2b2a17160300, packedSlots 10 0xfcfa2928151312030100, packedSlots 10 0xefeeecd9d80705030200, packedSlots 10 0xfa292817151413120300, packedSlots 10 0xefeeedecead9d8070300]; ⟨packedCells 10 0x2240290c442220880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q10 : OrbitData := let reps := [packedSlots 10 0x2d191817160503020100, packedSlots 10 0xfcebeae9e8d403020100, packedSlots 10 0xedebeae9e8d417030100, packedSlots 10 0xea2d1918171614030200, packedSlots 10 0xfdfc2b17151412030100, packedSlots 10 0xefedecead60504030200]; ⟨packedCells 10 0x2051108c040320880420000,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q11 : OrbitData := let reps := [packedSlots 10 0x2f2e2d19181716020100, packedSlots 10 0xebeae9e8d5d4be170100, packedSlots 10 0x1b1a1918160503020100, packedSlots 10 0xedebeae8d7d4c0170300, packedSlots 10 0xfdfc1514131210030100, packedSlots 10 0xfc2b2926171514120300]; ⟨packedCells 10 0x24221888440320880420000,reps,reps.map mark,(packedPairs 12 0x1b0500051dc40004054300031cc20002058100011a400000).toArray⟩
def q12 : OrbitData := let reps := [packedSlots 10 0x2d1b1918171607040100, packedSlots 10 0xfdfaebeae9e8e6d40302, packedSlots 10 0xebe9e8d9d7d6d4170100, packedSlots 10 0xea2d2b2a281918160302, packedSlots 10 0x432f2c19180503020100, packedSlots 10 0xfce9e8d5d2be03020100, packedSlots 10 0xedebead5d4d3d2170300, packedSlots 10 0xea2f2e2d2c1716140300, packedSlots 10 0xfdfc3f29281512030100, packedSlots 10 0xefecd9d8c20504030200, packedSlots 10 0xfbfa2b17151413120300, packedSlots 10 0xefeeedecead607060300]; ⟨packedCells 10 0x20712014442320880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q13 : OrbitData := let reps := [packedSlots 10 0x2f1b1918171603020100, packedSlots 10 0xebeae9e8e6d203020100, packedSlots 10 0xebeae8d7d5d417030100, packedSlots 10 0xea2d2c2a191716030200, packedSlots 10 0xfc291715141312030100, packedSlots 10 0xefeeedecead805030200]; ⟨packedCells 10 0x22521888460201880420000,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q14 : OrbitData := let reps := [packedSlots 10 0x1b191817160704020100, packedSlots 10 0xfdfaebeae9e8e6030201, packedSlots 10 0xebeae8d9d7d6d4170100, packedSlots 10 0xea2d2b2a281917160302, packedSlots 10 0x432f2c19181603020100, packedSlots 10 0xebe9e8d5d2be03020100]; ⟨packedCells 10 0x20712014442201880420000,reps,reps.map mark,(packedPairs 12 0x811f401ac3050205851a44000500040003000200010000).toArray⟩
def q15 : OrbitData := let reps := [packedSlots 10 0x1b1a1917160504020100, packedSlots 10 0xedebeae8d7d6c0170100, packedSlots 10 0x2f2e2d2c191603020100, packedSlots 10 0xebeae9e8d5d2be170300, packedSlots 10 0xfc2b2928261514030100, packedSlots 10 0xfdfcfa17151413100300]; ⟨packedCells 10 0x224128100a2201880420000,reps,reps.map mark,(packedPairs 12 0x1dc500051b040004058300031a420002054100011cc00000).toArray⟩
def q16 : OrbitData := let reps := [packedSlots 10 0x1b191817160704030100, packedSlots 10 0xfdfaebeae9e8e6030200, packedSlots 10 0xebe8d9d7d6d417030100, packedSlots 10 0xea2d2b2a281916030200, packedSlots 10 0x432f2c19181703020100, packedSlots 10 0xeae9e8d5d2be03020100, packedSlots 10 0xebead5d4d3d217030100, packedSlots 10 0xea2f2e2d2c1716030200, packedSlots 10 0xfc3f2928171512030100, packedSlots 10 0xefecead9d8c205030200, packedSlots 10 0xfbfa1715141312030100, packedSlots 10 0xefeeedecea0706030200]; ⟨packedCells 10 0x20712014442301880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q17 : OrbitData := let reps := [packedSlots 10 0x31302f2e191817160100, packedSlots 10 0xebeae9e8d3d2d1d00302, packedSlots 10 0xebe8d5d4c1beaa170100, packedSlots 10 0xea5743402d2c19160302, packedSlots 10 0xfc272415131210030100, packedSlots 10 0xf1efeeecddda05030200]; ⟨packedCells 10 0x24422908862211880420000,reps,reps.map mark,(packedPairs 12 0x1b44048500050004080217c31a0005c10003000200010000).toArray⟩
def q18 : OrbitData := let reps := [packedSlots 10 0x1b1a1918171607040100, packedSlots 10 0xfdfaebeae9e8e7e60302, packedSlots 10 0xebe8d9d7d6d4c0170100, packedSlots 10 0xea412d2b2a2819160302, packedSlots 10 0x432f2e2c191803020100, packedSlots 10 0xe9e8d5d3d2be03020100, packedSlots 10 0xebead5d4d3d2be170300, packedSlots 10 0xea432f2e2d2c17160300, packedSlots 10 0xfc3f2928261512030100, packedSlots 10 0xefecdbd9d8c205030200, packedSlots 10 0xfbfa1715141312100300, packedSlots 10 0xf1efeeedecea07060300]; ⟨packedCells 10 0x207120900a2211880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q19 : OrbitData := let reps := [packedSlots 10 0x1b191817160706040100, packedSlots 10 0xfdfbfaebeae9e8e60302, packedSlots 10 0xebe8d9d7d6d4c2170100, packedSlots 10 0xea3f2d2b2a2819160302, packedSlots 10 0x43422f2c191803020100, packedSlots 10 0xe9e8d5d2bfbe03020100, packedSlots 10 0xebead5d4d3d2bc170300, packedSlots 10 0xea452f2e2d2c17160300, packedSlots 10 0xfc3f3c29281512030100, packedSlots 10 0xefecd9d8c5c205030200, packedSlots 10 0xfbfaf817151413120300, packedSlots 10 0xefeeedecea0907060300]; ⟨packedCells 10 0x206038900a2211880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q20 : OrbitData := let reps := [packedSlots 10 0x31301b1a191817160100, packedSlots 10 0xebe8d7d4c1c0aa170100, packedSlots 10 0x31302f2e191803020100, packedSlots 10 0xebead5d4c1beaa170300, packedSlots 10 0xfc292726241512030100, packedSlots 10 0x27241715141312100300]; ⟨packedCells 10 0x244228904a2211880420000,reps,reps.map mark,(packedPairs 12 0x1b4500051b440004080300031a020002080100011a000000).toArray⟩
def q21 : OrbitData := let reps := [packedSlots 10 0x1d1b1a19181716060100, packedSlots 10 0xfbebeae9e8e7e6e40302, packedSlots 10 0xebe8d7d4c3c2c0170100, packedSlots 10 0xea413f3e2d2a19160302, packedSlots 10 0x45422f2e191803020100, packedSlots 10 0xe9e8d3d2bfbc03020100, packedSlots 10 0xebead5d4bfbebc170300, packedSlots 10 0xea4543422d2c17160300, packedSlots 10 0xfc3d3c29261512030100, packedSlots 10 0xefecdbd8c5c405030200, packedSlots 10 0xf8171514131211100300, packedSlots 10 0xf1f0efeeedecea090300]; ⟨packedCells 10 0x226038904a2211880420000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q22 : OrbitData := let reps := [packedSlots 10 0x595843422f2d2c171600, packedSlots 10 0xebead5d4d2bfbea9a803, packedSlots 10 0x1b090807060504030200, packedSlots 10 0xfdfcfbfaf9f8e6030100, packedSlots 10 0xedead9d7d6c5c2ae0300, packedSlots 10 0x533f3c2b2a2817140300]; ⟨packedCells 10 0x24340204c06120104402000,reps,reps.map mark,(packedPairs 12 0x15c50a0401031ec200050004000300020b0114c000010000).toArray⟩
def q23 : OrbitData := let reps := [packedSlots 10 0x4543422d2c1917160300, packedSlots 10 0xebeae8d5d4bfbebc0300, packedSlots 10 0xebe9e8d3d2bfbc030100, packedSlots 10 0x45422f2e191816030200, packedSlots 10 0x1d191707060504030200, packedSlots 10 0xfdfcfbfaeae8e4030100, packedSlots 10 0xedebead9d6c3c2030100, packedSlots 10 0x3f3e2b28171614030200, packedSlots 10 0xfdfcfbfaf81715110100, packedSlots 10 0xf0ecea09070605040302, packedSlots 10 0x3f3d3c2b281715140100, packedSlots 10 0xedecead9d6c5c4c20302]; ⟨packedCells 10 0x2631180cc06120104402000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q24 : OrbitData := let reps := [packedSlots 10 0x47454443422d2c171600, packedSlots 10 0xebead5d4bfbebdbcba03, packedSlots 10 0xe9e8d3d2bfbcaba80100, packedSlots 10 0x595645422f2e19180302, packedSlots 10 0x331d1c07060504030200, packedSlots 10 0xfdfcfbfae5e4ce030100, packedSlots 10 0xedead9d6c3c2adac0300, packedSlots 10 0x55543f3e2b2817140300, packedSlots 10 0xfdfcfbfaf825110e0100, packedSlots 10 0xf3f0dc09070605040302, packedSlots 10 0x3f3d3c3b3a2b28171400, packedSlots 10 0xedead9d6c7c6c5c4c203]; ⟨packedCells 10 0x2653118cc06120104402000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q25 : OrbitData := let reps := [packedSlots 10 0x2f2d2c19181716030200, packedSlots 10 0x1b191817160504030200, packedSlots 10 0xedebeae8d7d6d4030100]; ⟨packedCells 10 0x2431108c040320104402000,reps,reps.map mark,(packedPairs 12 0x4205021d411f41054200021cc1000100001a401a400000).toArray⟩
def q26 : OrbitData := let reps := [packedSlots 10 0x2f2d2c18171605030200, packedSlots 10 0xfcebeae9d5d4d2030100, packedSlots 10 0xedeae9e8d5d4d2030100, packedSlots 10 0x2f2d2c19181714030200, packedSlots 10 0x2d1b1817160504030200, packedSlots 10 0xfdfcebeae9e6d4030100, packedSlots 10 0xedeae9e8d7d6d4030100, packedSlots 10 0x2d2b2a19181714030200, packedSlots 10 0xfdfcfa2b171413120100, packedSlots 10 0xefeeedead60705040302, packedSlots 10 0xfdfc2b29281714120100, packedSlots 10 0xefedead9d8d605040302]; ⟨packedCells 10 0x2052108c040320104402000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q27 : OrbitData := let reps := [packedSlots 10 0x2d2c1917160504030200, packedSlots 10 0xfdfcebeae8d5d4030100, packedSlots 10 0xedebeae9e8d6d2030100, packedSlots 10 0x2f2b1918171614030200, packedSlots 10 0xfdfcfa2b281715140100, packedSlots 10 0xedecead9d60705040302]; ⟨packedCells 10 0x2040288c040320104402000,reps,reps.map mark,(packedPairs 12 0x500040005000400030002000100000003000200010000).toArray⟩
def q28 : OrbitData := let reps := [packedSlots 10 0x2f2d2c17160504030200, packedSlots 10 0xfdfcebead5d4d2030100, packedSlots 10 0xedeae9e8d6d5d2030100, packedSlots 10 0x2f2c2b19181714030200, packedSlots 10 0x2d2c1b17160504030200, packedSlots 10 0xfdfcebeae6d5d4030100, packedSlots 10 0xedeae9e8d7d6d2030100, packedSlots 10 0x2f2b2a19181714030200, packedSlots 10 0xfdfcfa2b281714130100, packedSlots 10 0xeeedead9d60705040302, packedSlots 10 0xfdfcfa2b292817140100, packedSlots 10 0xedead9d8d60705040302]; ⟨packedCells 10 0x2040290c040320104402000,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q29 : OrbitData := let reps := [packedSlots 10 0x312f2e2d2c1a17160300, packedSlots 10 0xebeae7d5d4d3d2d00300, packedSlots 10 0xe9e8d5d2c1c0be030100, packedSlots 10 0x4341402f2c1918030200, packedSlots 10 0xfdfcfa27261713100100, packedSlots 10 0xf1eeeadbda0705040302]; ⟨packedCells 10 0x24412908860320104402000,reps,reps.map mark,(packedPairs 12 0x1b44048500050004080217c31a0005c10003000200010000).toArray⟩
def q30 : OrbitData := let reps := [packedSlots 10 0x5b45442f2e2d2c171600, packedSlots 10 0xe9e8d5d2bfbea9a80100, packedSlots 10 0x1f1d1c1b1a0504030200, packedSlots 10 0xedead7d6c3c0afac0300, packedSlots 10 0xfdfcfa1311100f0e0100, packedSlots 10 0x513d3a2b292826171400]; ⟨packedCells 10 0x2833118c844320104402000,reps,reps.map mark,(packedPairs 12 0x160500051e4400040a4300031c4200020b01000114c00000).toArray⟩
def q31 : OrbitData := let reps := [packedSlots 10 0x43422f2c1b1918171600, packedSlots 10 0xebeae9e8e6d5d2bfbe03, packedSlots 10 0x2f1b1918070604030200, packedSlots 10 0xfdfbfae9e8e6d2030100, packedSlots 10 0xebead9d7d6d5d4c20300, packedSlots 10 0x3f2d2c2b2a2817160300]; ⟨packedCells 10 0x22521888466030104402000,reps,reps.map mark,(packedPairs 12 0x1845078400c31f0200050004000300020841178000010000).toArray⟩
def q32 : OrbitData := let reps := [packedSlots 10 0x2f2c1918171605040200, packedSlots 10 0xfdfcebeae9e8d5d20301, packedSlots 10 0xedebeae8d6d5d4d20100, packedSlots 10 0x2f2d2c2b191716140302]; ⟨packedCells 10 0x2040290c442201104402000,reps,reps.map mark,(packedPairs 12 0x1ac3050200811f4005811a401a4305820003000200010000).toArray⟩
def q33 : OrbitData := let reps := [packedSlots 10 0x312d1b1a191817160400, packedSlots 10 0xebe9e8d7d6d4c1c00100, packedSlots 10 0x312f2e2c191805030200, packedSlots 10 0xedebead5d4d2c1be0300, packedSlots 10 0xfdfc2928272615120100, packedSlots 10 0xfa2b2717151413121000]; ⟨packedCells 10 0x245120900a2211904402000,reps,reps.map mark,(packedPairs 12 0x1b4500051b440004080300031a020002080100011a000000).toArray⟩
def q34 : OrbitData := let reps := [packedSlots 10 0x312f2e1b191817160200, packedSlots 10 0xebeae9e8e6d3d2d00301, packedSlots 10 0xebeae8d7d5d4c1be0100, packedSlots 10 0x43402d2c2a1917160302, packedSlots 10 0xfc292715141312100100, packedSlots 10 0xf1efeeedecdad8050302]; ⟨packedCells 10 0x2451290886221100c402000,reps,reps.map mark,(packedPairs 12 0x1b44048500050004080217c31a0005c10003000200010000).toArray⟩
def q35 : OrbitData := let reps := [packedSlots 10 0x312f1b1a191817160200, packedSlots 10 0xebeae8d7d5d4c1c00100, packedSlots 10 0x312f2e1b191816030200, packedSlots 10 0xebeae8d7d5d4c1be0300, packedSlots 10 0xfc292726151413120100, packedSlots 10 0xfc292717151413121000]; ⟨packedCells 10 0x2451209486221100c402000,reps,reps.map mark,(packedPairs 12 0x1b4500051b440004080300031a020002080100011a000000).toArray⟩
def q36 : OrbitData := let reps := [packedSlots 10 0x312f2e1a191817160300, packedSlots 10 0xebeae9e8e7d3d2d00300, packedSlots 10 0xebe8d5d4c1c0be030100, packedSlots 10 0x4341402d2c1916030200, packedSlots 10 0xfc272617151312100100, packedSlots 10 0xf1efeeeceadbda050302]; ⟨packedCells 10 0x2441290886221180c402000,reps,reps.map mark,(packedPairs 12 0x1b44048500050004080217c31a0005c10003000200010000).toArray⟩
def q37 : OrbitData := let reps := [packedSlots 10 0x312e1b1a191817160300, packedSlots 10 0xebe8d7d4c1c0be030100, packedSlots 10 0x312f2e1a191817030200, packedSlots 10 0xebead5d4c1c0be030100, packedSlots 10 0xfc292726171512100100, packedSlots 10 0x27261715141312100100]; ⟨packedCells 10 0x2451209086221180c402000,reps,reps.map mark,(packedPairs 12 0x1b4500051b440004080300031a020002080100011a000000).toArray⟩
def q38 : OrbitData := let reps := [packedSlots 10 0x4731302f2e1918171600, packedSlots 10 0xebe8d5d4c1beabaa0100, packedSlots 10 0x3331301b1a1918030200, packedSlots 10 0xebead7d4c1c0adaa0300, packedSlots 10 0xfc272524151312100100, packedSlots 10 0x3b292726241715141200]; ⟨packedCells 10 0x2652211484431108c402000,reps,reps.map mark,(packedPairs 12 0x18c500051b8400040a83000319c200020ac1000117400000).toArray⟩
def q39 : OrbitData := let reps := [packedSlots 10 0x2f1d1b1a191817160600, packedSlots 10 0xfbebeae9e8e7e6e4d203, packedSlots 10 0xebe8d7d5d4c3c2c00100, packedSlots 10 0x413f3e2d2c2a19160302, packedSlots 10 0x45422f2e1b1918030200, packedSlots 10 0xe9e8e6d3d2bfbc030100]; ⟨packedCells 10 0x226038904a431108c402000,reps,reps.map mark,(packedPairs 12 0xc11f001843078208451784000500040003000200010000).toArray⟩
def q40 : OrbitData := let reps := [packedSlots 10 0x331d1c1b1a1918171600, packedSlots 10 0xebe8d7d4c3c0adac0100, packedSlots 10 0x4745442f2e1918030200, packedSlots 10 0xebead5d4bfbeaba80300, packedSlots 10 0xfc3d3b3a292615120100, packedSlots 10 0x25171514131211100e00]; ⟨packedCells 10 0x2471309c48251108c402000,reps,reps.map mark,(packedPairs 12 0x1b85000518c400040ac30003174200020a81000119c00000).toArray⟩
def q41 : OrbitData := let reps := [packedSlots 10 0x432f2e2d2c1918171602, packedSlots 10 0x1b1a1918160705040302, packedSlots 10 0xedebeae8d9d7d6d4c003]; ⟨packedCells 10 0x24221888440330900822010,reps,reps.map mark,(packedPairs 12 0x4207821d411f0107c200021c8100010000178017800000).toArray⟩
def q42 : OrbitData := let reps := [packedSlots 10 0x432f2c1b1a1918171604, packedSlots 10 0xfdebeae9e8e7e6d5d2be, packedSlots 10 0x2f2e2c1b191807040302, packedSlots 10 0xfdfae9e8e6d5d3d20100, packedSlots 10 0xebead9d7d6d5d4d2be03, packedSlots 10 0x432f2d2c2b2a28171600]; ⟨packedCells 10 0x22412014862211980822010,reps,reps.map mark,(packedPairs 12 0x1845078400c31f0200050004000300020841178000010000).toArray⟩
def q43 : OrbitData := let reps := [packedSlots 10 0x2f2d1b19181716050302, packedSlots 10 0xfcebeae9e8e6d4d20100]; ⟨packedCells 10 0x2250290c44230100c822010,reps,reps.map mark,(packedPairs 12 0x811f4000811f4005811a400001000005811a4000010000).toArray⟩
def q44 : OrbitData := let reps := [packedSlots 10 0x2d1d1b1a191716050402, packedSlots 10 0xfdfcebeae8e7e6e4d401, packedSlots 10 0xedebeae9e8d7d6c3c001, packedSlots 10 0x413e2b2a191817161402, packedSlots 10 0x452f2e2d2c1916050302, packedSlots 10 0xfcebe8d5d4d3d2bc0100, packedSlots 10 0xedebeae9e8d5d2bfbe03, packedSlots 10 0x43422f2c191817161400, packedSlots 10 0xfdfc3d2b292826151401, packedSlots 10 0xedecdbd9d8d6c4050402, packedSlots 10 0xfdfcfa2b171514131110, packedSlots 10 0xf1f0eeedecead6070504]; ⟨packedCells 10 0x2271209408051100c822010,reps,reps.map mark,(packedPairs 12 0xb000a0009000800070006000500040003000200010000).toArray⟩
def q45 : OrbitData := let reps := [packedSlots 10 0x2d1d1c1b1a1918171606, packedSlots 10 0xebe9e8d7d4c3c2c0ac01, packedSlots 10 0x4544422f2e1918050302, packedSlots 10 0xedebead5d4bfbebca803, packedSlots 10 0xfdfc3d3c3a2926151201, packedSlots 10 0xf82b171514131211100e]; ⟨packedCells 10 0x2261301c48251108c822010,reps,reps.map mark,(packedPairs 12 0x1b85000518c400040ac30003174200020a81000119c00000).toArray⟩
def q46 : OrbitData := let reps := [packedSlots 10 0x2f2e1b1a191817160302, packedSlots 10 0xebeae8d7d5d4c0be0301, packedSlots 10 0xfc292617151413121001]; ⟨packedCells 10 0x22412908862211808062010,reps,reps.map mark,(packedPairs 12 0x1b4200021b420002080100011a000000080100011a000000).toArray⟩
def q47 : OrbitData := let reps := [packedSlots 10 0x4531302f2e1918171602, packedSlots 10 0xebeae8d5d4c1bfbeaa01, packedSlots 10 0x31301d1b1a1918160302, packedSlots 10 0xebeae8d7d4c3c1c0aa03, packedSlots 10 0xfc272415141312111001, packedSlots 10 0xfc3d2927262417151412]; ⟨packedCells 10 0x2442298c844311088062010,reps,reps.map mark,(packedPairs 12 0x18c500051b8400040a83000319c200020ac1000117400000).toArray⟩
def q48 : OrbitData := let reps := [packedSlots 10 0x311d1c1b1a1918171602, packedSlots 10 0xebeae8d7d4c3c1c0ac01, packedSlots 10 0x4544312f2e1918160302, packedSlots 10 0xebeae8d5d4c1bfbea803, packedSlots 10 0xfc3d3a29272615141201, packedSlots 10 0xfc27171514131211100e]; ⟨packedCells 10 0x22613914482511088062010,reps,reps.map mark,(packedPairs 12 0x1b85000518c400040ac30003174200020a81000119c00000).toArray⟩
def q49 : OrbitData := let reps := [packedSlots 10 0x452f2e1b191817160704, packedSlots 10 0xfdfaebeae9e8e6d3d2bc, packedSlots 10 0xebe8d9d7d6d5d4bfbe01, packedSlots 10 0x43422d2c2b2a28191602]; ⟨packedCells 10 0x20712014c64221888462010,reps,reps.map mark,(packedPairs 12 0x1843078200c11f0008411780178308420003000200010000).toArray⟩
def q50 : OrbitData := let reps := [packedSlots 10 0x473331302f2e19181602, packedSlots 10 0xebe9e8d3d2d1d0ceba01, packedSlots 10 0xebeae8d5d4c1beadabaa, packedSlots 10 0x57565443402d2c191716, packedSlots 10 0xfc3b2725241514131210, packedSlots 10 0xf1efeeedecdddcdac605]; ⟨packedCells 10 0x247329108a4221888440210,reps,reps.map mark,(packedPairs 12 0x190406c5000500040d421283170008c10003000200010000).toArray⟩
def patterns : Array OrbitData := #[q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,q29,q30,q31,q32,q33,q34,q35,q36,q37,q38,q39,q40,q41,q42,q43,q44,q45,q46,q47,q48,q49,q50]
def lookup (j : ℕ) : Option (List ℕ) := (patterns[j]?).map (fun q => fastOptions 127 q.bases)
def bank0 : ℕ := 0x13066129311285e1284412844128441284412844127f1125d11189d109e610671106041060410604106041060410604105df10451100dd0ff260feb10fe840fe840fe840fe840fe840fe840fe840fe040fd9d0fd910fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd840fd9d0fd5d0fc310fbde0fbc40fbc40fbc40fbc40fbc40fbc40fb840fadd0f3a60efb10ee5e0ee480ee440ee440ee440ee440ee440ec840e21d0cd660c3a60c25e0c2470c2440c2440c2440c2440c2440c09e0b2140952608b2608a1e08a0808a0408a0408a0408a04089b10879e0799405ca6052a60515e0514805144051440514405144050f104e5e03fd40006b
def bank1 : ℕ := 0x25a682599d259442594425944259442594425944259442591e257f12579d2579d25784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257842578425784257912571d25684256842568425684256842568425684256842563125466250dd24f5124f1f24f0424f0424f0424f0424f0424ec424b7123ca622f5d22d5122cf122cc422cc422cc422cc422cc422c1e224f1208261f9941f71e1f6b11f6841f6841f6841f6841f6881f55e1eb661ce661c0541be5e1bdf11bdc41bdc41bdc41bdc41bdc81bcde1b2e6195e6187541859e1858418584185841858418584185871845e17aa6165e615b5d159841598415984159841598415984159881585e1547114d26
def bank2 : ℕ := 0x2b6472b1c72b1f12b1e92b1d92b1d92b1ee2b1e92abdd2ab472a9f12a50729f9e29c9e29cae29cae29c7129c1429bd429bee29bee29bee29b9429b7129b1429b2e29b2e29ab129a67298f1298d9298f1298712986e29859294b1294a82949929131290e7290f1290ee2902828fb128f7128f7128ef128e2828e2e28e3128df128df128d3128a2828a1928a1928a1928a1928a2e28a1928a1928a1928a1928a1928a1928a1928a0728a0728a19289e8289c7289e9289b12892e288dd288e9288872882e2879d287a92879d287a928766286c72866e286282861d2841d2843127edd27b5d2789d2766827626276292763127271271f12709d270a9270a92702626ff126ea626ea926be826be926bee26be926bf126a3126a2026328262e8260a8260a4260a725fe825fe025e3125cb125ca925ca925ca925ca925c6e25c6e25c64
def bank3 : ℕ := 0x35aa935828353b134f9d34fa934e3134e2034ab134a2834a2e347e8347e4347ae347a934631346293462e3462934629345ee345ee345e4343a8343283432033c2833c0f33a9e33a8433a9933a9933a9933a9933a9933a9933a9933ab133aa033a9933a9933a88339de3375e3361933619332dd32fe832edd32ed932ed932ec432ed932ed932ed932ed932ed932ed932ed932ed932ec832d9d32c5932c5932c5932b1e328283259e325a03258f3225d3215e3217132159321593201d3201d31f4731bb131a9d3135d30b9d30b8730b87309073019d3019d2ff9d2ffae2ff992ffa02f9de2f6312f61d2f5c72f4dd2f4d92f4d92f49d2f4472f4592f2312e75d2e7612e75d2e4c72dd9d2dc9d2dc872dc992dc992dbc72dba02db992d6872d35d2d2542cf472c9de2c61d2c0c72c0f12bf042bc9d2bc992bc992b9872b69d2b699
def bank4 : ℕ := 0x3d9dd3d9c43d6f13cf5d3ce5d3ce483c75d3c3713c35d3c3593c3593c3603c3593c1073be5d3be473bbc73b4dd3b21e3ac713ab073a9713a39d3a3b13a3b13a3993a39939ec739eb139ea939c4739c5939c5939c5939c5939c1d39b04396713935d3905d38cf13899d38999388683886e3886838814388283882e3882e3882e3882e3882838828387d4387ee387ee3877138727383713834738359382313821938219381f1381d937e3137de737d7137d6e37d7137d6e37c6837bf1378e8377f1377f1377f1376f137531374b1373a8373ae373993739937399373993739937399373993739937399373993739d373993739d373513735d373693735d3731e372de372e93726e371de371e93716e3711e370f13709e37095370a93709d370ae36e1d36bdd367b136528363a6363a9363713636435d5d35c3135c2e35c3135aa6
def bank5 : ℕ := 0x4421d441a74415d4416944131440e6440e94408f4406e4402e43fdd43fe943f9d43fa943fae43fa443df143c6743add43ae943ab143a26439f1434dd434ee434f1434e0434e9431b142e3142a314249d424314242e4242942427423dd423ee422274222942224421ee421e9421e9421e0421e9421e9421f1421dd41f3141ea841ea0419714183141829417b1417994179941799417994179941799417b1417a041799417844169e4145e4135d413594109d40dde40cc740cd940ccf40bc740bc740bd940bd940bd940bd940bd940bd940bd940bc440b1d40a5c40a5940a5940884405de4039e403a04038e4011d4009e400b14009940099400874009940099400994000440020400043fddd3fcdd3fa5e3f39d3f39e3f3823f1073e71d3e71d3e4713e35d3e3593e31d3e3193e0073de9d3dea93de9d3de993de993de993dcdd
def bank6 : ℕ := 0x478d9478dd478c4478d9478e94775e4761d4761947619474cf474d3474d9474d9474d94749d474844748f4729d4717146bdd46bd946b3146a0746a2046a1946a1946a19469f1469d9469d9469d9469cf469d9468c4467dd467c74659d463b146399462c746231462194621946229461dd4607145e1d45e0f45bb145b1445b31458dd458d9458d9458f1458d9458d9458d945807458194582945819458194581945819457314570f456dd455b14549d45499454544525d4526e452694526e45231451d445194451ae451ae451ae451ae4515445131450d4450ee450ee45094450a744d7144d6144d59449f1449d9449d9449f1449f1449714496e449594496e447e744771444e84443144371443314431944331442b1442a7442ae442b144299442994429944299442ae442994429944299442b14429944251442314421d44229
def bank7 : ℕ := 0x484d9484d9484d9484d9484d9484d9484d9484d9484d9484e9484d9484d9484d9484d9484d9484d9484d9484d9484e9484f1484ce484d9484d9484d9484d9484d9484d9484d9484f1484d94849d48499484ae484994849948484484ae4848448499484994849948484484a9484a04849948499484ae48499484a948499483e6483c8483c1483ee483e9483d4483a7483a4483a9483ae48354482144821d482144822948224482194821948219482194822e482194821948231482194821948219482194820148219481ee481ee481cf481d9481d9481e9481d3481d9481d9481d4481d9481f148194481994819948199481a9481994819448199481ae481ae481994819948199481b14805448059480714802048019480194801948019480314801947db147da047bd447bee47bd947bc447ac447ad947ad947a5d478de478cf
def bank8 : ℕ := 0x4a11949f7149f1449f2049a9449a31495314950749525493b1493b149399493a0493ae4939049394492544924e4923149114491194911448f5448f4448f0f48f3148f1948f2e48ea548db148d9948d9d48d9948d8f48d9e48d9948d9948d9948d8e48da948d8e48d9948d9948d9948d9948d9948d9948da948db148d4748d7148d5948c9d48cb148c8448c9948cb148a5d48a714899d4899948999489a048999489994899948999489714895948969488874889d4888448871488594884448871488594881d4883148819487b1486dd486d9486f1486e0486d9486d9486ee486c4486d4486e1486e4486d9486d9486c14864448659486594864448659486594865948659486594865948659486594866e486714865f4864148659486694866e4865448669485e5484f1484e9484ee484e9484d9484f1484d9484d9484c4484d9
def bank9 : ℕ := 0x516c7512b1511c750c1d5099d509845071d506dd506c45064450659502f14fc9d4fb9d4fa9d4f8dd4f8e04f8d94f8d94f8844f8994f81d4f5874f5994f3314e89d4e89e4e8874e8994e8994e8a94e8994e6074e5f14e5d94e5474e1074de1d4dc944d9314d81d4d55d4d3314d2844d2a04d2994cd714c71d4c61d4c3714c19d4c1994c0c74c0e04c0d94c0d94c0d94bfb14bf994bfb14b9dd4b89e4b6f14b6e14b4a64b3e64b3944b3994b3264b3194b3194b30a4b3014b3044b2664b2274b2194b1264b1194b1194b1044b0e74b0e64aea64ae994aeae4ad664ac664ac644aae44aaa74aa144aa194aa194aa2e4aa194aa194aa194aa194aa194aa194aa1d4aa294a9a74a95e4a9714a9534a9604a9474a8114a8254a8194a7114a6d14a6d94a58f4a5944a5944a58e4a5674a2944a1314a1144a1314a1194a1204a12e4a120
def bank10 : ℕ := 0x5399953994539ae537d4537e053571535595357153559535205353153519533d4533f1533d9533d9533d9533d9533d9533d9533f1533d9533d9533d9533d9533d9533d9533d9533d9533d9533ee533e4533a753394533a9533ae533a95338153388532e6532e4532e9532d4532dd53194531545316e531595315953159531595315953159531595316e531595311d531195313153119531045312e53104531195311953120531295310453119531195311953129531195312e53119531195311952f1d52c5e52bdd52bce52b0452b1952b1952b1952b1952b1952b1952b1952b1952b1952b3152b2052b1952b1952b0752a5e527dd527045270f524dd523935239952399523995239952399523995239952399523995239952399523995238752294521dd521d9521d95208751e1e51bde51be051bd951bdd51bb151a1d51a1d
def bank11 : ℕ := 0x56b2756ad456aee56a7156a7156a7156a5956a6e56a3156971568b156628565b1564275642e564195642e56427563b1563b156399563b15638f5621e5619d56199561995608456084560995609d560995609955f5d55dde55de955dd955dc455dd955dd355c8f55c9955c9955c9955c9955c9955ca055b8755af155ad95555d554315521d5520f55204551dd551d954ff154d9d54d8754c9d54b8454b9954b8f54b9954b9954b9954b7154ab1549c7549d9549d9549d9549d9549f1549d9549d95479d547b154714544b15448f5425d540f15409d540a9540995409953e9d53e5453e5953d5d53c3153bdd53bcf53af153ad953ad953ad953ad953ae953ad953a0753a2953a2e53a1953a1953a1953a1353a2953a1953a0153a0f53a2e539ee539ee539d9539d4539d9539e9539d9539ee539d9539d9539d9539d953994539b1
def bank12 : ℕ := 0x5e5475e55d5e1715da5d5da485d95d5d9595d9595d9715d9715d39d5d1f15d0875caf15c81e5c11d5be875be875bbdd5b9875b9995b9a05b9995b9995b6315b31d5b01d5ab715aa445aa1d5aa195aa195aa195aa195a7c75a7e95a7b15a2c75a1a85a19959e5d59e6959e5d59e2659df159de959d9d59d2759d1d59ccf59ce959ce959c9d59ca959c5d59c2e59bee59bb159b2659af159ae95995d597e759631596245962e592b158f7158f6958f6058f7158f6e58a5d589f15845d5807158069580695802e580245802957e6757e6e57e1d57e2757e2957e2e57da857af157add57af157ae957ae957ae057a7157a6957931573f1573e0573d9573d9573d9573d9573f1573b157351573595735957359573595736e5736e57314572d4572b1572ae572ae57271572145722e5722e5722e571d4571d956e7156e5956e6156b31
def bank13 : ℕ := 0x642996429964299642996429d642516425d642596425964259642596425964259642686426e6426e6426e64268642146422e6422e641d4641e8641e8641ee641d9640b1640996408763cf163ca763c3163c2e638716385963831638196382e637b163767637716367163368632f1631e8631ee631f16317162fb162eb162eb162eae62da862c9d62a5e6295e62944629596296062971629596295962959629596295962959629596295962947628476284f62859627476249e621dd621d9621d96211c6205d6204462059620596205962059620596205962059620596204762059620596207161fde61d5d61d4e61d6061b1e6185e6168461699616996165d616596155d612b16129d6089d60607606026061e5ff5d5fcde5fbdd5f99d5f9845f9a05f9045f19d5eeb15ee845eb9d5e9dd5e9d95e9d95e9d95e9dd5e9e95e85d
def bank14 : ℕ := 0x6fe996fe996fea06fe996feae6fc9d6fc9d6f51d6f2876f2876f2876eadd6e39d6e29d6def16de076de1d6dcdd6dcd96d21d6cff16cfd96cf876cf5d6cf596cf596ce5d6ce076ce1d6ca716c49e6c4876c39d6bc5d6b9c76b9dd6b9e16b9d96b9d96b75d6b5846b5b16b0476ac9d6a71e6a4076a31469fdd69ac769ad969aa0699c7699d9699d969507693b16930768d1d68d2968d2e68d1968d1968d2968d316888768847688596855d6824767f5e679de6795e678ee678e96789e6785e6785d678696785d678696785d67869678556781e677f16779e6772e67724676f1676e967566672e866eb166c5d669dd669ee66866668716686e667316611d65d1d658b1656286562965629655ee655e4653a8653ae6532864fb164fa064e3164e2964dee64de964de964dee64de964c716456864560644e8642a8642a4642ae64299
def bank15 : ℕ := 0x73f2973de673db173da773da473b6873b2873428734207327173271732697326e73269732697326973269730f172f3172f2072e6872c6872c6472c6e72c2e72c2972c1972c1972c1972c1972c0772c1972c1972c0772be872bc772bd972bd972bd972bd972bd972bd972bee72bee72bee72b9472b5472b3172b2e72b2e72ad472ab172a5472a6e72a6e72a7172a59728f1728a7728317282e72471724597246e723f1723a77203172019720287203171ff171f7171ea871eae71eb171df171df171db171db171dae71ce871c71719687195971960719717195971959719597195971959719597195971944717de717cf717d9716dd713e87109d7109970f5970cde70c1e70c0870c1970c1970c1970c1970c1970c1970c1970c0470c1970c1970c3170b1e707dd707cf707e07055e702687011e70119701196ffd96fe9d6fe88
def bank16 : ℕ := 0x7cbf17cbd97cbd97cbd97cbd97cbd97cbd97cbd97cbd97ca937c85d7c84f7c8607c61e7c39e7c2477c2597c2597c19d7c0947c0877c0997c0997c0997c0997c0997c0997c0997c0997c0047c0047bfdd7bd5d7bd447badd7b51d7b4477b0317acc77acdd7ab5d7ab317ab1d7ab197a8877a81d7a8197a7c47a7d97a7d97a7e07a61d7a51d7a41d79ddd79a7179a4779a5e78fdd78d7178d5978d5978d6078cc478ab1787dd786dd78371781d477edd77a8777a0777a19779f177747777597776977759777597719d771b177199770717705977059770597706076f8776f9976ddd76b3176a1d763dd75eb175cf175b9e75b2e75af175ae975a5d759ee75987759a97595d759697595d759697595d75928758ae75807757e6757f1757e9757a6755687529d74f1d749dd749f1747dd7476674769747697461d745b1741f173f28
def bank17 : ℕ := 0x80087800a980099800ae8009980099800a0800b1800997ffdd7ff717ff597ff717ff1d7ff197fed17fdd17fdd47fdd47fc8f7fc937fcb17fc997fca57fb517fb477fb607fb147fb317f9b17f9a57f9877f4b17f4317ef947efa07efb17ef947ee317eb547eb277eb0e7e9717e9597e9607e96e7e9607e9597e9597e9717e90f7e9047e7547e7547e6717e5e57e5ee7e5d97e5d97e4d47e4b17e48e7e3547e3547e3507e36e7e3607e3597e3597e3597e3597e31e7e2a77e29d7e2a97e2997e2997e2997e2997e2ae7e2997e1a67e1997e1677e0a67e0847e0817e08a7e0997e0547dfa67dd667dd617dce67dcd97dca77db247db247da267d8e67d8547d8597d8597d86e7d8597d6267d6267d5e77d5c47d5d97d5d97d5d97d5d97d5d97d5d97d5047d50e7d49d7d1de7cfdd7cfd97cf047cc9d7cbde7cbc77cbd97cbd97cbe0
def bank18 : ℕ := 0x80a6080a2780a1d80a2e80a2e80a1d80a2e80a2e80a2980a2080a2080a2980a2e80a2e80a3180a27808ae808a98086e80869807f1807c7807e9807ce807f1807e9807d9807d9807d9807d9807d9807d9807d9807d9807e9807d9807d9807d9807d9807d9807d9807d9807c4807d9807d9807d9807d9807e9807d9807c1807e9806f18066580669806548066e806718065980659806698066e80659806598065f806718066e806598065980659806598065980664806618065480644806598065980659806448065980659805c4805c1805d9805d9805de805cf805d9805dd805d9805d9805ce805e9805ce805d9805d9805d9805d9805d9805c4805f18051d8051980531804c7804f1804e9804d9804d9804d9804d9804d9804e0804d9804d98041d80431801dd801f1801b18019980199801b1801848019980171801448015d
def bank19 : ℕ := 0x82931829318292982929828f1828f18287182871827e882731825688256e824f1824268243182371823718236e822e8822f1822e0822e082168820f1820e0820f1820b18207182071820668206781e9d81e7181e6e81e6081dee81dee81d7181d6e81d6081d1d81d2e81d2e81d1d81d2081ca881c1d81c2e81c2081c2081b6881b1d81a9d81a5d81a6181a6e81a6e81a6981a6981a6981a6981a6981a0781a2e81a2e81987819a0819a181984819a08196e819718175d8176e8176e816f1816ee816ee8165d816718166e816608166081669816608166081669816448166e8166e816698165d8166e8166e816698166e8165d8166981467814718113181131810f1810f180f3180eee80eee80e2680e3180df180d6680d4080cee80cee80cae80cae80ca080ca780b2e80b3180b2980aee80ae980a5d80a4480a6980a6080a60
def bank20 : ℕ := 0x83894838a9838a0838b183892838a0838a9838728385483860838148382983819838318380283819838198381983814838198381483814838288381d838028382e838088381183802838118381183694836948369d836148361d83614836148361d8361d8359483594835948359e835948351d834a88345e8341e8342e8342e8340283411834088339483382833828335e8336e83354833718336e833718336783354833548335183348833488336e83371833678335d8335d833598334283371832b1832b183271831f1831f1831f18307182ff182ff182ff182fd482fc782fdd82fe082fe082fee82fee82fe682fdd82fe082fe082fe982fe082fe082ff182fdd82fee82fe982f9182fa482fb182fb182f6e82f6982f7182f4782f6982f6982f6982f4782f7182f2482f3182d8782c4782c6082ab182a7182a6e82a6e82a71
def bank21 : ℕ := 0x84fb184fb184f9984f9984f9984fa984fa984fae84fa084f9984fa984fa084fa984fa984fa084f8884fa084fa084f3184e7184df184de084c3184c2084bf184bb184b9984bae84b8484b9984bb184b7184b5984b3184a9484aae84a9984ab184a8884a9984a9984a9e84a9984aa084a8884a9d84a998499d849a08497284844847c4847d98477184759847598475d847428476984747847598476e8474784747846e8846d9846c7846d9846d9846d9846b184671846698466e84659846718454484571845598453184519845318452184519845198450484504844e7844c48448f84499844a0844a984444844608445984469843718421d841718415c841598416084171841718403183e3183df183dd983de883dee83dd983dd983dd983dd983d9483c9d83cb183cb183c9983cae83c5483aa883a9983a54839d4839e8839e9
def bank22 : ℕ := 0x86c078697186959869718696086807868198683186687866998669986699866b186699866998669986699866b186699866998669d86699865848651d86520864848649d864048641d864198635d8636086359863598635986360863598635d8635986359862f1862d9862b1862b186299862ae86214862318622e8622e862048621e8620786207861de861f1861e0861e0861318603185e3185df185db185da085ca085c7185c5185c6e85c1485c1985c1985c3185c3185b1d85ad485aee85ad985ad985ad985aa085a47859c7859e98599485847858698586e85794857a98579e85782857998579e857998575485759857608577285771856d4856d9856de856e9856c2856a08557185569855598555d854e8854e9854e0854b1852b185144851598515984fdd84fee84fd984fd984fee84fd984fe084f9484f9484f9984f99
def bank23 : ℕ := 0x88d1988d1988d1988d1988d2088d1988d0788d0288d1988d1988cc888cf188c9488c1488bc7889f288987889b1889a98884788787887a08879988747886c7886ee886ee886c788651885e088547884d18849c884a0884a088411884208842e8842e8838788388883998839988399883a088399883a0883878839a8839988399883048831988319882a088204882298811e881318812e880de880ee880d9880c7880b1880478800787f1e87f2987f2e87f1987f0587f1987f3187eb187dc787cd487bc787bde87b0787b1c87b1987ac887987876c7876d9876878761e876298761e875c7875d9875e98744f873478733187207872318721e872198721987204871b187127871198712086fb186f7186f3186f0786f0886f1986f3186f1986ec786ed986ef186eee86ed986ef186ec786ef186e9486e0786e1986e2e86df186db1
def bank24 : ℕ := 0x8a6148a6088a6088a5878a5a08a55c8a5208a5208a5208a4918a4078a3e08a3e08a3e08a3478a2c78a2478a1e08a1d98a1d98a1f18a1d98a1c78a19e8a1a98a1878a1828a1998a1878a18f8a1b18a1848a1078a00789fc789e2889d5e89d0789d3189d3189c1489b8789b4789b5989b0789b0289b1989b2089b1989b3189b3189b1989b0789b1989b0789b0789ac789ae089ae089ad989af1899c78982889807896878969989507895318952e89504894b189499894b1894ae894b189499894b1894998947189459893c789394893998938489399893688936089331892f1890848906889059890478905989069890598905e88f8788f3188f1988f1988f3188f0488f2988f0788f1988ec788ed988e7188e4f88e6e88e6988e5e88e0788e2e88e1988d8788d5488d5988d5988d0788d1988d1988d0488d3188d2988d1988d29
def bank25 : ℕ := 0x8af718af718aee48ac1e8ac278ac2e8ac318aa718aa718aa318a9de8a9ee8a9b18a92e8a91e8a89e8a8878a8998a8998a8b18a8828a8a98a8998a8878a8a08a8a88a8998a8a88a8a88a8998a8878a8a08a8b18a8a98a8ae8a8a98a8b18a8b18a8ae8a8ae8a8878a8a98a88f8a8478a8598a8478a6cf8a6e08a6d98a6c78a6e08a6d98a6c78a6c28a6d98a6e98a6c28a6de8a6d58a6e98a6de8a6d98a6d98a6de8a6d98a6cb8a6d98a6c88a6d98a6d98a6c78a6d98a6d98a6c78a6ee8a6f18a6f18a6e98a6ee8a6d98a6d98a6c78a6c78a6e98a6c28a6e98a6d98a6c28a6de8a6c68a6ee8a6de8a6d98a6d98a6de8a6d98a6e88a6e88a6e88a6d98a6d98a6878a6b18a6a08a6a98a6ae8a65e8a64f8a6698a6478a6598a6478a64f8a6608a6478a6598a6478a6608a64f8a6598a6518a6428a6608a6598a6598a6598a6608a659
def bank26 : ℕ := 0x8ca298ca2e8ca318c8b18c8b18c8648c8608c82e8c8298c7f18c6318c6298c6208c62e8c6208c6298c6208c5878c5a08c5878c5a08c5888c56e8c56e8c4ee8c4ee8c31d8c32e8c3318c2f18c2b18c2ae8c2a08c2a08c29d8c25d8c2608c1dd8c15d8c0dd8c0e08c0e08c0e08c0c48c0e08c05d8c05d8c0618bfe88bf9d8bfae8bef18bef18be668be6e8bdb18bd288bd2e8bd318bca68bcb18bc318bc318bbb18bbae8ba288ba2e8ba298ba208ba2e8ba208ba298ba2e8ba2e8b99d8b9678b8de8b8e68b8d58b8ee8b8dd8b8ee8b8d58b8e68b8958b7288b7208b7208b7158b7318b6ee8b6ee8b56e8b5698b4ee8b4c78b4e98b4f18b4e98b4e08b4c48b4e08b4e08b4e98b4f18b4d58b4ae8b4ae8b32e8b3298b2f18b2f18b2e98b2c88b2e08b2e08b2e98b2ee8b2dd8b2ee8b2ee8b2e98b2ee8b2dd8b2ee8b2e98b1318b131
def bank27 : ℕ := 0x8da078da2e8da078d9878d95e8d9478d9428d91e8d9288d9078d9078d9318d92e8d92e8d9318d9078d9078d9318d9318d8b18d8318d7f18d7478d7718d5b18d5b18d5878d5b18d5b18d5998d5878d59d8d5998d5998d59d8d5878d5998d5878d5688d5478d5478d5478d5478d5678d5478d5478d5718d56e8d56e8d5718d55d8d56e8d5608d5718d55d8d5698d5698d5608d5608d5608d55d8d56e8d56e8d56e8d5318d5298d5318d5318d4f18d4e98d4f18d4f18d4ee8d4ee8d4318d4318d42e8d42e8d42e8d4318d4318d42e8d42e8d4208d4208d39d8d35d8d2e88d2e18d29d8d2ae8d2ae8d25d8d25d8d2608d2448d1dd8d15d8d12e8d0f18d0718d0718d06e8ce5d8ce6e8cdae8cdae8cdae8cda08cda08cd078cd078cd208cd1d8cd2e8cd078cd298cd298cd298cd298cd078cd2e8cbf18cbf18cbee8cbe98ca718ca31
def bank28 : ℕ := 0x8ed318ed198ed048ec848eb5d8eb6e8eb4b8eb608eb598eb598eb718eb698eb598eb598eb488eb598eb548eb718eb698eb598eb428ea078ea2e8ea198ea198ea2e8ea048ea1d8e8d48e8c78e8478e86e8e7148e5478e5598e5078e52e8e4c78e4d98e4f18e4878e4478e4698e4718e4608e4478e4728e3c78e3f18e3f18e3d98e3e08e3de8e3de8e3d98e3d98e3de8e3d28e3718e3698e3728e3608e3598e3608e3078e3208e3048e25e8e1878e1a08e1878dfc78dfe08df478df448df078df208df198df2e8df2e8df1f8df2e8df318def18ded98de718de598de718ddd48ddee8ddc88ddcb8ddc88dd9e8dd888dd998dd998dd878dd878dda88dd5e8dcc78dcc78dc9e8dc828dc878dcae8dc9d8dc5e8dbe88db9e8db878dbae8db828dbae8db948db948db948db148db148db148db1d8dade8da688da1e8da2e8da2e8da02
def bank29 : ℕ := 0x904b19049990499904ae904a0904b1904849048c90431903b1903a0901f1901e0901719015990159901549016890159901698ff948ff5e8ff1e8fd948fd998fdb18fcde8fce98fcc58fc9e8fc998fc548fc598fc6e8fc598fc718fc148fc2e8fc198fc198fc198fbd48fbd98fb5e8fb698fb608fb608fb528fb718fb698fb608fb718fb078fb198fac78fa878fa998faae8f9478f9608f8c78f8d98f8848f8a08f7078f7298f6878f6998f6a08f5478f5678f5078f4c48f4e98f4d98f4878f4478f4448f4608f3d48f35e8f3718f3718f35e8f3448f2e98f2c48f2c48f2d98f2d98f2e98f2e98f2c28f2e08f2e08f2ee8f2e98f2b18f2318f2198f1c48f1d98f1f18f0c48f0d98f0c78f0ee8f0d98f0d98f0d98f0c78f0d98f0718f0078f0198f0198f02e8f02e8ef5d8ef598ef598ef608ef598ef598ef718eedd8ed848eda9
def bank30 : ℕ := 0x919d9919d9919f1919f1919f1919e0919d9919d9919e9919e9919d9919d9919e9919c2919ee919e9919f1919e9919e0919c7919e9919ef919d9919ee919f1919c291987919999198491999919279192991904917d49174791744917599174791747917599174291759917079172e9171991731916b19168491647915c7915d9915b19159991599915999142891347913599137191371913599137191371911319111990f4790f4790f5990f6e90f7190f5990f4890f4290f5990f4790f6990ed190ec790ee090ee990e4790d5e90d7190d4290d7190d7190d5990d6090d5990d6990d5990c0790b8790b8490ba990b4790a9e909289090e90914908a09080790820907dc9070790694906879065c90660905c7905e09056090560904c7904d4904e9904f1904c8904e0904e0904d9904d9904d9904c8904d9904e0904d9904b1
def bank31 : ℕ := 0x938f1938ee938f1938d9938d993871938719386e93871938599386093859938599385993860938699380793787937b193747937079370793732937199373193719937089372e9372e9371993471932c7932b1932719320793219930c7930f1930d9930ee930d9930f1930ee930f1930d9930d99304793014930319302e9301992fb192f3192ef192ed992ee992e7192cb192c9992c9492c0792bf192b9492b8792b9992b4f92b7192b6e92a9e92aa992a1e92a199297192959929079261e925079251992531925319250f9244792431923079218f921999215e9204791ff191fd991ff191fc491fe991fc491ff191fdc91f0791ec491d8791c9491c9991ca091c2091c1991b8491b8491b8491b8791b9991b8491b9991bae91bb191bae91b4791b5991b4891b4891b4491b1491b0491b0891b0491b1d91b0491b0491b1d919d4
def bank32 : ℕ := 0x947ae947a994784947679476094760947429476e947279471d946e4946ee945e6944a694428942e6942c1942a4941e89416794161940e69406693fdd93fee93f2693f0293f2993f0493f2093f2993f2093f2893f2893f1993f1993ed493ed193ee793ed993ea793ea793e9993ea093e5593e6993e0793e1993e1993e1993e1993e1193e2993e0e93def93dc893dd993dd993dc293dd193de093dce93dd393dd993d8f93d9993d9093d9993d9993dae93d5593d4793d1493ccf93cd993cd993cd993cd993cdd93cd993cd993ccb93cd993cc893cf193cf193cee93ccd93cd993ce993cd993cd993cd993cd193cd093cd993cd993cd093cd393cd993cd993ce093c9593c8893c5493c0793be893bdd93bd993bd993bee93b4793b6993b4793ac793acf93ae993ac793ac793ad993ac793ac293ae09390f93919938c7938d9938d9
def bank33 : ℕ := 0x959ee959ee959ee959ee959e0959dd959ee959e0959e0959ee959ee959ee959ee959719596e959609596e9596995969958e6958e9958ee9589d958ae958a995881958a9958a9958a995881958a99586e958719586e9586995831958299582995829956f1956ee956f1956f1955f195464954279542e95404953dd9539d953679536e953679536e95369953699536095327952d3952e0952e9952e09529d9525d9526095260952429522795229952209519d9511d9511d9511d9512e950dd9505d94fe894f5d94f6e94d9d94d9d94da194dae94d9d94d2894d2094d2e94d0194d2994d2994d2994d0194cee94cf194cf194cee94ce994cb194ca994ca994ca994b7194b7194b3194b2094b31949f1949e0948b1948a1948a1948a0948ae948a9948a9948b1948ae948ae948a9948b1948ae948829486e94827947dd947c49479d
def bank34 : ℕ := 0x962cd962719627296259962599627196269962609626996260962599620796204962199620496207962199621996221962219621996231962199622096229962209622096220962299621996219962199621996229962199622e962199622e96220961dc961e0961c7961ee961ee961f1961e0961c4961e9961e9961ee961e9961e99617196159961719615496159961599615996159961599615996117961089609d960a096094960ae960949601495fe895f5495f6095f6e95f6e95f2195f1d95f1d95f2795f1495e9d95e9495e9495e9495d5d95cd495cdd95cd495cdd95cd495cd495cee95cee95cee95cee95ce095cee95cd995cc895cf195cf195c7195af195ae795a6795a71959e7959d4959f1959d9959dd959d9959e1959e1959e1959dd959d4959d4959d6959dd959ee959ee959e0959ee959e9959ee959f1959e6
def bank35 : ℕ := 0x968ee968af96814967d4967e0967ee967e0967e9967e9967e7967d9967d9967f1967ce967ce967d9967b19679196799967ae96799967a996799967999679996799967ae9679996787967999679996799967a99679996784967a996799967999679196799967ae967a9967879679996799967a9967b196771967599676996769967319671996719967199670496704967199671996701967199672996719966de966e0966e9965f1965719654e9655296559964c7964ce964e9964ee964d9964d9964c7964d9964479640e96419964199641996420963d4963e0963ee963c4963d9963e0963d9963d9963f1963ee963f1963f1963e0963f1963c4963e9963f1963d9963849630496319963209632e96320963209632e96320963079632e96304962d4962c8962d9962d9962d9962e9962d9962d9962c4962e9962d9962d9962c4
def bank36 : ℕ := 0x97620976209762e9762e97619976199756497571973ce97371973699736c9735997359973599734f9737197359972259722c9721997229972209722097154970d497067970609701497029970149700496ed496ecb96e9496ea996e9496eae96e5496cd496ae896991969a99698496994969a996982969829698196984969ae969b1969219692e969049690896929969299692e969299693196931969319693196931969319693196929969199692996919969199691996919969049692096919969199690196929969209691996929968f1968ee968e9968d9968e9968e9968e9968e0968d9968d9968d9968ee968d9968d9968e9968d9968d9968e0968d6968d9968d9968e9968e9968ee968e0968e9968d9968e9968e9968e9968c4968dd968d9968d9968d9968ee968c1968e0968ee968e9968e9968e9968e9968e9968f1
def bank37 : ℕ := 0x97f6097f6e97f4197f6997f6e97f6997f5997f5997f6997f0797eb197e9997ea997e7197e6097e3197df197de997de997db197d9997da097cb197cb197ca997c9497ca197cb197c1497b9497b9997ba997b9997b8a97b9997b9d97b9497b9997b5497b5097b5997b2797ad397ad997aa797aae97a9497a6197a2797a2e97a1d97a2897a2997a1d97a2797a2997a2e97a1997a0297a0297a0197a1997a19979c4979d9979a19799997967979599796e9796e9796997969979699796997944978dd97867978619786e97859978419784197859978419786e97869978699785d9786d9785697844978449784197854977e6977ee977e9977e0977b1977a697787977a997799977ae97799977b1977a997771977319772e976f1976e9976b1976a09767197660976699764297641976449765697644976699766e976209762097607
def bank38 : ℕ := 0x991d9991ee99187991ae991ae991ae99187991ae9918499184991a1991849919d991279912098f8798f8798ec798eee98e8798eae98ea098e8798dc798d9c98dae98d8798da098d9998db198d9998dae98da998da098da998dae98d9998d9998da098db298da998d9998d8d98d4498d6e98d0798d1998d2998d1d98cc798cd998ce998cd998cd998cc498ac498ae998a4798a5998a6998a0798a2098a04989c7989e9989d998987989a098947987c7987e0987dc987d998747987699871e985449855998569985689856e98569985599855998569984de984d9984c89848e984a9983de983d9983e998231981c49819e9818498199981ae98199981a9981a998199981b1981539815998147981449810798119980c7980d99800797fd397f4797f5997f6997f7197f5997f6997f6997f6e97f5997f5997f5997f6e97f6097f47
def bank39 : ℕ := 0x9afb19af939afb19afae9afb19af719adb19abf19abd99a9f19a9b19a9999a9999a9b19a9999a9999a9a09a9999a9999a9a99a9999a9a09a9999a9a99a9a99a9ae9a9a99a9719a9599a9599a9599a9599a96e9a96e9a9609a91d9a92e9a7549a6dd9a6ee9a6ee9a6b19a6849a6879a6849a6999a6a09a6999a6999a6a09a6449a6449a6699a55e9a5719a5699a5449a5599a5719a5319a4d49a4519a4079a3c79a3f19a3d99a3c49a3e99a3849a3999a3b19a3a99a3b19a2549a1079a0c49a0879a0999a0a09a01e99ec799bde99bd999b8799b3199a0799a3199a1999a2e99a1999a19998c4997c7997b1997a9997b199799997999978499799997b1997a0997a999799997ae997a9997a0997999979999784996dd99671995f19949d99404994049939e99284992a999299992a099299992a0992999929999271991f1991d9
def bank40 : ℕ := 0x9c0d99c0e79c0d39c0d99c0949c0939c0119c0299c0049bfe79bfe99bfd99bfd99bf849bf839bf149bf2e9bf049bf319bf319bf319bf209bf199bf199bf049bf089bf049bf049bf1d9bf089bdd49bddd9bdd19bdc49bd949bd849bd9d9bda09bd5c9bd479bc879bc209bc209bc079bb879bbae9bb209bb079bb209bb079ba479ba1c9ba079b9549b9599b96e9b9599b94b9b8d19b8d99b8d99b8ee9b8e99b8849b8999b89c9b8079b80e9b6479b5919b5a99b5ae9b5b19b3c49b3479b3719b3699b3599b3609b3599b3719b2c79b2879b2719b2599b26e9b26e9b2719b2599b26e9b2599b1c49b1c49b1e09b1d99b1b19b1849b1999b1999b1a99b1999b1999b1999b1849b1049b1199b1079b1299b0c79b0c49b0d99b0ca9b0c49b0879b0279b0199af879afa99afae9af999afb19af999afae9af999af999afa99af999afa9
def bank41 : ℕ := 0x9c7a99c7b19c7999c7319c7299c7299c7049c72e9c7209c72e9c7319c7209c72e9c7079c7209c6dc9c6d99c6e99c6d99c6ee9c6d99c6d99c6d99c6d99c6e09c6ee9c6d99c6ce9c6f19c6d99c6ce9c6b19c6999c6549c5d49c5af9c5ae9c5a79c5a99c5a99c5a09c5ae9c5a09c5b19c5a99c5a99c5a99c5a99c5a99c5849c5a99c5a99c5a99c5999c5999c5999c5819c5ae9c59d9c5999c5879c5a99c58f9c5079c38f9c3a09c3999c3879c3939c3999c3909c3999c3909c3999c3999c3549c3509c2d49c2ee9c2d99c2d99c2d99c2d99c2d99c2d99c2c79c2949c21e9c21c9c1e99c1549c1599c1599c1609c16e9c1299c1299c1199c1199c1319c1199c0ef9c0ee9c0e99c0ce9c0e09c0ee9c0d99c0c49c0e99c0e09c0d99c0d99c0e09c0dd9c0cf9c0d99c0d99c0d99c0d99c0d99c0dd9c0d99c0e99c0d99c0d99c0ce9c0d9
def bank42 : ℕ := 0x9cd199cd299cd199cd199cd199cd199cd299cd049cd199cd2e9cd299cd079cd199cd199cd209ccd49cce09ccee9ccd99ccd99ccd99ccd99cc9e9cc999cc819cca99cc999cc929cc8e9cc079cc0e9cbb19cab19caa99caa09ca4e9c9c79c9d99c9c79c9ee9c9e99c9d99c9d99c9c49c9c49c9d99c9d99c9d99c9d99c9b19c9a99c9a99c9999c9719c9719c9599c9699c9609c9609c96e9c9609c96e9c9479c9609c96e9c9609c9449c9719c9599c8c49c8849c8b19c8a99c8999c8b19c8b19c8ae9c8b19c8999c8999c8a09c8999c8849c8999c8999c8999c8849c8889c8549c8699c8609c8609c8609c8599c8719c8599c8699c8609c8619c8619c8079c8199c8199c8049c8209c8299c8199c8199c8079c8049c8049c80d9c8299c8319c8199c8199c8329c7b19c7a09c7849c7999c7a99c7999c7999c7999c7a99c7ae9c7a9
def bank43 : ℕ := 0x9de2e9de319de299de2e9de299de299de2e9de209de209de209dde79ddae9dd5d9dd429dd6e9dd279dd049dd2e9dcdd9dcc49dce99dce89dce89dce99dcc49dce09dce99dce09dc689db269da269d8e69d8ee9d8a49d89d9d8679d86e9d8429d8429d7a69d7ae9d71d9d6a69d6279d5689d5249d5019d4a69d4a19d49d9d4969d4999d4999d4949d4999d4999d4999d41d9d4149d4279d4149d4149d41d9d41d9d3e19d3dd9d3d49d3549d21d9d2149d21d9d2149d2209d19d9d1949d1ae9d1889d1579d16e9d16e9d1609d0d49d0a89d0149d0199d0149d0149d01d9d0219d0219d0219d0199d0199d01d9d0279ceb19ce319ce319ce319cda79cdb19cd279cd319cd149cd089cd199cd2e9cd2e9cd2e9cd2e9cd209cd2e9cd149cd149cd199cd199cd199cd2e9cd079cd199cd299cd199cd199cd119cd2e9cd199cd199cd11
def bank44 : ℕ := 0x9f0ae9f0149f0319f0319efb19ef999ef719ef699ef6e9ef609ef6e9ef6e9ef6e9ef6e9ef6e9ef669ef719ef699ef1d9ef2e9ef2e9ef299ef2e9ef209ef299eea69eea99eeae9ee319ee2e9ee2e9ee2e9ee2e9ee209ee2e9ee2e9ee1d9ee209ee209ee2e9eddd9ede09ed9d9eda99eda09ed539ecdd9ec5d9ec609ec699ec429ec609ec609ec279ebdd9ebc49ebee9eb9d9eb679eb279eb209eb299eb2e9eb279eb2e9eae79eae99eac19eae99eae99eae99eac19eab19eaa99eaa99eaa99eaa99eaae9eab19ea6e9e8e49e7f19e7f19e6b19e6a99e6b19e6ae9e6a19e6a19e6819e6a99e6a99e6a99e6819e6719e6699e6699e6699e66e9e6719e6719e62e9e6209e4f19e4e09e3b19e3b19e2719e2699e2319e2319e1a89e11d9e0dd9e0ee9e05d9e06e9e05d9e05d9e06e9e0609dfe89dfdd9dfdd9de1d9de2e9de219de31
def bank45 : ℕ := 0xa0320a02b1a0231a020ca0214a0219a0219a0220a022ea0219a0231a0219a0231a01f1a01d9a01e0a01c4a01d9a01e0a01e0a01c8a01f1a01e9a01c8a01d9a01d9a011ea0104a0107a0120a0047a0060a0060a0007a00209ffc79ffc49fe079fd879fda09fd9e9fda09fd999fd9e9fd999fda09fdb29fda99fd319fd129fd1e9fd199fcc79fcf19fce09fcc79fc879fcb19fca99fc999fcb19fcb19fcb29fc079fc1d9fc049fc2e9fc199fc079fad49fad99faee9f9879f9829f9999f9479f96e9f9079f9199f7d49f7ee9f7479f5879f5949f5b19f5a99f5999f5999f5999f5999f5a09f58b9f5999f5889f5999f5a99f5b19f5ae9f5999f5999f5999f5999f5a09f5999f5ae9f4dd9f4ee9f4719f31d9f2849f2849f2999f2999f2a99f1449f0dd9f0f19f0c89f0cb9f0c89f0c89f09e9f0999f0ae9f09f9f0ae9f0ae9f099
def bank46 : ℕ := 0xa1c42a1c48a1c71a1c42a1c59a1c60a1c59a1c71a1c60a1c71a1b5ea1ac7a1ae9a1acea1968a189ea1847a1869a1707a1719a1729a1704a1687a1699a16aea1699a16b1a1682a16a9a1699a1584a15b1a1599a1544a1560a1560a14f1a14b1a14a9a14aea1447a13f1a13d9a13c7a13d9a13c7a13d9a13d9a13d9a13eea13c4a13c4a13c4a1369a1369a1359a1359a1371a12d4a125ea125ea1271a1260a1204a1219a1187a11a9a1007a1019a0f87a0fa0a0e47a0e6ea0e59a0e69a0e04a0e20a0e04a0dc7a0d87a0c47a0c60a0c59a0c07a0c27a0c20a0c31a0c12a0c20a0c19a0bc7a0bf1a0be0a0be9a0b87a0b47a0b1ea0954a0969a0959a0968a0959a091ea0905a0919a092ea0919a08d4a089ea08a9a07dea07f1a07d9a0654a0669a05dea05d9a0594a0599a0554a0571a0559a0559a056ea0560a03b1a0399a0331
def bank47 : ℕ := 0xa2ed9a2ef1a2eeea2ee9a2ee0a2ed9a2e87a2eb1a2e07a2dc7a2df2a2dc7a2d87a2d99a2d99a2d99a2da0a2d31a2d19a2d31a2d19a2d31a2d2ea2d31a2d31a2d2ea2d19a2d19a2d19a2d02a2d19a2d07a2d07a2cc7a2cd9a2cb1a2c99a2c07a2bc7a2bc4a2b71a2b71a2b59a2b6ea2b71a2b47a2987a2999a2771a2771a25e8a25d9a25d9a25d9a25f1a25f1a25d9a2507a2519a2504a2519a2529a24a7a2447a2442a2459a2444a2314a2304a2287a2282a22a0a22a9a2287a22aea22b1a22a9a22b1a22aea2299a22afa22a9a2299a2299a22a9a2299a2299a22a9a22a9a2299a2299a22b1a22a0a22b1a22b1a2288a2288a2288a2284a2284a2254a2244a2114a211da2104a2104a211da20dca20c7a2054a1f87a1f20a1f14a1f20a1e87a1e20a1e20a1e14a1d87a1da0a1d5ca1cc7a1ce0a1cc7a1c51a1c69a1c47a1c59
def bank48 : ℕ := 0xa4e47a4e47a4e69a4e4fa4dc7a4dc7a4dd9a4dc7a4c0fa4c20a4c02a4bc7a4bd9a4bdda4ba8a4b99a4b07a4b2ea4b07a4b29a4b10a4b19a4b13a4b10a4b19a4b19a4b19a4ad5a4ae0a4a94a4a88a4a99a4a8da4aa9a4a91a4a99a4a99a4a99a4a99a4aaea4aaea4ab1a4a47a4a44a49c4a49e0a49d9a49d9a4960a4944a4959a4959a4944a4947a4969a489ea48aea48b1a484fa4859a4847a4814a47f1a4747a474fa4771a4771a4759a45cfa44c7a44b1a43c7a435ea4247a3f5ea3f07a3f19a3e71a3e59a3e71a3d54a3c07a3bc4a3b07a3b1ca3a07a39dea39d9a39c4a39e9a39c4a39f1a39d9a3971a3969a3959a37b1a3731a36f1a3671a35f1a35d9a35d4a35d9a35eea35c8a35d9a35d9a35f1a35d9a3587a3599a35b1a3447a346ea3431a33f1a3247a2fb1a2f99a2faea2fb1a2f54a2ec7a2ed9a2ef1a2ed9a2eee
def bank49 : ℕ := 0xa5847a5842a5847a57c7a579ea57aea5782a57aea5787a575ea575da571ea56a8a56a8a5687a5687a56aea56aea56aea5687a5682a569da565ea55e8a559ea555ea5542a5547a5547a551ea5487a5494a5487a5487a54a8a5487a5499a5499a549da5471a53f1a5371a5371a5371a51b1a51b1a5107a5131a5131a5107a5131a5107a5107a512ea5131a5131a512ea5107a5107a5107a50e8a50c7a50e7a50c7a50c7a50c7a50dda50d9a50d9a50c7a50eea50f1a50f1a50eea50d9a50d9a50d9a50d9a50a7a5099a50a7a50a7a5099a5055a5060a5007a5029a5019a4fd4a4fd9a4fd1a4fdda4fd9a4fd9a4fd9a4f8fa4f99a4f99a4f99a4f99a4f93a4f4fa4f50a4f59a4f59a4f59a4f15a4f2ea4ed4a4ec7a4eafa4e8ea4ea9a4e91a4e99a4e99a4e88a4e8ea4ea0a4e91a4e82a4eb1a4eb1a4eaea4e8ba4e99a4e88a4e99
def bank50 : ℕ := 0xa74e8a7466a7471a73b1a73b1a7228a722ea71b1a7131a7131a70a6a70b1a701da7020a6f9da6f1da6f20a6f20a6edda6edda6e5da6e1da6da8a6da1a6d9da6da0a6da0a6da0a6d84a6da0a6daea6d2ea6d2ea6ceea6cb1a6cb1a6caea6adda6ab1a6aaea6ab1a6aaea6a6ea6a71a6a55a69eea69e9a686ea6869a6847a6860a6860a6827a6815a6826a679ea67aea671da672ea65a8a6555a6566a6555a656ea655da656ea6569a656ea656ea6560a6569a6560a6571a6569a6544a6560a6560a6569a6560a656ea656ea655da656ea6569a6569a656ea655da656ea64e4a64f1a6331a6331a6171a6169a5fb1a5fb1a5faea5fa7a5cdea5cf1a5ceea5c9ea5c71a5c31a5b9ea5b9ea5b2ea5b20a5b20a5b2ea5aeea5ad5a5ab1a5aa9a592ea5931a5908a5929a591da5919a5919a5914a5914a5914a5914a5894a585ea586e
def bank51 : ℕ := 0xa8b69a8b14a8b20a8b19a8b2ea8b28a8b19a8b19a8b19a8b19a8b19a8b31a8b31a8a1da89d4a8994a8999a87e8a8794a87aea87a9a8654a8669a8668a85d4a85e9a85e9a85f1a85dda85e0a85eea85eea85dda85e0a85e0a85e0a85eea85e0a85e0a8547a8560a8547a855da856ea8571a84f1a84b1a846ea83aea83aea819da81aea81aea815da80dda809da80a1a8028a802ea8020a8020a802ea8020a7f9da7f1da7f04a7f2ea7f2ea7f1da7edda7e31a7e31a7e2ea7e2ea7e2ea7e31a7e31a7e2ea7e2ea7e31a7e29a7e31a7df1a7deea7deea7de9a7df1a7df1a7db1a7da0a7da0a7d07a7d07a7d20a7d08a7d29a7d2ea7d20a7d29a7d20a7d07a7d29a7d29a7d29a7d29a7d07a7bb1a7ba9a7ba9a7b71a7b6ea7b6ea7b71a7a31a79eea79e0a7831a77f1a77e9a77eea77a4a77b1a7631a7631a762ea7571a756ea756e
def bank52 : ℕ := 0xaa0aeaa099aa099aa09daa004aa019aa01da9f84a9f9da9fa0a9f1da9e04a9e19a9e19a9e1da9e19a9e20a9e19a9e19a9e20a9d5da9d71a9d59a9d59a9d59a9d69a9d59a9d60a9d04a9ccfa9ce0a9cd9a9ce0a9cb1a9ab1a9971a9971a9971a9871a9869a9859a985ca97b1a965da9659a9644a9659a9644a9644a9627a9631a9621a9629a9602a9607a9619a9607a9619a95a8a9587a9587a95aea9599a95b1a9599a9571a9559a9571a9444a9431a9419a9419a9419a942ea9429a93f1a93d9a93d9a93c8a93d9a93dda93dea93e0a93d9a9371a9359a92c4a92dda92d9a92d9a91c4a91b2a91a0a909da9088a9099a9084a90aea9099a90aea9014a9031a8ff1a8fd9a8fb1a8fb1a8f99a8fa0a8f88a8fa0a8df1a8db1a8d71a8d60a8d60a8d60a8cf1a8c31a8bb1a8ba0a8ba0a8b92a8bb1a8b94a8b72a8b69a8b71a8b59
def bank53 : ℕ := 0xabeeeabef1abed9abd87abd99abc07abc31abc19abbf1abbe0abbf1abbd9ab931ab787ab771ab759ab759ab760ab731ab6f1ab571ab544ab559ab4e7ab471ab460ab46eab469ab469ab459ab469ab460ab469ab469ab459ab459ab454ab471ab459ab459ab459ab471ab469ab459ab304ab131ab0f1ab0e0ab0e9aafb1aaf60aaee8aaeddaaed9aae94aaea0aae99aaeaeaae99aae99aae99aaeaeaad1daad02aad1eaad19aac94aacb1aacb2aaca0aac99aac9eaac99aac54aac42aac69aac5eaac59aac6eaac14aac19aabd4aaaddaaaf1aaaf1aaad9aaaeeaaad9aaad9aaad9aaa94aaaa9aaa07aa9c7aa9a0aa9a9aa8d4aa8eeaa8e9aa787aa7a0aa771aa731aa531aa520aa531aa431aa371aa360aa351aa331aa220aa21eaa207aa207aa1deaa1d9aa1eeaa1d9aa1f1aa154aa159aa171aa131aa119aa0b1aa084aa0ae
def bank54 : ℕ := 0xadbc7adbe0adbe0adba0adb07adad4adac8adac8adae0adad9adad9adad9adad9ada87ada47ada31ada07ada19ada2ead9dead9eead9f1ad8dead8e9ad7d4ad7d9ad7dcad707ad71ead607ad62ead629ad51ead447ad3f1ad3f1ad3d9ad3c5ad3d9ad3e9ad3d9ad387ad39ead3b1ad287ad271ad147acfcface87ace48ace5eace69acddeacd87acd99acac7acad9acad9aca44aca5aaca47ac9c4ac9d9ac9d9ac960ac960ac959ac959ac960ac959ac959ac948ac8d1ac847ac7e0ac7eeac7eeac751ac747ac76eac76eac760ac6d1ac647ac660ac660ac61cac619ac619ac602ac607ac619ac620ac619ac619ac5c8ac554ac514ac531ac529ac531ac4c7ac2f2ac287ac207ac1c7ac1d9ac1e0ac107abfc7abfd9abfd9abff1abfd9abfd9abff1abfd9abfc8abfc7abfc7abfeeabfd9abf47abf14abf31abec7abef1abed9
def bank55 : ℕ := 0xaf42eaf407af419af419af407af419af429af419af429af404af419af431af419af419af41eaf419af429af419af407af429af40faf3b1af399af347af359af347af359af2f1af207af204af231af219af1d4af147af159af107af119af119af129af12eaf119af12eaf0c7af0deaee84aee71aee31aee20aee04aee19aede8aedd9aedd9aeda8aed87aed87aed99aed87aed99aed87aedb1aec07aec19aea87aeaa0aea47ae8a8ae787ae7b1ae799ae7a0ae7b1ae754ae6c7ae6d9ae6b1ae699ae684ae6aeae699ae6b1ae6aeae6b1ae699ae631ae607ae619ae602ae607ae629ae5deae5c7ae587ae5b1ae547ae49eae2e8ae2f1ae2cfae1c7ae147ae144ae142ae107ae131ae131ae119ae120ae119ae131ae119ae0c7ae047adf54adf59adf59adf59adf71adf60adf60adf20ade87ade11adddcadde0add47adce0adc47
def bank56 : ℕ := 0xaf9d1af9d4af9d4af9eeaf9e7af9f1af9ddaf9d9af9c2af9ddaf9eeaf9e7af9f1af9c8af9c8af9b1af9b1af8f1af8f1af771af771af771af6f1af671af671af654af671af659af647af659af671af669af642af659af64baf648af659af659af642af642af669af669af655af65eaf65eaf659af659af65eaf659af607af60faf629af607af48faf4a0af499af487af499af4a0af487af487af499af4b1af4a9af4aeaf4b1af4aeaf4a8af4a8af499af4a8af499af4a0af487af4aeaf4a9af4b1af499af487af4a0af499af491af4a0af482af487af4a9af48faf45eaf44faf447af460af459af447af44faf460af447af459af468af459af468af468af459af471af407af42eaf429af420af429af402af402af419af42eaf406af41eaf41eaf419af419af41eaf419af419af407af419af407af429af431af42eaf429af431
def bank57 : ℕ := 0xb0e2eb0db1b0db1b0daeb0d07b0d20b0d04b0d21b0d20b0d2eb0d29b0d31b0baeb0ba7b0b1db0b29b0aeeb0ae9b0ac4b0ae0b0ae9b0aeeb0aeeb0addb0ae9b0aeeb0aeeb0addb0aeeb0af1b0ab1b0ab1b0771b0771b0567b0569b04a6b04aeb046eb02b1b02b1b022eb0200b01a6b0171b012eb012eb012eb0120b0129b0120b0120b0129b0120b0104b0120b0129b012eb0129b0120b012eb012eb011db00e7b00eeb00ddb00eeb00eeb00e0b00e0b00e0b00e9aff6eaff67afef1afee9afeaeafe87afea9afeb1afe87afe99afe99afe82afe99afe94afe99afeaeafe9dafe82afe82afe91afe88afea8afe94afe94afe94afe94afe9dafe94afd14afc94afc9dafc9eafc94afc1dafc14afc14afb94afb9dafb9dafb91afb91afbb1afb91afb82afbaeafbaeafb5eafae8afa9eafa5eafa42afa54afa6eafa42af9d4af9c8
def bank58 : ℕ := 0xb2807b2819b2819b27c7b27e0b2787b27a9b2799b2799b279db2794b2799b278ab2794b27b1b27a1b2714b2694b26a0b26a0b269db26a0b26a0b26a6b269db26aeb26aeb26aeb26b1b269db26a0b26a0b26a9b26a0b26a0b26aeb2671b249db24a7b2431b242eb23aeb23aeb2331b22f1b22f1b22e0b22f1b2168b2160b2160b2171b2166b2131b2071b1ff1b1feeb1e28b1e31b1da8b1db1b1d31b1d31b1ca8b1caeb1bf1b1bf1b1b26b1b07b1b29b1b29b1b29b1b07b19c7b19b1b17f1b17e0b17f1b1647b1671b1624b1631b15f1b15e9b15e9b14b1b14b1b14aeb14aeb14a4b14b1b14b1b1451b1469b1469b1471b142eb13c7b13eeb13e9b13e9b13e9b13e9b13e9b13eeb13eeb135db12e8b12e0b12eeb129db129db12aeb121db11ddb1128b1121b10ddb10e0b10e0b10eeb10eeb10eeb0eddb0ef1b0eaeb0e1db0e2e
def bank59 : ℕ := 0xb3cc7b3ceeb3ceeb3ceeb3ceeb3cd9b3cd9b3cc4b3c44b3b1db3ab1b3a31b395db3944b3959b3960b3959b3960b3959b3969b3844b37deb37e9b37e0b37eeb37d9b37d9b37d9b37c4b37f1b37e9b37d9b37e9b37e0b37f1b37e9b37c1b37e9b37e9b37d9b3771b3707b3729b372eb3719b3719b36f1b36e9b36f1b35f1b35e0b35d9b35b1b35a9b35a9b3571b3531b3520b3507b352eb3520b352eb3520b3519b3519b3519b352eb3529b3529b3519b3531b3529b3519b3519b34c7b34c4b3493b3487b3499b3453b3387b3307b3319b32c7b32e9b32d9b32f1b32e9b32e8b32e9b32d9b3104b30deb30c8b30d9b305eb3069b3069b306eb3059b3059b3044b301eb2fc4b2fd9b2feeb2fd9b2e31b2e29b2e19b2d5eb2d69b2d0eb2d29b2d19b2d29b2cc7b2cc4b2ce0b2c87b2a84b2a84b2a07b2a29b2a1cb2a20b2887b28a9
def bank60 : ℕ := 0xb5771b5759b5759b5759b55b1b53f1b53b1b53b1b53aeb53a9b5399b5384b5347b52c4b52c4b52c7b52d9b52d9b5267b51c7b5187b5184b518ab5111b50d4b50b1b50b1b5099b5084b50a9b50b1b4f9eb4fa9b4fa9b4f99b4f47b4f04b4dc7b4c94b4cb1b4c99b4cb1b4c47b4c07b4c31b4c19b4bc4b4be9b4bc4b4bd9b4beeb4bd9b4bf1b4ac7b4ab1b4987b4844b4859b4860b47f1b4787b4799b449eb4347b42deb42c4b42d9b42c4b42c7b4284b4284b4299b42a0b42a0b4299b4299b4299b42a9b4299b42aeb4244b4207b4219b41c7b41e9b41ddb41e9b41e0b41e9b41f2b41e0b41d9b41d9b41eeb41e9b41cdb41d9b41d9b41d9b41f1b41eeb4187b41aeb4007b4020b3f47b3f47b3f6eb3f1cb3e47b3e60b3e47b3e47b3e60b3e6eb3e61b3e44b3e44b3e44b3de7b3dddb3dd9b3dd9b3d87b3daeb3d71b3d59b3cf1
def bank61 : ℕ := 0xb6a19b6a19b6a04b69f1b69d9b69e0b69c4b6944b6969b6959b6959b6959b6931b68c7b6847b6871b6859b6871b686eb686eb686eb6859b6869b686eb6859b67d1b67cbb67e9b6711b6547b654eb6559b6504b6487b649cb64a9b64b1b6499b64a0b6499b6407b6244b6271b626eb6259b6259b626eb61e0b6147b6147b6160b611cb6120b6047b6047b601cb5f47b5e94b5e87b5e20b5e2eb5e07b5e20b5e07b5e08b5e04b5e08b5e1db5cd4b5cddb5cc4b5cc4b5cddb5cc4b5c94b5c84b5c91b5ca0b5cb1b5cb1b5cb1b5c99b5c99b5c84b5caeb5c5db5c60b5c6eb5c6eb5c31b5c2eb5c2eb5b9db59d4b59d9b59d9b59d9b59d9b59b1b59a9b59aeb59a9b59a9b5999b5999b59a0b5999b59a9b5999b5999b59a0b5999b5999b59b1b5999b59aeb59a9b5999b59b1b5993b59b1b59a9b5999b59aeb59a9b5999b5971b5771
def bank62 : ℕ := 0xb73a1b7367b7314b7319b7310b7319b72e7b7293b72aeb7267b7259b725db7268b726eb7259b726eb7241b7259b7241b7241b7244b71ddb7167b7161b716eb7169b7169b7169b7169b7169b7169b7159b7159b7159b7104b70e1b70eeb70d9b70a7b7099b7081b7099b7099b7099b7099b7099b7090b7099b7093b7090b7099b7099b7099b7090b7054b706eb6fd4b6f47b6f4fb6f69b6f47b6f60b6dcfb6dc7b6dd9b6dd9b6dd9b6df1b6d54b6d29b6d1cb6c9eb6ca0b6c99b6c99b6ca9b6c69b6c6eb6c59b6c47b6c14b6c29b6c19b6c20b6c19b6c20b6c2eb6c29b6c19b6befb6beeb6be0b6bceb6bc4b6bd9b6bc4b6bd9b6be9b6ba7b6b99b6b83b6b44b6b6eb6ad4b6ad9b6aceb6ad3b6ae7b6ad9b6ad9b6ad3b6a94b6aa9b6a11b6a19b6a1db6a29b6a19b6a19b6a19b6a19b6a19b6a1db6a0fb6a19b6a19b6a19b6a19
def bank63 : ℕ := 0xb8319b8319b8329b8319b8326b832eb82f1b82e0b82e9b82e9b82c7b82d9b82eeb82d9b82c4b82c4b8266b8254b8241b826eb8269b8254b8244b8241b8242b8242b8214b820bb80d4b80c4b80d4b80e9b8067b7fd4b7f14b7ed4b7ee0b7ee9b7d91b7ba8b7a14b7a04b79d4b79eeb79d4b79e9b79e0b79e0b79d9b79d9b79ecb79e9b7971b77ceb77f1b7724b7719b7719b7719b770fb772cb75e5b75d9b75f1b75e9b75d9b75c4b75c1b75c2b75e9b75c4b75d6b75e9b75e9b75b1b75aeb7571b7531b74f1b74e9b74e0b74b1b74a0b74b1b7487b74a0b74aeb7460b746eb7460b7460b7469b7471b7471b7471b7471b7471b7471b7471b7459b7459b7459b7459b7459b7469b7469b7469b746eb7469b7448b73e1b73f1b73eeb73eeb73c4b73d6b73edb73ddb73d9b73eeb73c2b73c2b73e9b73e9b73ddb73e7b73eeb73d4
def bank64 : ℕ := 0xb8aaeb8aaeb8aaeb8a67b8a6eb8a6eb8a6eb8a60b8a44b8a60b8a60b8a60b8a60b8a5db8a60b8a60b8a60b8a60b8a60b8a6eb8a44b8a6eb8a63b8a6eb8a60b8a60b8a71b8a6eb8a6eb8a71b8a71b8a71b8a6eb8a6eb89f1b89eeb89eeb89f1b89f1b89e9b89eeb89e9b89eeb89eeb89f1b89eeb89e9b899db89aeb89a9b89aeb891db889db889db88aeb889db881db861db85d5b85e1b85e9b85e1b85eeb85e2b85e1b852eb852eb8521b8531b849db84a1b8427b8429b8421b842db841db841db8431b8431b8429b8404b83e7b83c4b83f1b83c4b83eeb83f1b83e9b83f1b83e9b83c7b83f1b83c7b8371b8371b836eb8347b8369b8369b8360b836eb8359b8369b8356b8359b8359b8360b8359b8344b8369b8369b8369b8341b8360b8369b8369b836eb8359b8331b8329b8319b8320b832eb8319b8319b8319b8319b8320
def bank65 : ℕ := 0xb905db9060b9060b905db9060b9072b9060b905db9069b9059b9059b9059b9054b904bb9069b906eb8fc9b8feeb8feeb8feeb8fe1b8fddb8feeb8ff1b8ff1b8feeb8feeb8ff1b8ff1b8f9db8fb1b8fa9b8f1db8f21b8f1db8f1eb8e5eb8e5eb8e5db8e5db8e5db8e6db8e61b8e54b8e54b8e54b8e48b8e42b8e42b8e42b8e5db8e54b8e54b8e5eb8e54b8e54b8e54b8d9eb8d94b8d94b8d94b8d9eb8d94b8da7b8da7b8da9b8da0b8daeb8da9b8daeb8da0b8da9b8da0b8d21b8d29b8d31b8d29b8ce4b8ce9b8ce9b8ce9b8cc7b8cc7b8ce9b8ceeb8ce1b8cc4b8ce9b8ce0b8c87b8ca9b8caeb8c87b8caeb8caeb8caeb8caeb8ca1b8ca1b8ca1b8cb1b8cb1b8bf1b8bf1b8b31b8b21b8b31b8b32b8b04b8b2eb8b28b8b2eb8b20b8b20b8b2eb8b31b8b31b8b20b8aa0b8aa0b8aa0b8aa0b8ab1b8aa0b8aa0b8a84b8aa0b8ab1
def bank66 : ℕ := 0xb9484b93a0b939db9384b939db93a0b9384b93a0b93a0b93b2b939bb93b2b939fb939db93a0b93a9b9399b9399b9387b9387b9399b9399b93a9b93b1b93b1b93aeb9320b932eb9302b932eb9320b9331b932eb9287b92a9b92b1b92b1b92aeb9284b9204b9204b9219b9204b9231b9231b9219b922eb921db9227b9220b921db9220b921db922eb9219b922eb9219b9219b9219b9219b9229b920ab9214b9219b9219b9219b9208b9208b9204b9204b9204b9220b9220b921db9220b9204b9220b9155b915db9144b9172b9160b916eb9160b9171b9160b9159b9159b9159b9171b9171b9159b9159b9159b9159b9171b9171b9160b9160b9171b9171b9161b9159b9159b9159b9159b9159b9147b9159b9169b9159b9160b9144b90c4b90c4b9060b9059b9071b9059b9071b9044b9044b9044b9059b9059b9069b9069b9069
def bank67 : ℕ := 0xb9c71b9c71b9c71b9c71b9c47b9c6eb9c44b9c69b9c14b9c29b9c20b9bc7b9be9b9be0b9be0b9b68b9ae8b9ad1b9adeb9a94b9a99b9a31b9994b99a9b99b1b99b1b9999b99b1b9999b99aeb9984b9999b99b1b98deb98d9b9871b9859b9871b9871b9871b9871b9859b9859b986eb9869b986eb986eb986eb9860b97e8b9771b9759b9771b9714b9731b9731b9719b9719b9731b9731b9719b9719b9704b9704b96d5b96c4b96deb96e9b96eeb96d9b96c4b96f1b96e0b96d9b96f1b9668b95d5b95f1b95f1b95f1b95d4b95eeb95c7b95d4b95eeb95c7b95c7b95c4b95eeb95c7b95d4b95f1b95f1b9554b9571b9571b9571b9571b94f1b94f1b94b1b94b1b9499b9499b9499b9499b94b1b94b1b94b1b94b1b94b1b94b1b9499b94a0b949eb94a0b94a0b94aeb94b1b94a0b9487b94a0b94a0b94a0b9484b9484b9484b9484
def bank68 : ℕ := 0xba119ba120ba047ba060ba071ba071ba047ba060ba007ba031ba031ba031ba019ba019b9fdeb9fd9b9ff1b9fdeb9fe9b9fc2b9fd9b9ff1b9fb1b9fb1b9faeb9fb1b9ec7b9ef1b9ef1b9ef1b9ef1b9ec7b9e54b9e71b9e71b9e71b9e67b9e71b9df1b9df1b9df1b9df1b9db1b9d94b9d87b9daeb9d87b9d84b9db1b9d99b9db1b9da9b9d9eb9d99b9d94b9d99b9d99b9db1b9d99b9db1b9d99b9d99b9d99b9db2b9daeb9db1b9d87b9da9b9db1b9daeb9da0b9da9b9da0b9da0b9da9b9d88b9d99b9da9b9da0b9da0b9da9b9db1b9d87b9d87b9db1b9db1b9d87b9db1b9d87b9d94b9db1b9db1b9da0b9d28b9c94b9ca9b9ca9b9c54b9c69b9c71b9c71b9c5db9c5db9c47b9c6eb9c60b9c60b9c60b9c60b9c5db9c5db9c5db9c60b9c60b9c59b9c59b9c44b9c61b9c59b9c59b9c42b9c47b9c47b9c47b9c69b9c59b9c69b9c5e
def bank69 : ℕ := 0xba9a0ba9a0ba9aeba9a0ba9a0ba9aeba9aeba9a8ba9a6ba9a6ba9b1ba9b1ba9aeba9aeba9aeba9aeba9aaba9b2ba9b1ba8f1ba8f1ba831ba831ba831ba826ba82eba82eba81dba81dba81dba7d5ba7e9ba795ba7a9ba79eba7a9ba7b1ba7b1ba787ba731ba729ba731ba707ba71eba729ba71eba731ba708ba731ba729ba6b1ba688ba6a9ba655ba65dba66eba66eba66eba65dba66eba5aeba59eba5a6ba5aeba5a6ba59eba5aeba5aeba5aeba5a9ba5aeba5adba56eba569ba4d5ba4e9ba4aeba3f1ba271ba1f1ba166ba15eba16eba16eba166ba15eba16eba169ba16eba169ba15eba15eba166ba166ba16eba147ba16eba16eba159ba159ba159ba169ba169ba148ba160ba160ba15dba15dba15dba15dba160ba160ba15dba15dba15dba160ba160ba160ba160ba16eba15dba147ba171ba171ba171ba171ba114ba129
def bank70 : ℕ := 0xbab84bab84bab84bab9dbabaebab94bab94babb1baba0bab88bab87bab91bab9dbab9dbab87bab87bab87bab87bab9dbab9dbab87bab87bab87bab87bab9dbab9dbab87baba8bab87bab87bab87bab87bab94babb1bab9ebab87bab87bab9ebab87bab87bab07bab07bab07bab20bab20bab26bab26bab28bab2ebab1ebab2ebab20bab20bab1ebab20bab20bab20bab20bab27bab31bab2ebab2ebab2ebab2ebab31bab2ebaab1baaaebaaaebaaaebaab1baaa0baa9ebaaa0baaa0baaa0baaa9baa47baa6ebaa60baa69baa69baa47baa6ebaa47baa47baa69baa47baa69baa60baa44baa69baa15baa29baa2ebaa20baa1ebaa29baa07baa21baa2ebaa29baa07baa29baa20baa20baa31baa20baa1ebaa2ebaa31baa31baa2ebaa2eba9b1ba9aeba9aeba9aeba9a0ba9a0ba9a7ba9a0ba9a0ba984ba984ba99eba9a0ba9a0
def bank71 : ℕ := 0xbb14dbb159bb168bb171bb0e8bb0e0bb0e0bb0e0bb068bb071bb059baff2bafeebaff1baff1bafe9bafc8bafe1bafe0bafe9bafe9baff1bafc4bafe0baf44baf55baf69baf60baf60baf59baf44baf6ebaf44baf5dbaf69baedebaec4baec4bae9dbaea0baea0bae99bae99bae9dbae99baea9baea0bae9ebae9ebaea1baea1bae94bae84bae99baea1bae84bae87bae99bae99bae99bae99baea0baea0baea9bae9ebae99baea0baeb1baeb1bae99bae99bae99bae99bae99baea0baea0baeb1baeb1baea9bae99bae99baea0bae99bae99bae99bae99bae99baea0baea9baea9bae1dbae29bae04bae2ebae2ebae19bad84bad99bad9fbad04bad2ebad02bad04bad04bad2ebad1dbad2ebad29bad20bad19bad2ebad31bad31bad04bad29bad1dbad32bad20bad04bad04bad04bad11bac5ebac60bac44bac60bac72bac60
def bank72 : ℕ := 0xbb9c7bb994bb99fbb991bb999bb91ebb89ebb8a0bb8a0bb8a0bb8a0bb8a9bb807bb829bb821bb804bb819bb819bb820bb804bb80bbb7ddbb7e1bb7c8bb7ddbb7d9bb7c4bb7c2bb7d9bb7e9bb744bb759bb6c4bb6c4bb6c4bb6eebb6eebb6c7bb6d9bb6dfbb6f1bb6c7bb6f1bb6f1bb647bb5b1bb587bb5b1bb5aebb571bb571bb544bb544bb544bb554bb547bb487bb487bb484bb49fbb49ebb4b1bb4b1bb414bb431bb431bb411bb402bb41ebb431bb41ebb420bb419bb407bb3d4bb3e9bb3f1bb384bb3b1bb38bbb3b1bb3b1bb3a9bb3a9bb3b1bb354bb371bb360bb2c4bb231bb220bb211bb22ebb21dbb21dbb21dbb21dbb220bb220bb220bb220bb220bb21dbb220bb220bb22ebb21dbb21dbb21dbb22ebb204bb204bb219bb219bb19dbb199bb184bb184bb199bb199bb199bb1a7bb184bb1a0bb199bb199bb199bb172
def bank73 : ℕ := 0xbc1a1bc155bc127bc128bc120bc129bc12ebc129bc129bc12ebc12ebc102bc11dbc12ebc102bc119bc119bc12ebc12ebc12ebc129bc12ebc12ebc107bc119bc119bc119bc119bc120bc120bc120bc129bc120bc120bc129bc129bc107bc12ebc120bc120bc12ebc104bc12ebc120bc120bc12ebc12ebc071bbff1bbff1bbff1bbff1bbfd4bbfd9bbfe0bbff1bbf68bbf71bbf71bbf71bbef1bbec4bbef1bbed9bbec4bbec4bbed9bbed9bbee0bbee7bbec4bbec4bbe68bbe44bbe44bbe59bbe59bbe69bbe48bbe6fbbe59bbe69bbe59bbe42bbdc7bbdc7bbdd9bbd87bbda0bbda0bbda0bbdb1bbd99bbd99bbd99bbd87bbdb1bbdb1bbda9bbcc7bbceebbceebbc71bbc69bbbd4bbb44bbb71bbb69bbb14bbb31bbb31bbb19bba9ebba31bba2ebba20bba19bba2ebba2ebba29bba2ebba19bba31bb9d4bb9c2bb9e9bb9c2bb9ee
def bank74 : ℕ := 0xbc8d4bc8e0bc8e0bc8d4bc8d4bc8dfbc867bc7e1bc7e7bc7d4bc7d4bc7ddbc7ddbc7dfbc7dfbc7d4bc7e7bc7d4bc7d4bc767bc754bc771bc771bc771bc771bc76ebc76ebc769bc761bc76ebc760bc747bc769bc744bc711bc720bc729bc729bc721bc72ebc729bc731bc731bc729bc729bc729bc731bc72ebc727bc702bc72ebc729bc720bc720bc704bc729bc729bc729bc726bc720bc721bc72ebc721bc721bc721bc721bc728bc668bc666bc66ebc66ebc672bc5a8bc5a1bc59dbc59dbc5a0bc587bc5a9bc584bc52ebc520bc529bc52ebc529bc521bc52ebc529bc529bc529bc52ebc529bc52ebc4eebc4c4bc4e9bc4c2bc4e7bc4e9bc4e2bc4eebc4e1bc49dbc467bc461bc469bc469bc41dbc3a7bc3a1bc3a1bc3a1bc3aebc3aebc315bc2a8bc2a8bc2aebc21dbc1ddbc19dbc1aebc1aebc1a9bc1a9bc19dbc1a7bc1a1
def bank75 : ℕ := 0xbcb87bcb84bcba9bcba9bcba0bcba0bcba0bcb84bcb99bcba9bcb99bcbaebcb99bcba9bcba1bcba1bcba1bcba1bcb99bcbaebcb94bcb81bcb94bcb94bcba0bcba9bcba9bcb84bcb84bcb84bcb84bcb84bcb84bcba0bcba9bcba9bcba9bcba9bcba9bcb87bcb99bcbb1bcba9bcb99bcb99bcba9bcbb1bcb99bcbaebcba1bcb9fbcbaebcbb1bcbb1bcb71bcb71bcb60bcb60bcb60bcb6ebcb6ebcb60bcb61bcb69bcb69bcb69bcb67bcb67bcb67bcb60bcb60bcb6ebcb6ebcb6ebcb60bcb6ebcae8bcae0bca14bca20bca14bca04bca20bca20bca20bca20bca29bc9a8bc927bc920bc92ebc92ebc919bc929bc920bc920bc92ebc92ebc904bc929bc901bc92ebc929bc8c4bc8c1bc8c4bc8e9bc8eebc8e0bc8e0bc8e0bc8e0bc8e0bc8f1bc8f1bc8f1bc8c4bc8e0bc8e0bc8e9bc8c7bc8e0bc8e0bc8e0bc8e8bc8eebc8eebc8ee
def bank76 : ℕ := 0xbd1f1bd171bd0c4bd0f1bd0e9bd0d9bd0f1bd0d4bd0d9bd0d9bd0e9bd0eebd0e9bd0eebcff1bcfeebcf71bcf69bcf60bcf60bcf71bcf71bcf52bcf71bcf59bcf59bcf59bcf59bcf71bcf6ebcf71bcedebce71bce59bce69bce60bce59bce5dbce5dbce60bce60bce69bce59bce59bce60bce59bce71bce71bce60bce6ebce59bce59bce59bce59bce6ebce47bce47bce60bce44bce44bce60bce1cbce2ebce14bcddcbcde0bcde0bcde0bcde0bcdddbcde0bcde0bcde0bcdddbcdc7bcdeebcde9bcde0bcdc7bcdd9bcdd9bcdc7bcdd9bcdd9bcdd9bcdc8bcdcebcdd9bcde0bcde0bcde0bcd6ebcd44bcd69bcd44bcd69bcd69bcd44bcd44bcd68bcd59bcd48bcd59bcd59bcd4dbcd60bcd59bcd61bcd60bcd71bcd59bccf1bcceebcc54bcc60bcc42bcc42bcc54bcb94bcba0bcbb1bcbb1bcb87bcb99bcb99bcb84bcb84bcb84
def bank77 : ℕ := 0xbd769bd747bd769bd769bd71dbd704bd704bd71dbd704bd704bd71dbd720bd720bd720bd72ebd71dbd71dbd71dbd704bd71dbd720bd720bd720bd71dbd720bd720bd720bd720bd720bd731bd731bd731bd720bd720bd684bd604bd620bd620bd620bd5c4bd5d4bd584bd599bd5a0bd599bd587bd58bbd599bd599bd5b1bd5a8bd5b1bd5b1bd5b1bd587bd5a9bd5b1bd587bd587bd599bd599bd599bd584bd584bd584bd594bd599bd587bd587bd5a9bd587bd514bd507bd507bd520bd52ebd52ebd529bd520bd529bd529bd504bd507bd504bd501bd507bd507bd529bd487bd4a9bd4a9bd4a0bd4a0bd41dbd420bd420bd41ebd431bd41ebd420bd41ebd420bd419bd401bd40bbd408bd391bd399bd3a9bd3afbd381bd3aebd3a9bd399bd3a9bd3a0bd3a9bd3a9bd307bd320bd320bd314bd29ebd21ebd219bd208bd219bd1cf
def bank78 : ℕ := 0xbde5dbde66bdda8bdda1bdce8bdcf2bdceebdceebdce9bdcc4bdcc2bdce9bdce7bdce1bdce1bdce9bdce9bdc9dbdc27bdc21bdbddbdbe1bdba7bdba1bdbaebdbaebdb15bdaa8bdaa8bdaaebdaa2bda55bda27bda28bda21bda21bda1dbda27bda2ebda2ebd99dbd95dbd91dbd92ebd929bd929bd91fbd914bd914bd91dbd91dbd927bd914bd8a1bd827bd814bd82ebd828bd820bd820bd820bd814bd82ebd82ebd814bd827bd814bd814bd7a7bd794bd79fbd79fbd7b1bd7b1bd7b1bd7b1bd7a0bd781bd7a0bd7aebd784bd7a9bd7a9bd7aebd781bd744bd760bd760bd760bd769bd744bd771bd771bd771bd744bd769bd760bd760bd760bd760bd747bd76ebd76ebd760bd760bd769bd76ebd769bd747bd769bd76ebd759bd759bd759bd744bd769bd769bd760bd751bd751bd751bd769bd769bd751bd769bd747bd76ebd76e
def bank79 : ℕ := 0xbe25dbe260be19ebe0c4be0e0be0f2be0c4be0e0be0c4be0c4be0c4be0e9be0d9be0eebe0f1be0f1be0e9be05dbe069be044be069be059be059be060be059be059be060be069be059bdfc4bdfd9bdf44bdf5fbdf6ebdf6ebdf6ebdf42bdf6ebdf5dbdf6ebdf44bdf44bdf5ebdf60bdf59bdf60bdf60bdf69bdf59bdf59bdf60bdf59bdf71bdf71bdf59bdf59bdf59bdf59bdf59bdf71bdf71bdf48bdf71bdf60bdf54bdf54bdf6ebdf6ebdf69bdf61bdf6ebdf6ebdf60bdf44bdf60bdf66bdf60bdf69bdf69bdf69bdf67bdf42bdf6ebdf69bdf6ebdf47bdf60bdf71bdf71bdf71bdf69bdf69bdf69bdf61bdf69bdf6ebdf69bdf69bdf44bdf69bdf60bdf11bdf07bdf20bdf29bdf2ebdf29bdf2ebdeeebdee1bdee9bdeeebdee9bdee9bdee9bdec4bdee9bdee0bde6ebde6ebde61bde61bde6ebde61bde61bde61bde68bde5d
def bank80 : ℕ := 0xbe7e0be7e0be7ddbe7eebe7ddbe7ddbe7ddbe7eebe7ddbe7ddbe7ddbe7e0be7e0be7debe7c2be7d9be7e0be7c7be794be79ebe7b1be7a0be7b1be6f1be644be660be651be669be614be631be629be629be60bbe631be5c4be5f1be5f1be5f1be5d9be5d9be5d9be5d9be5c7be5c4be5e1be5d9be5e9be5e0be5e0be5d4be5c4be5debe5debe5e1be5e1be5d9be5c4be5c4be5e9be5ddbe5c4be5eebe5c4be55ebe560be560be569be555be4c4be4e0be4c4be4d9be4e0be4e9be4d9be4e0be4e0be49dbe499be49dbe4a9be4b1be4a9be4a8be499be4a0be499be499be48dbe472be459be471be471be471be459be3f2be3eebe3e0be3e0be3e0be368be371be2e8be2e1be2e0be2c8be2e9be2d9be2c4be2c4be25dbe259be259be259be244be267be259be259be244be244be26ebe272be244be260be251be244be244be25d
def bank81 : ℕ := 0xbf129bf0b1bf0aebf0b1bf0a0bf0a0bf0a0bf0a0bf0a9bf007bf029bef9ebef1ebef20bef20bef20bef19beed4beed1beedfbee94bee82beea9bee82beeb1beeaebee87bee84bee84bee84bee28bee29bee19bee19bee04bee27bee20bee19bee19bee04bee04bee31bee31bedb1bedb1bedb1bed28bed20bed19bed31bed31bed31becb1bebf1bebd4bebe0bebe0bebeebebc4bebeebebc7bebeebebe0bebe0bebeebebeebebd9bebf1bebc4bebe9bebe0bebe0bebe9bebe9bebe0bebe0bebd9bebc7bebf1bebdfbebeebebeebebc7bebf1bebdebebd1bebf1bebf1bebf1beb54beb54beb44beb47beb44beb44beb5fbeb44bea87bea87beab1beab1be9f1be947be947be971be96ebe971be931be904be902be919be919be884be8a9be899be804be804be804be804be80bbe7ddbe7e1be7ddbe7c8be7ddbe7e0be7e0be7e0
def bank82 : ℕ := 0xbf9a6bf9aebf9aebf9a9bf96ebf96dbf969bf8d5bf8e9bf831bf7eebf771bf5f1bf5eebf5e9bf5e9bf5e6bf5e6bf5debf5debf5debf5e9bf5f1bf5f1bf5c8bf5e9bf5c8bf571bf55dbf55dbf55dbf551bf55dbf547bf547bf547bf547bf547bf547bf547bf547bf547bf568bf547bf55dbf55dbf554bf547bf547bf547bf547bf55ebf547bf547bf547bf547bf547bf4c7bf4f1bf4debf4c7bf4e9bf4eebf4e9bf4e0bf4ddbf4eebf4eebf4c2bf4e9bf4e0bf4eebf4e9bf4eebf4c7bf4eebf4d9bf4d9bf4d9bf4d9bf4d9bf4d9bf4eebf4eebf4eebf4c2bf4e0bf4d9bf4d9bf4e1bf4c4bf4c2bf447bf447bf459bf469bf459bf448bf46fbf459bf469bf46ebf46ebf459bf46ebf3f1bf35ebf360bf36ebf359bf371bf371bf314bf319bf2c7bf2e9bf2f1bf244bf1d4bf1d9bf1f1bf1c7bf1d9bf1d9bf1eebf107bf129bf131
def bank83 : ℕ := 0xbfea7bfea0bfea0bfea0bfea0bfea6bfea8bfea6bfea0bfea0bfea0bfea0bfea9bfeaebfe87bfea9bfe87bfe87bfe87bfea9bfeaebfe47bfe69bfe60bfe60bfe69bfe6ebfe61bfe47bfe69bfe69bfe47bfe5ebfe6ebfe69bfe44bfe60bfe69bfe15bfe29bfe28bfe26bfe26bfe31bfe31bfe2ebfe2ebfe2ebfe20bfe20bfe31bfd71bfd71bfd71bfcb1bfcb1bfcaabfcb2bfcaebfcaebfcaebfcaebfca7bfca0bfc84bfc84bfca0bfca0bfca0bfc9ebfca0bfca0bfca0bfca0bfca0bfc9ebfcb1bfcaebfcb1bfcaebfcaebfc31bfc2ebfc2ebfc31bfc2ebfc31bfc1ebfc29bfc31bfbb1bfb87bfba9bfb87bfbb1bfbaebfb9dbfb9dbfba6bfbaebfba9bfb55bfb69bfb15bfb29bfb1ebfb1dbfb2ebfb2ebfa6ebfa6ebfa66bfa5ebfa6ebfa5ebfa66bfa15bfa2ebfa1dbfa2ebfa1dbfa2ebfa2ebf9a6bf9aebf99ebf9aebf99e
def bank84 : ℕ := 0xc01b1c01b1c01b1c01b1c0199c0199c0199c0199c01a0c0199c019ec0199c01a9c01a9c019dc01a0c01a0c019dc01a0c019dc01a0c01b2c0199c01a9c0199c01a9c01a9c0184c01a0c0184c0104c0104c0104c0104c0131c0119c00a0c00b1c0099c0099c00b1c00b1c0087c0099c0099c0099c0099c00a1c0099c00a0c00a0c00b1c00b1c0099c0099c0099c0099c00b1c0099c00b1c0099c0099c00b1c00a0c00a0c00aec00a0c0084c00a0c009dc009dc0084bffd5bffe0bfff2bffe0bffe0bffc4bffc4bffc4bffc8bffc8bfff1bffe9bffd9bffcbbffd4bffd9bffd9bffeebffeebff49bff6ebff6ebff6ebff61bff5dbff69bff6ebff71bff6ebff1dbff31bff31bff31bff20bff20bff2ebff2ebff2ebff31bff20bff1ebff20bff2ebff2ebfeb1bfeb1bfeaebfeb1bfeaebfeaebfeaebfeaebfe9ebfe9ebfea0bfea0
def bank85 : ℕ := 0xc06b1c06b1c0684c0699c06aec06b1c06b1c0614c0631c0631c0631c0631c05f1c0571c0571c0571c0560c0547c056ec056ec0554c0554c0547c056ec0544c0554c0547c0547c0571c0571c0571c04d5c0468c0471c0459c0469c045ec0459c0444c0459c0444c0444c0415c0431c0431c0419c0419c042ec0419c0419c0419c0419c041dc0420c042ec0427c041dc042ec041dc0420c0419c0404c0384c0384c0384c0399c03aec03b1c03b1c0399c0399c0399c0394c03a9c038ac0399c03b1c03b1c03a9c03a9c0399c0399c0387c0399c0387c03aec03b1c03b1c03a9c0399c03b1c03aec0307c02a0c02aec02a0c02aec0282c02b2c02a0c0284c029dc01a0c0184c01a0c0184c01a0c019dc0184c0184c0184c0184c01a0c01a0c01a0c01a0c01b2c019bc019dc019fc0187c01b1c01a0c01aec01a0c01a0c01b1c01b1
def bank86 : ℕ := 0xc0d59c0d1ec0d19c0d1dc0d20c0d20c0d1dc0d1dc0d1dc0d20c0d20c0d2ec0d1dc0d20c0d20c0d20c0d20c0d1dc0d1dc0d1dc0d08c0d1ec0d29c0d19c0d29c0d02c0d07c0d07c0d07c0d29c0d20c0cc7c0ce9c0cdec0cd1c0c94c0ca0c0ca0c0c28c0ba8c0bb1c0bb1c0bb1c0bb1c0ba9c0b84c0b54c0b47c0b6ec0b71c0b71c0b71c0b71c0b14c0b19c0b20c0b2ec0ab1c0a28c0a19c0a2ec0a19c0a29c0a2ec0a2ec0a31c0a31c0a29c09b1c0914c0919c0931c0931c0931c0919c0919c0904c0931c092ec0919c0919c08b1c0899c08b1c07dec07d9c07d9c07d9c07d9c07c4c07e1c07e0c07e0c07e0c07e0c07c7c07eec07ddc07ddc07ddc07ddc07e0c07e0c07ddc07d9c07e0c07e0c07e9c07d4c07c7c07f1c07c7c07f1c07c7c07f1c07c7c07f1c07e9c07f1c07f1c07e9c07e9c0794c07a9c0728c0694c06a0c06b1
def bank87 : ℕ := 0xc1369c1347c12f1c12eec12c7c12f1c125dc125ec125dc1261c125ec119ec119dc119dc1194c11a1c119dc11adc1188c1194c1194c1182c119dc1182c1182c1194c1194c1194c119ec1194c10dec10d4c10dec10d4c10d4c10d4c10d4c10e7c10e7c10eec10eec10c7c10eec10d9c10d9c10d9c10e9c10e9c10eec10e0c10f1c10c7c10e9c10eec10f2c10f1c10e9c10e0c10e0c10c8c10e9c10d9c10d4c10d9c10f1c10d9c10d9c10d9c10f1c10d9c10dec10e9c10f1c10d9c10b1c10b1c10b1c10b1c1031c1014c1031c1031c1031c0f94c0fb1c0fa7c0f99c0fb1c0ec7c0ef1c0ef1c0ef1c0ec7c0ef1c0ef1c0ef1c0eb1c0eaec0e99c0eb1c0e84c0e87c0e87c0eaec0e87c0e99c0eb1c0eb1c0e47c0e71c0e60c0d87c0da0c0db1c0db1c0da0c0d87c0d54c0d71c0d71c0d69c0d71c0d71c0d42c0d69c0d5ec0d71c0d59
def bank88 : ℕ := 0xc1c44c1c71c1bb1c1bb1c1bb1c1ba1c1af1c1af1c1aeec1aeec1aeec1aeec1af1c1af1c1ae0c1aeec1ae0c1aeec1aeec1ae8c1ae9c1aa4c1ab1c1aa9c1aa9c1a84c1aa9c1a87c1aa9c1aa9c1a87c1aa1c1aaec1aa9c1a21c1a20c1a20c1a2ec1a29c1a2ec1a07c1a20c1a29c1a29c19c7c19eec19e9c19e0c19eec19e0c19e0c19e0c19ddc19e0c19c4c19eec19eec19e0c19e0c19e0c19e3c19f1c19f1c19eec19eec1971c196ec196ec1971c1971c1971c1971c196ec196ec1960c1960c1971c1927c1904c1929c1904c1931c192ec1931c1904c1929c191dc189dc181dc182ec17ddc17eec17e9c15ddc155dc1561c1515c151dc152ec1529c1531c152ec152ec1529c152ec1529c152ec149dc1427c1421c1431c1422c142ec1421c136ec1361c1361c136ec135dc135dc1361c136dc1369c1371c1369c1371c1371c1347
def bank89 : ℕ := 0xc1f60c1f60c1f60c1f5dc1f60c1f60c1f60c1f44c1f44c1f60c1f6ec1f47c1f47c1f71c1f71c1f69c1f60c1f59c1f59c1f59c1f60c1f60c1f5dc1f5dc1f60c1f69c1f59c1f59c1f59c1f59c1f59c1f60c1f6ec1f60c1f60c1f69c1f69c1f59c1f59c1f6ec1f69c1f60c1f59c1f44c1f59c1f47c1f47c1f44c1f44c1f44c1f69c1f44c1f59c1f59c1f48c1f59c1f59c1f59c1f60c1f4dc1f68c1f60c1f61c1f71c1f71c1f42c1f60c1ed4c1ec2c1ee0c1e14c1e14c1e19c1e2ec1db1c1db1c1da0c1d99c1d87c1da0c1d99c1d99c1d99c1d87c1d99c1d99c1d8ec1d88c1d2ec1d29c1d29c1d04c1d29c1d04c1d04c1d04c1d20c1d20c1d21c1d21c1d21c1d21c1d2ec1d2ec1d2ec1ce7c1ceec1cf1c1ceec1ceec1ce0c1ce0c1ce0c1cc4c1ce0c1ce0c1cc4c1ce0c1c60c1c60c1c60c1c60c1c71c1c60c1c61c1c61c1c61c1c72
def bank90 : ℕ := 0xc2760c2760c2760c2760c2760c2760c275dc2744c2744c271dc2704c2704c271dc2704c2720c2720c2720c271ec2720c269dc269ec26a0c26a0c269ec26b1c26a9c26a9c2681c2684c2684c2687c26a9c2687c2607c2607c262ec2620c262ec2629c2620c2629c2629c2629c2607c2607c2607c2594c2587c2587c2599c2599c2587c2599c2584c2584c2584c2594c2599c2581c25afc25a9c2599c2581c2588c258bc2511c2508c2519c2520c2520c249ec241ec2414c2429c2420c2429c2429c2387c23a9c23aec2399c23b1c2392c23b1c23b1c2399c23aec2331c229ec22b1c2299c2299c2299c2299c22b1c22a0c22a0c22a9c2299c2299c2299c2294c22b1c22aec22a9c22aec22a9c2231c222ec2131c2131c2129c2084c2031c2031c2019c1fcfc1fd9c1fc7c1feec1fe9c1fddc1feec1f9cc1fa0c1fa0c1f5cc1f54
def bank91 : ℕ := 0xc2b6ec2b60c2b60c2b60c2b69c2ae7c2a68c2a60c2a69c2a60c2a44c2a54c2a60c2994c29a0c29a0c29a0c29a0c29aec29a0c29aec29aec29aec2928c2920c291fc2921c2929c2931c2919c2919c292ec2919c2929c2931c2919c2931c2931c292ec2931c28f1c28e9c28e9c28e9c28e9c28e9c28c7c28eec28eec28d4c28d4c28d9c28eec28d4c28c1c28c4c28c4c28c4c28c4c28e0c28e9c28e9c28c4c28e9c28e9c28eec28e9c28e9c28c7c28eec28d9c28d9c28d9c28e9c28e9c28d1c28d1c28d1c28d1c28e0c28e9c28e9c28c7c28e9c28e9c28c7c28eec28eec28c7c28e9c28f1c28c7c28f1c28f1c28f1c28e0c28e0c2884c2894c2844c27c4c2744c2760c2760c2760c2760c2760c2771c2771c2771c2768c2771c2759c2760c2747c2759c2759c2759c274bc275dc276ec275dc275dc275dc2760c2760c2760c275d
def bank92 : ℕ := 0xc2ca9c2caec2cb1c2cb1c2cb1c2cb1c2cb1c2c9ec2c84c2c9ec2cb1c2ca0c2ca0c2ca0c2ca9c2ca9c2ca9c2c9fc2cb2c2cb1c2cb1c2c88c2ca9c2ca1c2ca9c2ca9c2c99c2c28c2c2ec2c04c2c2ec2c2ec2c2ec2c20c2c2ec2c31c2c19c2c31c2c31c2c31c2c31c2c31c2c31c2c1ec2c04c2c1ec2c04c2c32c2c04c2c1dc2c1dc2c2ec2c2ec2c31c2c27c2c19c2c32c2c32c2c20c2c32c2c29c2c31c2c31c2c2ec2c2ec2c31c2c1ec2c1ec2c1dc2c2dc2c1dc2c14c2c14c2c14c2c29c2c2ec2c29c2c20c2c21c2c21c2c21c2c21c2c21c2c21c2c31c2c31c2c31c2c27c2c27c2c21c2c2ec2c2ec2c21c2c22c2c21c2c21c2c21c2c27c2c29c2c2ec2b6ec2b67c2b69c2b69c2b6ec2b61c2b61c2b61c2b6ec2b6ec2b6ec2b6ec2b71c2b67c2b67c2b59c2b60c2b44c2b44c2b60c2b67c2b69c2b69c2b67c2b67c2b61c2b60c2b6e
def bank93 : ℕ := 0xc2dc4c2df1c2df1c2de7c2dc4c2de9c2dd9c2dc8c2defc2de0c2df1c2d31c2d2ec2d2ec2d04c2d31c2d31c2d21c2d31c2d31c2d2ec2d2ec2d2ec2d20c2d29c2d08c2d32c2d20c2d31c2d20c2d29c2d29c2d08c2d1fc2d19c2d1fc2d19c2d31c2d31c2d04c2d07c2d04c2d2ec2d14c2d1fc2d1fc2d31c2d31c2d29c2d31c2d29c2d31c2d31c2d04c2d04c2d04c2d04c2d14c2d19c2d20c2d20c2d20c2d20c2d2ec2d2ec2d18c2d20c2d27c2d29c2d20c2d04c2d04c2d1fc2d19c2d1fc2d19c2d32c2d20c2d04c2d32c2d20c2d1dc2d14c2d1ec2d1ec2d1ec2d20c2d07c2d1ec2d1ec2d30c2d26c2d26c2d2dc2d2dc2d32c2d29c2d29c2d1ec2d1ec2d1ec2d1ec2d29c2d1ec2d1ec2d30c2d31c2d29c2d29c2d31c2d2dc2d2dc2d32c2caec2c9dc2caec2caec2c9dc2caec2cadc2cadc2ca9c2ca9c2ca9c2cb1c2cb1c2cb1c2ca9
def bank94 : ℕ := 0xc2e5fc2e59c2e5fc2e69c2e60c2e60c2e60c2e6ec2e6ec2e6ec2e61c2e61c2e61c2e69c2e69c2e69c2e69c2e69c2e6ec2e6ec2e6ec2e6ec2e6ec2e6ec2e64c2e61c2e61c2e61c2e54c2e54c2e54c2e54c2e54c2e54c2e4bc2e44c2e71c2e71c2e71c2e71c2e71c2e71c2e44c2e44c2e69c2e44c2e60c2e71c2e6fc2e41c2e69c2e69c2e72c2e60c2e71c2e60c2e60c2e44c2e44c2e71c2e71c2dc4c2dc1c2de9c2deec2deec2deec2deec2deec2de0c2de0c2dddc2dddc2dc4c2de9c2de9c2deec2de0c2de0c2de0c2de0c2de0c2deec2deec2deec2de0c2de0c2de0c2de0c2de0c2de9c2de9c2dcbc2dd4c2dd4c2dd4c2dd4c2dd4c2dd4c2de9c2deec2deec2deec2de1c2de1c2de1c2de0c2de0c2de0c2de9c2de9c2de9c2de9c2de9c2deec2deec2deec2deec2de1c2de4c2de1c2de1c2deec2deec2dd4c2dc4c2dc4c2dde
def bank95 : ℕ := 0xc2fb2c2faec2faec2fb1c2f9ec2f9ec2fa0c2f87c2fb0c2fa6c2fa6c2fadc2fadc2fb2c2f9ec2f9ec2f9ec2f9ec2fa9c2fa9c2f9ec2fb0c2f9ec2fa9c2fa9c2fa9c2fb1c2fa9c2fa9c2fadc2fadc2fb2c2fb1c2fadc2fadc2f2ec2f2ec2f1dc2f2ec2f1dc2f2ec2f1ec2f1ec2f14c2f1ec2f08c2f2fc2f2ec2f20c2f2ec2f2ec2f31c2f20c2f21c2f31c2f31c2f31c2f2ec2f31c2e71c2e6ec2e44c2e69c2e69c2e71c2e60c2e72c2e60c2e48c2e69c2e69c2e59c2e44c2e67c2e71c2e71c2e44c2e5ec2e44c2e44c2e54c2e71c2e71c2e54c2e5fc2e5fc2e44c2e47c2e44c2e71c2e71c2e6ec2e59c2e5fc2e59c2e5fc2e48c2e69c2e44c2e44c2e44c2e71c2e71c2e69c2e71c2e69c2e67c2e58c2e60c2e60c2e59c2e6ec2e6ec2e60c2e60c2e60c2e60c2e54c2e44c2e72c2e44c2e60c2e60c2e72c2e5dc2e44c2e44c2e59
def bank96 : ℕ := 0xc30e0c30ddc30ddc30e0c30e0c30e0c30e0c30e0c30e9c30eec30c4c30e9c30f1c30f1c30f1c30e1c30e1c30e1c30e1c30e1c30e1c30e9c30e9c30eec30e0c30e7c30e7c30f1c30e2c30e1c30eec30eec30e1c30e1c30eec30e7c302ec3027c3029c3029c3029c3021c3021c302ec302ec302ec302ec302ec3021c3021c3021c3027c3027c301ec301ec301dc301dc302dc3014c3014c3014c301ec3004c301ec3031c3031c3031c3031c3031c302ec3029c3031c3031c3031c3029c3029c3029c3008c3031c3031c301fc3032c3029c3031c3020c302ec302ec302ec3029c3021c3029c3029c3004c302ec3019c2fa8c2faec2fa9c2fa0c2fb1c2fa0c2fa0c2fb1c2fb1c2f9ec2f84c2f9ec2fb1c2fb1c2fb1c2fb1c2f99c2fa7c2f99c2faec2fb1c2f9dc2faec2fb2c2f84c2f9dc2f84c2fb2c2fa9c2fb1c2fb1c2fb2c2fa0
def bank97 : ℕ := 0xc3147c314bc3161c3161c3161c316ec316ec315dc315dc316ec314bc316ec3147c314bc316ec316ec314bc315dc315dc316ec316ec3161c3161c3161c3169c3169c3160c3160c3160c3160c3160c316ec316ec316ec3171c3171c3171c3171c3171c3171c3144c3160c3171c3144c3169c3144c3144c3141c316fc3160c3171c3160c3172c3169c3169c3160c3160c316ec316ec316ec316ec30c4c30c1c30eec30e9c30f1c30f1c30c4c30c4
def banks : Array ℕ := #[bank0,bank1,bank2,bank3,bank4,bank5,bank6,bank7,bank8,bank9,bank10,bank11,bank12,bank13,bank14,bank15,bank16,bank17,bank18,bank19,bank20,bank21,bank22,bank23,bank24,bank25,bank26,bank27,bank28,bank29,bank30,bank31,bank32,bank33,bank34,bank35,bank36,bank37,bank38,bank39,bank40,bank41,bank42,bank43,bank44,bank45,bank46,bank47,bank48,bank49,bank50,bank51,bank52,bank53,bank54,bank55,bank56,bank57,bank58,bank59,bank60,bank61,bank62,bank63,bank64,bank65,bank66,bank67,bank68,bank69,bank70,bank71,bank72,bank73,bank74,bank75,bank76,bank77,bank78,bank79,bank80,bank81,bank82,bank83,bank84,bank85,bank86,bank87,bank88,bank89,bank90,bank91,bank92,bank93,bank94,bank95,bank96,bank97]
def node (i : ℕ) : ℕ × ℕ := let w := (banks[i/128]! >>> (20*(i%128))) % 1048576; (w%64,w/64)
def lanes : ℕ := 0x1001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001
def ready (w v : ℕ) : Correlation.Piece := ⟨mark (packedSlots 10 w),v,10⟩
def row0 : List Correlation.Piece := [ready 0x454443422d2c17160100 0x41000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4bfbebdbc0302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000,ready 0xe9e8d3d2bfbca8170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000,ready 0xea5945422f2e19180302 0x41000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x1d1c0706050403020100 0x41041041041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfbfae5e403020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041041,ready 0xedead9d6c3c2ac170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000,ready 0xea553f3e2b2817140300 0x40001000000000000000000000000040001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfcfbfaf8110e030100 0x41001000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041,ready 0xf3f00907060504030200 0x40041041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000,ready 0x3f3d3c3a2b2817140300 0x40001000000000000000000000000040001000000000000000000000000040001000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedead9d6c7c5c4c20300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041001000000000000000000000040001000000000000000000000000040001000000000000000000000000]
def row1 : List Correlation.Piece := [ready 0x432d2c19181716020100 0x41040000000000000000000000000000041041000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8d5d4be030201 0x1041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000041041000000000000000000000000000,ready 0x19181607050403020100 0x41041041001000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfaebe9e803020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000040041,ready 0xedebeae8d9d6d4170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040001000000000000000000000040041001000000000000000000000000,ready 0xea2d2b28191716140300 0x40001000000000000000000000000040041001000000000000000000000040001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000]
def row2 : List Correlation.Piece := [ready 0x432f2d2c191716030100 0x41001000000000000000000000000000041001000000000000000000000000000041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d5d4d2be030200 0x40041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000000000040041000000000000000000000000000,ready 0x1b191707050403020100 0x41041041001000000000000000000000001001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfaeae8e603020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040040000000000000000000000040041,ready 0xedebead9d7d617030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000000041001000000000000000000000000,ready 0xea2b2a28171614030200 0x40041000000000000000000000000040041000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000]
def row3 : List Correlation.Piece := [ready 0x2f2d2c17160503020100 0x41041001000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfcebead5d4d203020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000040,ready 0xedeae9e8d5d217030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041040001000000000000000000000000,ready 0xea2f2c19181714030200 0x40041000000000000000000000000040001041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x2d1b1716050403020100 0x41041041000000000000000000000000041000001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebeae6d403020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040000041000000000000000000000000041,ready 0xedeae9e8d7d617030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000041040001000000000000000000000000,ready 0xea2b2a19181714030200 0x40041000000000000000000000000040001041000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfcfa2b171413030100 0x41001000000000000000000000001040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xeeedead6070504030200 0x40041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001040000000000000000000000,ready 0xfdfc2b29281714030100 0x41001000000000000000000000000040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xedead9d8d60504030200 0x40041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001000000000000000000000000]
def row4 : List Correlation.Piece := [ready 0x2d2c1716050403020100 0x41041041000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebead5d403020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000041,ready 0xedeae9e8d6d217030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040000000000000000000000000041040001000000000000000000000000,ready 0xea2f2b19181714030200 0x40041000000000000000000000000040001041000000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfcfa2b281714030100 0x41001000000000000000000000000040001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xedead9d6070504030200 0x40041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040001000000000000000000000000]
def row5 : List Correlation.Piece := [ready 0x2f2d2c1b181716040100 0x41000040000000000000000000000000041040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdebeae9e6d5d4d20302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001041000000000000000000000000001,ready 0xe9e8d7d6d5d4d2170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000000041000000000000000000000000000000,ready 0xea2f2d2c2b2a19180302 0x41000000000000000000000000000000041000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x2f2c1b18050403020100 0x41041041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfce9e6d5d203020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000041,ready 0xedead7d6d5d4d2170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000000000040001000000000000000000000000,ready 0xea2f2d2c2b2a17140300 0x40001000000000000000000000000040001000000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfcfa29281312030100 0x41001000000000000000000000041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xefeed9d8070504030200 0x40041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041000000000000000000000,ready 0xfa2b2928171413120300 0x40001000000000000000000000041040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000,ready 0xefeeedead9d8d6070300 0x40001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001041000000000000000000000]
def row6 : List Correlation.Piece := [ready 0x45442f2e2d2c17160100 0x41000000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4d3d2bdbc0302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000,ready 0xe9e8d5d2bfbea8170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000,ready 0xea5943422f2c19180302 0x41000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x1d1c1b1a050403020100 0x41041041000000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfce7e6e5e403020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041000000000000000000000000000000041,ready 0xedead7d6c3c0ac170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000,ready 0xea55413e2b2a17140300 0x40001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfcfa1311100e030100 0x41001000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xf3f1f0ee070504030200 0x40041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041001000000000000000,ready 0x3d3a2b29282617140300 0x40001000000000000000000000000040001000000000000000000000040041001000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedeadbd9d8d6c7c40300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000040041001000000000000000000000040001000000000000000000000000]
def row7 : List Correlation.Piece := [ready 0x31302f2e2d2c17160100 0x41000000000000000000000000000000041000000000000000000000000000000041041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4d3d2d1d00302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041041000000000000000000000000000000041000000000000000000000000000,ready 0xe9e8d5d2c1beaa170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000,ready 0xea5743402f2c19180302 0x41000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfcfa27241310030100 0x41001000000000000000000040001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xf1eeddda070504030200 0x40041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040001000000000000000000]
def row8 : List Correlation.Piece := [ready 0x2f2e2c19181716030100 0x41001000000000000000000000000000041041000000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe8d5d4d2be17030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000000000040001000000000000000000000000000,ready 0x1b1a1918170403020100 0x41041040000000000000000000000000001041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead7d6d4c017030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000000000041000000000000000000000000000,ready 0xfcfa1715131210030100 0x41001000000000000000000040041001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040,ready 0x29282617151412030100 0x41001000000000000000000000040041001000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row9 : List Correlation.Piece := [ready 0x2f2c1b19181716040100 0x41000040000000000000000000000000041041001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdebeae9e8e6d5d20302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040041041000000000000000000000000001,ready 0xebe8d7d6d5d4d2170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000000040001000000000000000000000000000,ready 0xea2f2d2c2b2a19160302 0x41000000000000000000000000000040001000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x2f2c1b19180403020100 0x41041040000000000000000000000000000041001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfde9e8e6d5d203020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040041000000000000000000000000000001,ready 0xebead7d6d5d4d2170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000000000041000000000000000000000000000,ready 0xea2f2d2c2b2a17160300 0x40001000000000000000000000000000041000000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfcfa2928151312030100 0x41001000000000000000000000041001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040,ready 0xefeeecd9d80705030200 0x40041001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040041000000000000000000000,ready 0xfa292817151413120300 0x40001000000000000000000000041041001000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000,ready 0xefeeedecead9d8070300 0x40001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000040041041000000000000000000000]
def row10 : List Correlation.Piece := [ready 0x2d191817160503020100 0x41041001000000000000000000000000041041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfcebeae9e8d403020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000041041000000000000000000000000040,ready 0xedebeae9e8d417030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000041041001000000000000000000000000,ready 0xea2d1918171614030200 0x40041000000000000000000000000040041041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfc2b17151412030100 0x41001000000000000000000000040041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xefedecead60504030200 0x40041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041001000000000000000000000]
def row11 : List Correlation.Piece := [ready 0x2f2e2d19181716020100 0x41040000000000000000000000000000041041000000000000000000000000000001041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8d5d4be170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000041041000000000000000000000000000,ready 0x1b1a1918160503020100 0x41041001000000000000000000000000040041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedebeae8d7d4c0170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000040041001000000000000000000000000,ready 0xfdfc1514131210030100 0x41001000000000000000000040041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xfc2b2926171514120300 0x40001000000000000000000000040041001000000000000000000000040001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040]
def row12 : List Correlation.Piece := [ready 0x2d1b1918171607040100 0x41000040001000000000000000000000041041001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfaebeae9e8e6d40302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040041041000000000000000000000040001,ready 0xebe9e8d9d7d6d4170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041001000000000000000000000041001000000000000000000000000000,ready 0xea2d2b2a281918160302 0x41000000000000000000000000000040041000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x432f2c19180503020100 0x41041001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfce9e8d5d2be03020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040,ready 0xedebead5d4d3d2170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041000000000000000000000000000000041001000000000000000000000000,ready 0xea2f2e2d2c1716140300 0x40001000000000000000000000000040041000000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfdfc3f29281512030100 0x41001000000000000000000000040001000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xefecd9d8c20504030200 0x40041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000040001000000000000000000000,ready 0xfbfa2b17151413120300 0x40001000000000000000000000041041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000,ready 0xefeeedecead607060300 0x40001000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041041000000000000000000000]
def row13 : List Correlation.Piece := [ready 0x2f1b1918171603020100 0x41041000000000000000000000000000041041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8e6d203020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041041000000000000000000000000000,ready 0xebeae8d7d5d417030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000,ready 0xea2d2c2a191716030200 0x40041000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfc291715141312030100 0x41001000000000000000000000041041001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xefeeedecead805030200 0x40041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040041041000000000000000000000]
def row14 : List Correlation.Piece := [ready 0x1b191817160704020100 0x41040040001000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfaebeae9e8e6030201 0x1041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000040001,ready 0xebeae8d9d7d6d4170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041001000000000000000000000040041000000000000000000000000000,ready 0xea2d2b2a281917160302 0x41000000000000000000000000000041001000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x432f2c19181603020100 0x41041000000000000000000000000000040041000000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe9e8d5d2be03020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041001000000000000000000000000000]
def row15 : List Correlation.Piece := [ready 0x1b1a1917160504020100 0x41040041000000000000000000000000041001041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedebeae8d7d6c0170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000040041001000000000000000000000000,ready 0x2f2e2d2c191603020100 0x41041000000000000000000000000000040001000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8d5d2be170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041041000000000000000000000000000,ready 0xfc2b2928261514030100 0x41001000000000000000000000000041000000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xfdfcfa17151413100300 0x40001000000000000000000040001041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041]
def row16 : List Correlation.Piece := [ready 0x1b191817160704030100 0x41001040001000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfaebeae9e8e6030200 0x40041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000040001,ready 0xebe8d9d7d6d417030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041001000000000000000000000040001000000000000000000000000000,ready 0xea2d2b2a281916030200 0x40041000000000000000000000000000040001000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x432f2c19181703020100 0x41041000000000000000000000000000001041000000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xeae9e8d5d2be03020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041040000000000000000000000000000,ready 0xebead5d4d3d217030100 0x41001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000,ready 0xea2f2e2d2c1716030200 0x40041000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfc3f2928171512030100 0x41001000000000000000000000040001001000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xefecead9d8c205030200 0x40041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000040040001000000000000000000000,ready 0xfbfa1715141312030100 0x41001000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000,ready 0xefeeedecea0706030200 0x40041000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000]
def row17 : List Correlation.Piece := [ready 0x31302f2e191817160100 0x41000000000000000000000000000000041041000000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8d3d2d1d00302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041000000000000000000000000000000041041000000000000000000000000000,ready 0xebe8d5d4c1beaa170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000,ready 0xea5743402d2c19160302 0x41000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfc272415131210030100 0x41001000000000000000000040041001000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xf1efeeecddda05030200 0x40041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000040041001000000000000000000]
def row18 : List Correlation.Piece := [ready 0x1b1a1918171607040100 0x41000040001000000000000000000000041041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfaebeae9e8e7e60302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041041041000000000000000000000040001,ready 0xebe8d9d7d6d4c0170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041001000000000000000000000040001000000000000000000000000000,ready 0xea412d2b2a2819160302 0x41000000000000000000000000000040001000000000000000000000040041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x432f2e2c191803020100 0x41041000000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xe9e8d5d3d2be03020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000000,ready 0xebead5d4d3d2be170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000,ready 0xea432f2e2d2c17160300 0x40001000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfc3f2928261512030100 0x41001000000000000000000000040001000000000000000000000000040041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xefecdbd9d8c205030200 0x40041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041001000000000000000000000000040001000000000000000000000,ready 0xfbfa1715141312100300 0x40001000000000000000000040041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000,ready 0xf1efeeedecea07060300 0x40001000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041001000000000000000000]
def row19 : List Correlation.Piece := [ready 0x1b191817160706040100 0x41000040041000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfbfaebeae9e8e60302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000041001,ready 0xebe8d9d7d6d4c2170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040041001000000000000000000000040001000000000000000000000000000,ready 0xea3f2d2b2a2819160302 0x41000000000000000000000000000040001000000000000000000000040041001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x43422f2c191803020100 0x41041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xe9e8d5d2bfbe03020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000,ready 0xebead5d4d3d2bc170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000,ready 0xea452f2e2d2c17160300 0x40001000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfc3f3c29281512030100 0x41001000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xefecd9d8c5c205030200 0x40041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000,ready 0xfbfaf817151413120300 0x40001000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000,ready 0xefeeedecea0907060300 0x40001000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000]
def row20 : List Correlation.Piece := [ready 0x31301b1a191817160100 0x41000000000000000000000000000000041041041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe8d7d4c1c0aa170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000,ready 0x31302f2e191803020100 0x41041000000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4c1beaa170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000,ready 0xfc292726241512030100 0x41001000000000000000000000040001000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0x27241715141312100300 0x40001000000000000000000040041041001000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row21 : List Correlation.Piece := [ready 0x1d1b1a19181716060100 0x41000000040000000000000000000000041041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfbebeae9e8e7e6e40302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041041000000000000000000000001000,ready 0xebe8d7d4c3c2c0170100 0x41000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001000000000000000000000000040001000000000000000000000000000,ready 0xea413f3e2d2a19160302 0x41000000000000000000000000000040001000000000000000000000000040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0x45422f2e191803020100 0x41041000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xe9e8d3d2bfbc03020100 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000,ready 0xebead5d4bfbebc170300 0x40001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000,ready 0xea4543422d2c17160300 0x40001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000,ready 0xfc3d3c29261512030100 0x41001000000000000000000000040001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xefecdbd8c5c405030200 0x40041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000,ready 0xf8171514131211100300 0x40001000000000000000000041041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000,ready 0xf1f0efeeedecea090300 0x40001000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041041000000000000000000]
def row22 : List Correlation.Piece := [ready 0x595843422f2d2c171600 0x40000000000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4d2bfbea9a803 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000000,ready 0x1b090807060504030200 0x40041041041041000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfbfaf9f8e6030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000041041041,ready 0xedead9d7d6c5c2ae0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000000000000041001000000000000000000000000040001000000000000000000000000,ready 0x533f3c2b2a2817140300 0x40001000000000000000000000000040001000000000000000000000000040041000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row23 : List Correlation.Piece := [ready 0x4543422d2c1917160300 0x40001000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d5d4bfbebc0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000,ready 0xebe9e8d3d2bfbc030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000,ready 0x45422f2e191816030200 0x40041000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x1d191707060504030200 0x40041041041000000000000000000000001001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfbfaeae8e4030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040040000000000000000000000041041,ready 0xedebead9d6c3c2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000041001000000000000000000000000,ready 0x3f3e2b28171614030200 0x40041000000000000000000000000040041000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfbfaf81715110100 0x41000000000000000000000001000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041,ready 0xf0ecea09070605040302 0x41041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040000040000000000000000000,ready 0x3f3d3c2b281715140100 0x41000000000000000000000000000041001000000000000000000000000040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedecead9d6c5c4c20302 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001000000000000000000000000040041000000000000000000000000]
def row24 : List Correlation.Piece := [ready 0x47454443422d2c171600 0x40000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4bfbebdbcba03 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000,ready 0xe9e8d3d2bfbcaba80100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000,ready 0x595645422f2e19180302 0x41000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x331d1c07060504030200 0x40041041041000000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfbfae5e4ce030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041000000000000000000000000000000041041,ready 0xedead9d6c3c2adac0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000,ready 0x55543f3e2b2817140300 0x40001000000000000000000000000040001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfbfaf825110e0100 0x41000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041,ready 0xf3f0dc09070605040302 0x41041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001000000000000000,ready 0x3f3d3c3b3a2b28171400 0x40000000000000000000000000000040001000000000000000000000000040001000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedead9d6c7c6c5c4c203 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000040001000000000000000000000000040001000000000000000000000000]
def row25 : List Correlation.Piece := [ready 0x2f2d2c19181716030200 0x40041000000000000000000000000000041041000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x1b191817160504030200 0x40041041000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedebeae8d7d6d4030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040041001000000000000000000000000]
def row26 : List Correlation.Piece := [ready 0x2f2d2c18171605030200 0x40041001000000000000000000000000041040000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfcebeae9d5d4d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000001041000000000000000000000000040,ready 0xedeae9e8d5d4d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000041040001000000000000000000000000,ready 0x2f2d2c19181714030200 0x40041000000000000000000000000040001041000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x2d1b1817160504030200 0x40041041000000000000000000000000041040001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebeae9e6d4030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040001041000000000000000000000000041,ready 0xedeae9e8d7d6d4030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000041040001000000000000000000000000,ready 0x2d2b2a19181714030200 0x40041000000000000000000000000040001041000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfa2b171413120100 0x41000000000000000000000000041040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xefeeedead60705040302 0x41041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040001041000000000000000000000,ready 0xfdfc2b29281714120100 0x41000000000000000000000000040040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xefedead9d8d605040302 0x41041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001001000000000000000000000]
def row27 : List Correlation.Piece := [ready 0x2d2c1917160504030200 0x40041041000000000000000000000000041001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebeae8d5d4030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040041000000000000000000000000041,ready 0xedebeae9e8d6d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000040000000000000000000000000041041001000000000000000000000000,ready 0x2f2b1918171614030200 0x40041000000000000000000000000040041041000000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfa2b281715140100 0x41000000000000000000000000000041001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xedecead9d60705040302 0x41041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040041000000000000000000000000]
def row28 : List Correlation.Piece := [ready 0x2f2d2c17160504030200 0x40041041000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebead5d4d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000041,ready 0xedeae9e8d6d5d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001040000000000000000000000000041040001000000000000000000000000,ready 0x2f2c2b19181714030200 0x40041000000000000000000000000040001041000000000000000000000000001040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x2d2c1b17160504030200 0x40041041000000000000000000000000041000001000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebeae6d5d4030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000040000041000000000000000000000000041,ready 0xedeae9e8d7d6d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000041000000000000000000000000041040001000000000000000000000000,ready 0x2f2b2a19181714030200 0x40041000000000000000000000000040001041000000000000000000000000041000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfa2b281714130100 0x41000000000000000000000000001040001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xeeedead9d60705040302 0x41041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040001040000000000000000000000,ready 0xfdfcfa2b292817140100 0x41000000000000000000000000000040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xedead9d8d60705040302 0x41041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001000000000000000000000000]
def row29 : List Correlation.Piece := [ready 0x312f2e2d2c1a17160300 0x40001000000000000000000000000000041000040000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae7d5d4d3d2d00300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041041000000000000000000000000001000041000000000000000000000000000,ready 0xe9e8d5d2c1c0be030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000,ready 0x4341402f2c1918030200 0x40041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcfa27261713100100 0x41000000000000000000000040001000001000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xf1eeeadbda0705040302 0x41041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000040000040001000000000000000000]
def row30 : List Correlation.Piece := [ready 0x5b45442f2e2d2c171600 0x40000000000000000000000000000000041000000000000000000000000000000041041000000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xe9e8d5d2bfbea9a80100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000,ready 0x1f1d1c1b1a0504030200 0x40041041000000000000000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedead7d6c3c0afac0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000,ready 0xfdfcfa1311100f0e0100 0x41000000000000000000041041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0x513d3a2b292826171400 0x40000000000000000000000000000040001000000000000000000000040041001000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row31 : List Correlation.Piece := [ready 0x43422f2c1b1918171600 0x40000000000000000000000000000000041041001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8e6d5d2bfbe03 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040041041000000000000000000000000000,ready 0x2f1b1918070604030200 0x40041040041000000000000000000000000041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfbfae9e8e6d2030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000000041001,ready 0xebead9d7d6d5d4c20300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000041041001000000000000000000000000041000000000000000000000000000,ready 0x3f2d2c2b2a2817160300 0x40001000000000000000000000000000041000000000000000000000000040041041000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row32 : List Correlation.Piece := [ready 0x2f2c1918171605040200 0x40040041000000000000000000000000041041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebeae9e8d5d20301 0x1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041041000000000000000000000000041,ready 0xedebeae8d6d5d4d20100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041040000000000000000000000000040041001000000000000000000000000,ready 0x2f2d2c2b191716140302 0x41000000000000000000000000040041001000000000000000000000000001041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row33 : List Correlation.Piece := [ready 0x312d1b1a191817160400 0x40000040000000000000000000000000041041041000000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe9e8d7d6d4c1c00100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040041000000000000000000000000041001000000000000000000000000000,ready 0x312f2e2c191805030200 0x40041001000000000000000000000000000041000000000000000000000000000040041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedebead5d4d2c1be0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000040041000000000000000000000000000000041001000000000000000000000000,ready 0xfdfc2928272615120100 0x41000000000000000000000000040001000000000000000000000000041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xfa2b2717151413121000 0x40000000000000000000000040041041001000000000000000000000001000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000]
def row34 : List Correlation.Piece := [ready 0x312f2e1b191817160200 0x40040000000000000000000000000000041041001000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8e6d3d2d00301 0x1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000040041041000000000000000000000000000,ready 0xebeae8d7d5d4c1be0100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000,ready 0x43402d2c2a1917160302 0x41000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfc292715141312100100 0x41000000000000000000000040041041000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xf1efeeedecdad8050302 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040000000000000000000000000041041001000000000000000000]
def row35 : List Correlation.Piece := [ready 0x312f1b1a191817160200 0x40040000000000000000000000000000041041041000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d7d5d4c1c00100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000,ready 0x312f2e1b191816030200 0x40041000000000000000000000000000040041001000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d7d5d4c1be0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000,ready 0xfc292726151413120100 0x41000000000000000000000000041041000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xfc292717151413121000 0x40000000000000000000000040041041001000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040]
def row36 : List Correlation.Piece := [ready 0x312f2e1a191817160300 0x40001000000000000000000000000000041041040000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae9e8e7d3d2d00300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000001041041000000000000000000000000000,ready 0xebe8d5d4c1c0be030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000,ready 0x4341402d2c1916030200 0x40041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfc272617151312100100 0x41000000000000000000000040041001001000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xf1efeeeceadbda050302 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000040040041001000000000000000000]
def row37 : List Correlation.Piece := [ready 0x312e1b1a191817160300 0x40001000000000000000000000000000041041041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe8d7d4c1c0be030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000000,ready 0x312f2e1a191817030200 0x40041000000000000000000000000000001041040000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4c1c0be030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000,ready 0xfc292726171512100100 0x41000000000000000000000040040001001000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0x27261715141312100100 0x41000000000000000000000040041041001000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row38 : List Correlation.Piece := [ready 0x4731302f2e1918171600 0x40000000000000000000000000000000041041000000000000000000000000000000041041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe8d5d4c1beabaa0100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000,ready 0x3331301b1a1918030200 0x40041000000000000000000000000000000041041000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead7d4c1c0adaa0300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000,ready 0xfc272524151312100100 0x41000000000000000000000040041001000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0x3b292726241715141200 0x40000000000000000000000000040041001000000000000000000040041001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row39 : List Correlation.Piece := [ready 0x2f1d1b1a191817160600 0x40000000040000000000000000000000041041041001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfbebeae9e8e7e6e4d203 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040041041041000000000000000000000001000,ready 0xebe8d7d5d4c3c2c00100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041000000000000000000000000041001000000000000000000000000040001000000000000000000000000000,ready 0x413f3e2d2c2a19160302 0x41000000000000000000000000000040001000000000000000000000000040041000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x45422f2e1b1918030200 0x40041000000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xe9e8e6d3d2bfbc030100 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000000]
def row40 : List Correlation.Piece := [ready 0x331d1c1b1a1918171600 0x40000000000000000000000000000000041041041041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe8d7d4c3c0adac0100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040001000000000000000000000000040001000000000000000000000000000,ready 0x4745442f2e1918030200 0x40041000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebead5d4bfbeaba80300 0x40001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000,ready 0xfc3d3b3a292615120100 0x41000000000000000000000000040001000000000000000000000000040001000000000000000000000000041001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0x25171514131211100e00 0x40000000000000000000040041041041001000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row41 : List Correlation.Piece := [ready 0x432f2e2d2c1918171602 0x40000000000000000000000000000041041000000000000000000000000000041041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x1b1a1918160705040302 0x41041001000000000000000000000040041041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedebeae8d9d7d6d4c003 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041001000000000000000000000040041001000000000000000000000000]
def row42 : List Correlation.Piece := [ready 0x432f2c1b1a1918171604 0x40000000000000000000000000041041041000000000000000000000000040001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdebeae9e8e7e6d5d2be 0x40000000000000000000000000000040001000000000000000000000000041041041000000000000000000000000001,ready 0x2f2e2c1b191807040302 0x41040001000000000000000000000000041001000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfae9e8e6d5d3d20100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041001000000000000000000000000040041000000000000000000000000040001,ready 0xebead9d7d6d5d4d2be03 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041041001000000000000000000000000041000000000000000000000000000,ready 0x432f2d2c2b2a28171600 0x40000000000000000000000000000000041000000000000000000000000040041041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row43 : List Correlation.Piece := [ready 0x2f2d1b19181716050302 0x41001000000000000000000000000041041001000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfcebeae9e8e6d4d20100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040000000000000000000000000040041041000000000000000000000000040]
def row44 : List Correlation.Piece := [ready 0x2d1d1b1a191716050402 0x40041000000000000000000000000041001041001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfcebeae8e7e6e4d401 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000040041040041000000000000000000000000041,ready 0xedebeae9e8d7d6c3c001 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040001000000000000000000000000000041000000000000000000000000041041001000000000000000000000000,ready 0x413e2b2a191817161402 0x40000000000000000000000000040041041000000000000000000000000041000000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0x452f2e2d2c1916050302 0x41001000000000000000000000000040001000000000000000000000000000041041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfcebe8d5d4d3d2bc0100 0x41000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041041000000000000000000000000000040001000000000000000000000000040,ready 0xedebeae9e8d5d2bfbe03 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000040001000000000000000000000000000041041001000000000000000000000000,ready 0x43422f2c191817161400 0x40000000000000000000000000000040041041000000000000000000000000000040001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfc3d2b292826151401 0x1000000000000000000000000000041000000000000000000000000040041001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xedecdbd9d8d6c4050402 0x40041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000040041001000000000000000000000000041000000000000000000000000,ready 0xfdfcfa2b171514131110 0x41001041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040041,ready 0xf1f0eeedecead6070504 0x41001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041040041000000000000000000]
def row45 : List Correlation.Piece := [ready 0x2d1d1c1b1a1918171606 0x40000000000000000000000041041041041000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe9e8d7d4c3c2c0ac01 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000000040001000000000000000000000000041001000000000000000000000000000,ready 0x4544422f2e1918050302 0x41001000000000000000000000000000041000000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xedebead5d4bfbebca803 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000000000000041000000000000000000000000000000041001000000000000000000000000,ready 0xfdfc3d3c3a2926151201 0x1000000000000000000000000040001000000000000000000000000040001000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041,ready 0xf82b171514131211100e 0x40041041041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000]
def row46 : List Correlation.Piece := [ready 0x2f2e1b1a191817160302 0x41000000000000000000000000000041041041000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d7d5d4c0be0301 0x1001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040040000000000000000000000000000041001000000000000000000000000040041000000000000000000000000000,ready 0xfc292617151413121001 0x1000000000000000000000040041041001000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040]
def row47 : List Correlation.Piece := [ready 0x4531302f2e1918171602 0x40000000000000000000000000000041041000000000000000000000000000000041041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d5d4c1bfbeaa01 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000,ready 0x31301d1b1a1918160302 0x41000000000000000000000000000040041041001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d7d4c3c1c0aa03 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041001000000000000000000000000040001000000000000000000000000040041000000000000000000000000000,ready 0xfc272415141312111001 0x1000000000000000000000041041041000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xfc3d2927262417151412 0x40041001000000000000000000040041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040]
def row48 : List Correlation.Piece := [ready 0x311d1c1b1a1918171602 0x40000000000000000000000000000041041041041000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d7d4c3c1c0ac01 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000041001000000000000000000000000040001000000000000000000000000040041000000000000000000000000000,ready 0x4544312f2e1918160302 0x41000000000000000000000000000040041000000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebeae8d5d4c1bfbea803 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000041001000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000,ready 0xfc3d3a29272615141201 0x1000000000000000000000000040041000000000000000000000000041001000000000000000000000000040001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xfc27171514131211100e 0x40041041041001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040]
def row49 : List Correlation.Piece := [ready 0x452f2e1b191817160704 0x40001000000000000000000000041041001000000000000000000000000000041000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfdfaebeae9e8e6d3d2bc 0x40000000000000000000000000000000041000000000000000000000000000040041041000000000000000000000040001,ready 0xebe8d9d7d6d5d4bfbe01 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000000000000000000000000000041041001000000000000000000000040001000000000000000000000000000,ready 0x43422d2c2b2a28191602 0x40000000000000000000000000000040001000000000000000000000040041041000000000000000000000000000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
def row50 : List Correlation.Piece := [ready 0x473331302f2e19181602 0x40000000000000000000000000000040041000000000000000000000000000000041041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xebe9e8d3d2d1d0ceba01 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041041000000000000000000000000000000041001000000000000000000000000000,ready 0xebeae8d5d4c1beadabaa 0x41001000000000000000000000000040001000000000000000000000000000041000000000000000000000000000040041000000000000000000000000000,ready 0x57565443402d2c191716 0x41001000000000000000000000000000041000000000000000000000000000040001000000000000000000000000040041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,ready 0xfc3b2725241514131210 0x40041041000000000000000000000041001000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040,ready 0xf1efeeedecdddcdac605 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000040041000000000000000000000041041001000000000000000000]
def pieces : Array (List Correlation.Piece) := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem pieces_exact : pieces=patterns.map (fun q => q.reps.map (Correlation.piece 127)) := by decide +kernel
def edge (i s : ℕ) := (pieces[i]?).map (Correlation.moves 127 7 lanes 23 s)
theorem edge_exact : edge=(fun i s => (patterns[i]?).map (fun q => Correlation.moves 127 7 lanes 23 s (q.reps.map (Correlation.piece 127)))) := by
  funext i s
  simp [edge,pieces_exact,Option.map_map,Function.comp_def]
theorem lane_small (j : ℕ) : Correlation.digit lanes j≤1 := by
  by_cases h : j<254
  · exact (show ∀ v : Fin 254, Correlation.digit lanes v.val≤1 by decide +kernel) ⟨_,h⟩
  · have lt : lanes<64^j := lt_of_lt_of_le (by decide +kernel : lanes<64^254) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Correlation.digit,Nat.div_eq_of_lt lt]
theorem lane_valid (t : ℕ) (h : t<127) : Correlation.digit lanes (2*t)=1 := (show ∀ v : Fin 127, Correlation.digit lanes (2*v.val)=1 by decide +kernel) ⟨t,h⟩
theorem reps_distinct : patterns.all (fun q => q.reps.all (fun l => decide (l.Nodup ∧ l.length≤10)))=true := by decide +kernel
def start := mark (anchor.map (slot 127 11 0))
theorem start_exact : start = 57115116532286672828649414648357191567692192087322029072307413152059981521607964710223429839765668299268242236308350834988476372262104655036931755421732710645825 := by decide +kernel
theorem registered : patterns.all (registeredOrbit 127 11) = true := by decide +kernel
end Fast10
end PolyiamondLower

namespace PolyiamondLower.Sieve
/-- Earlier entries provide the only results a block may reuse. -/
def validEntry (edge : ℕ → ℕ → Option (List ℕ)) (node : ℕ → ℕ × ℕ)
    (tip : ℕ → Tip) (links : ℕ → List ℕ) (i : ℕ) : Bool :=
  let t := tip i
  (links i).all (· < i) && clipped edge node ((links i).map tip) t.depth t.index t.state

theorem verified_entries {edge node tip links N} (ok : ∀ i<N, validEntry edge node tip links i=true)
    (i : ℕ) (hi : i<N) : Pass edge node (tip i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have step := ok i hi
    simp only [validEntry,Bool.and_eq_true] at step
    obtain ⟨ord,en⟩ := step
    apply close_cuts (cuts:=(links i).map tip) _ _ en
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    have less : j < i := of_decide_eq_true (List.all_eq_true.mp ord _ hj)
    exact ih j less (lt_trans less hi)

def interval (ok : ℕ→Bool) (N first count : ℕ) : Bool :=
  (List.range count).all fun i => if first+i<N then ok (first+i) else true

theorem interval_entry {ok N first count} (h : interval ok N first count=true)
    {i : ℕ} (lo : first ≤ i) (hi : i < first+count) (hn : i<N) : ok i=true := by
  have hmem : i-first∈List.range count := List.mem_range.mpr (by omega)
  have hit := List.all_eq_true.mp h _ hmem
  have he : first+(i-first)=i := by omega
  simpa only [he,if_pos hn] using hit
end PolyiamondLower.Sieve

namespace PolyiamondLower.Fast10
namespace Batch
def descriptors : Array ℕ := #[0x36b6352cac2bab2aaa21a12016960b8b0a008000002748dd000036b635b52cac2bab2a21a1201696150b8b008000002748df002dacac2b21a120a01f9796961595140c8b8b00800000290bab002cac2baaaa22a1a120a0179696150b8b0a0180800000290fb4002cac22a1a12016961595148c8b8b0a8a0901808000002913ae002cac2b22a1a1179696150c8c0b8b0a02820100800000291835007e2cac21a1201897971696150d0c8c0b8b0180800000291b48002cac2b23a2a221a12018179716960c8b8b0a00800000291e41,0x2cac2bab2aaa22a221a12018981716960b8b00800000294871002cac2bab23a2a221a1201999181716960b8b008000002948720035b4b42cac2bab2a22a221a1201716960b8b0080000029487536b5b52dacac2b23a322a221a1201716960b8b008000002b4876002cac2bab22a221a1201998981716960e0b8b008000002948850034acac2bab2aaa2922a221a1201716960b8b008000002948880035acac2bab2a23a2a221a120181716960b8b008000002948890037b6b6352cac2bab2a21a120179716960b8b008000002948d8,0x7e2cac2b22a221a12018979716960c8c0b8b008000002948530076f52cac2b22a221a1201716960c8b8b018100800000294857002cac2bab2a22a221a120a0171696150b8b0180800000294859002cac2b22a221a120179716960c8c0b8b02810080000029485a000036b52cac2bab22a221a1201716960c8b8b0080000027485c0037b62cac2b22a221a120179716960d8c0b8b0080000029485d0041c036b62cac2b22a221a120179716960b8b0080000029485f2cac2b2aa9a922a221a120a01f179716960b8b008000002b4870,0x40c036b52cac2bab22a221a1201716960b8b0080000069483e0041c137b62cac2b22a221a120179716960b8b0080000069483f002cac2b22a221a12017169615950b8b0a8a09008000006948440000002cac2b23a2a221a120179716960b8b0a00800080254845002dacac2b22a221a120a01716961595140b8b0080000029484800002eadad2cac2b22a221a120171696150b8b008000002748492faeae2cac2b23a322a221a120179716960b8b008000002b484a0039b8b82dad2cac2b22a221a1201716960b8b0080000029484c,0x7efe732cac2b22a221a120179716960c8c0b8b008000006b482d00007e2cac2b22a221a120179716960b8b0a8a008000006748300075f52cac2b22a221a120a0171696150b8b018080000069483500002cac2bab22a221a1201716960c8b8b018100800000674839002cac2b22a221a120179716960d8c0b8b02820080000069483a35b52cac2bab2a22a221a120a0171696150b8b008000006b483b0036b62cac2b22a221a120179716960c8c0b8b0080000069483c37b72dacac2b22a221a120189716960d8d0b8b008000006b483d,0x40b6b52cac2bab2a21a120a01f1696150b8b0080000069480c2cac2b23a2a221a1201898179716960c8c0b8b008000006b48202cac2b22a221a120a0171696159514940b8b09008000006b482100002dacac2b22a221a12017169615950b8b0a0080000067482200002eacac2b23a322a221a120179716960b8b0080000067482337acac2bab22a221a120a01f9f171696140b8b008000006b48240038adad2cac2b22a221a120a0171696150b8b008000006948250039aeae2dad2cac2b22a221a1201716960b8b00800000694826,0x2cac2bab2a21a120a01f9f16961514940b8b008000006947ea000035acac2bab2aaa21a120a01f1696150b8b008000006747f80040b5b52cac2bab2a21a120a01f1696150b8b008000006947fa002cac2bab2a21a120a01f1696159514940b8b00800000694800002dad2cac2bab2a21a120a01f169615950b8b008000006948010000752cac2bab2a21a120a01f1696150b8b01808000006748090035acac2bab2a21a120a01f169615950b8b0a0080000069480a0036acac2bab2a21a120a01f1696150c8b8b010080000069480b,0x2cac21a120a01897971696150e8e0d0c0b8b00800000694787002cac2aa9a921a120a01f17971696150c0b8b0080000069478a002cac21a120a017971696150e8d8d0c0b8b0300800000694799002cac29a1a120a01f9f1e17971696150c0b8b0080000069479c002cac2aa1a120a01f1897971696150d0c0b8b0080000069479d34acac2baaaa2922a1a12017971696150c0b8b008000006b47a1002cac23a2a221a11898179716960d0c8c0b8b008000006947ad007e2cac22a221a11898179716960d0c8c0b8b008000006947c2,0x2cac2b21a12017971696150c8c0b8b0281008000006747740036b52cac2bab21a12017971696150c8c0b8b00800000694777000037b62cac22a1a12017971696150d8c0b8b008000006747780041c036b62cac2b21a12017971696150c0b8b0080000069477a2cac21a1201797169615950d8c8c0b8b038302008000006b47812cac21a12017971696150e8d8d0c0b8b048403008000006b47822cac21a1201f9e9e179716961595140c8c0b8b008000006b4785002cac21a120a01f9f17971696150d8d0c0b8b00800000694786,0x2cac23a2a221a12017971696150c0b8b0a00800000a7475e00002dacac21a120a0179716961595140c0b8b00800000a74761002eadad2cac22a221a12017971696150c0b8b00800000a94762007efe7d2cac21a12017971696150c0b8b0a8a00800000a9476b0000007e2cac21a1201897971696150c8c0b8b0080008065476c0075f56bea2cac21a12017971696150c0b8b018080000069476e0076f52cac21a12017971696150c8c0b8b01810080000069477100002cac2baa21a120a017971696150c0b8b0180800000674773,0x2cac2aaa21a120a01f1797169615950c0b8b0a00800000ab4751002cac2bab21a12017971696150c8c0b8b018100800000a9475200002cac22a1a12017971696150d8c0b8b028200800000a747530035b52cac2baa21a120a017971696150c0b8b00800000a94754000036b62cac2b21a12017971696150c8c0b8b00800000a7475540c036b52cac2bab21a12017971696150c0b8b00800000ab47570041c137b62cac22a1a12017971696150c0b8b00800000a94758002cac22a1a1201797169615950c0b8b0a8a0900800000a9475d,0x2dacac22a221a1201797169615950c0b8b0a00800000a9473b002eacac23a322a221a12017971696150c0b8b00800000a9473c000038adad2cac21a120a017971696150c0b8b00800000a7473f00007efe732cac21a12017971696150c8c0b8b00800000a747467d2cac21a1201797169615950c0b8b0a8a098900800000ab474800007e2cac22a1a12017971696150c0b8b0a8a00800000a74749000075f52cac21a120a017971696150c0b8b0180800000a7474f0076f62cac21a12017971696150c8c0b8b028100800000a94750,0x2cac22a221a120a01f16961595140b8b0a8a00800000a94719002cac2bab21a120a01f1696159514940b8b0a00800000a9471a00002dad2cac21a120a01f16961595140b8b0a00800000a7471b0075f46a2cac21a120a01f16961595140b8b0a00800000a9472100752cac2ba1a120a01f16961595140b8b0a0180800000a947230035acac2baa21a120a01f16961595140b8b0a00800000a9472400002cac23a1a120189817971696150c8c0b8b00800000a74739002cac21a120a017971696159514940c0b8b0900800000a9473a,0x772cac21a1169615950c8c0b8b0a0382820100800000a946c9002cac22a1a1179716960d8d0c8c0b8b02820100800000a946d5007e2cac21a118979716960d8d0c8c0b8b020100800000a946de002cac21a120a01f1696159514940b8b0a098900800000a9470300002cac21a120a01f9f1696159514940b8b0a00800000a7470600742cac2aa1a120a01f9f16961595140b8b0a00800000a947100035acac2aaa21a120a01f16961595140b8b0a00800000a94713002cac21a120a01f16961595140b8b0a8a098900800000a94718,0x37b62cac22a1a117971696150d8c8c0b8b0a0100800000ab46982cac21a11696151493930c8c0b8b0a8a09018100800000ab469d002cac21a11696159514940c8c0b8b0a02820100800000a9469e002cac21a1169615950d8c8c0b8b0a0383020100800000a9469f002cac21a11f9e9e16961595140c8c0b8b0a0100800000a946a2002cac21a11e969615951494130c8c0b8b0a0100800000a946b5002cac21a11f96961595140d8c8c0b8b0a020100800000a946b62cac21a120979696150e8d8d0c8c0b8b0a030100800000ab46b7,0x7efe7d2cac21a1179696150c8c0b8b0a8a0100800000e9468900007e2cac21a11897971696150c8c0b8b0a0100800000e7468a0075f56bea2cac21a11696150c8c0b8b0a018100800000e9468e0075f42cac21a1209f169615950c8c0b8b0a0100800000e94690000076f52cac21a1201696150c8c0b8b0a018100800000e74691002cac2baa21a120a01696150c8c0b8b0a018100800000e946940000002cac2b21a1179696150c8c0b8b0a028100800080a546950036b52cac2bab21a1201696150c8c0b8b0a0100800000a94697,0x35b52cac2baa21a120a01696150c8c0b8b0a0100800000eb4674000036b62cac2b21a1179696150c8c0b8b0a0100800000e7467500002cac22a1a1169615950c8c0b8b0a8a090100800000e7467c002cac23a2a221a117971696150c8c0b8b0a0100800000e9467d002dacac21a120a016961595140c8c0b8b0a0100800000e9467f002eadad2cac22a221a11696150c8c0b8b0a0100800000e94680007efe73f3722cac21a11696150c8c0b8b0a0100800000e946860074f4732cac21a11696150d8c8c0b8b0a018100800000e94687,0x7e2cac22a1a117971696150c8c0b8b0a8a0100800000e946670075f46aea2cac21a1169615950c8c0b8b0a0100800000e9466c0076f56beb2cac21a11696150c8c0b8b0a018100800000e9466d0075f52cac21a120a01696150c8c0b8b0a018100800000e9466f000076f62cac21a1179696150c8c0b8b0a028100800000e74670002cac2aaa21a1209f169615950c8c0b8b0a0100800000e9467100002cac2bab21a1201696150c8c0b8b0a018100800000e746722cac22a1a117971696150d8c8c0b8b0a02820100800000eb4673,0x7efe2cac21a1179716961595140b8b0a8a0900800000e9463d002cac23a1a1189817971696150c8c0b8b0a0100800000e946572cac21a120a01696159514940c8c0b8b0a090100800000eb465900002dacac22a221a1169615950c8c0b8b0a0100800000e7465a0038adad2cac21a120a01696150c8c0b8b0a0100800000e9465d00007efe732cac21a1179696150c8c0b8b0a0100800000e7466400742cac21a1189696150d8d0c8c0b8b0a018100800000e94665007d2cac21a1169615950c8c0b8b0a8a09890100800000e94666,0x7e7675742cac21a11696148b8b0a8a0902818100800000eb45e80076752cac2b21a11796960c8c0b8b0282018100800000e9460300007e2cac21a11696159514940b8b0a8a098900800000e7461e007e7dfd2cac21a116961595140b8b0a8a098900800000e94627007e2cac21a120a016961595140b8b0a8a098900800000e9463400007e2cac22a221a116961595140b8b0a8a0900800000e7463500007e2dad2cac21a116961595140b8b0a8a0900800000e74637007efe7dfd2cac21a116961595140b8b0a8a0900800000e9463c,0x7efe7d75742cac21a11796960b8b0a8a018100800000e945c57e75742cac21a118979716960c8c0b8b0a018100800000eb45c6007e75f5746bea2cac21a11696150b8b0a018100800000e945cb7e75f5742cac21a1209f169615950b8b0a018100800000eb45cc00007e76f5742cac21a12016960c8b8b0a018100800000e745cd7e75742cac2b21a11796960c8c0b8b0a02818100800000eb45d07e75742cac21a116961493930b8b0a8a09018100800000eb45d77e76f675742cac21a116960b8b0a8a0989018100800000eb45dd,0x762cac21a1169615948c8b8b0a8a0902818100800000e9453100772cac21a11696158c8b8b0a8a038282018100800000e945327efe7574732cac21a11796960c8c0b8b0a018100800000eb45a3007e75742cac22a1a1179716960b8b0a8a018100800000e945a77e75f5746aea2cac21a1169615950b8b0a018100800000eb45ac007e76f5746beb2cac21a116960c8b8b0a018100800000e945ad007e75f5742cac21a120a01696150b8b0a018100800000e945af007e75742cac2bab21a12016960c8b8b0a018100800000e945b2,0x2cac2b21a1179696158c8c0b8b0a8a02818100800000e944ff0036b52cac2bab21a1201696158c8b8b0a8a0180800000e94501002cac21a11696159493930c8b8b0a8a09018100800000e94506002cac21a116961594940c8b8b0a8a0282018100800000e945072cac21a1169615950d8c8c0b8b0a8a0383020180800000eb45087e76f6752cac21a11696158c8b8b0a8a09890180800000eb451a0077f7762cac21a11696158c8b8b0a8a02818100800000e9451b002cac21a11e9696159494130c8b8b0a8a018100800000e9451e,0x7efe73f3722cac21a11696158c8b8b0a8a0180800000e944f074f4732cac21a11696158d8c8c0b8b0a8a018100800000eb44f100007efe7d2cac21a1179696158c8b8b0a8a0180800000e744f3007e2cac21a11897971696158c8c0b8b0a8a0180800000e944f40075f56bea2cac21a1169615950c8b8b0a8a0180800000e944f90075f42cac21a1209f169615950c8b8b0a8a0180800000e944fb000076f52cac21a1201696158c8b8b0a8a018100800000e744fc002cac2baa21a120a0169615950c8b8b0a8a0180800000e944fe,0x75f52cac21a120a0169615950c8b8b0a8a01808000012944d876f62cac21a1179696158c8c0b8b0a8a028181008000012b44d9002cac2aaa21a1209f169615950c8b8b0a8a01808000012944da00002cac2bab21a1201696158c8b8b0a8a0181008000012744db0036b62cac2b21a1179696158c8c0b8b0a8a01808000012944df0000002cac22a1a1169615950c8b8b0a8a090180800080e544e6002cac23a2a221a117971696158c8b8b0a8a0180800000e944e7002dacac21a120a016961595140c8b8b0a8a0180800000e944e9,0x7efe7dfd722cac21a11696158c8b8b0a8a01808000012944cd007efe732cac21a1179696158c8c0b8b0a8a01808000012944ce742cac21a1189696158d8d0c8c0b8b0a8a0181008000012b44cf00007d2cac21a1169615950c8b8b0a8a098901808000012744d000007e2cac22a1a117971696158c8b8b0a8a01808000012744d10075f46aea2cac21a1169615950c8b8b0a8a01808000012944d50076f56beb2cac21a11696158c8b8b0a8a0181008000012944d67e74f42cac21a11f9f169615940c8b8b0a8a01808000012b44d7,0x37b6b5adacac2bab2a23a2a221a11816960b8b008000012b4381000076f675f52cac21a11796960c8b8b02818100800001274479000076f5f52cac22a1a116960c8b8b028201810080000127447b0076f5f5742cac21a1169615950c8b8b028181008000012944872cac23a1a1189817971696158c8c0b8b0a8a01808000012b44c12cac21a120a01696159514940c8b8b0a8a0901808000012b44c200002dacac22a221a1169615950c8b8b0a8a01808000012744c338adad2cac21a120a0169615950c8b8b0a8a01808000012b44c6,0x37b6adacac2bab22a1a120a016961595140b8b008000012b435a0037b6aeadad2cac2bab22a221a11696150b8b0080000129435b37b6adacac2bab2a22a1a120a01696150b8b01808000012b4369000037b6b52dacac2bab22a1a12016960c8b8b0080000127436c37b6b62dacac2bab22a1a1179716960d8c0b8b008000012b436d0041c037b6b62dacac2bab22a1a11796960b8b0080000129436e37b6adacac2bab23a2a221a119991816960b8b008000012b437637b6b5b52dacac2bab23a322a221a116960b8b008000012b437a,0x7efe2dacac23a2a221a118979716960b8b008000012742e80036b5acac2bab2aaa21a120a01696150b8b01808000012943220037b6adacac2bab22a221a1169615950b8b0a0080000129433738b7b6adad2cac2bab22a1a120a01696150b8b008000012b433b0037b6adacac2bab22a1a12016960c8b8b01810080000129434c0037b6b62dacac2bab22a1a11796960c8c0b8b0080000129434f0040c037b6b52dacac2bab22a1a12016960b8b0080000129435141c137b6b62dacac2bab22a1a1179716960b8b008000012b4352,0x2cac2ba2a1a120a0199898179716960e0b8b008000012942b90034acac2baaaa2922a1a120a0179716960b8b008000012942bc00002dacac23a322a221a11898179716960b8b008000012742cb002eae2dacac23a322a221a118979716960b8b008000012942ce00002dacac23a2a221a118979716960b8b0a8a008000012742e0002dacac23a322a221a118979716960c8c0b8b008000012942e1002dad2cac23a2a221a1189797169615950b8b008000012942e2002eae2dad2cac23a2a221a118979716960b8b008000012942e3,0x37b62cac2ba2a1a120a0179716960d8c0b8b008000012942930041c036b62cac2bab22a1a120a01796960b8b00800001294295002cac2ba2a1a120a018979716960e8e0d0b8b008000012942a1002cac2baaa9a922a1a120a01f179716960b8b008000012942a4002cac2baaaa22a1a120a01898179716960b8b008000012942a52cac2bab23a2a221a120a01999181796960b8b008000012b42a62cac2ba9a2a1a120a01f9f1e179696150c0b8b008000012b42b7002cac2baaa2a1a120a01f18979716960d0b8b008000012942b8,0x39b8b82dad2cac2ba2a1a120a01796960b8b00800001694280007efe7d2cac2ba2a1a120a01796960b8b0a8a00800001694286007e2cac2ba2a1a120a018979716960c8c0b8b0080000169428775f42cac2ba2a1a120a01f17969615950b8b0a008000016b428b0076f52cac2ba2a1a120a01796960c8b8b01810080000169428c0000002cac2baa22a1a120a0179696150b8b018080008125428e002cac2bab22a1a120a01796960c8c0b8b02810080000129428f000036b52cac2bab22a1a120a01796960c8b8b00800001274292,0x36b62cac2bab22a1a120a01796960c8c0b8b0080000169426f0040c036b52cac2bab22a1a120a01796960b8b008000016942710041c137b62cac2ba2a1a120a0179716960b8b00800001694272002cac2ba2a1a120a017969615950b8b0a8a090080000169427800002cac2ba3a2a221a120a0179716960b8b0a0080000167427900002dacac2ba2a1a120a01796961595140b8b0080000167427c002eadad2cac2ba2a221a120a0179696150b8b0080000169427d0038b7b72cac2bab22a1a120a01f1796960b8b0080000169427f,0x7efe732cac2ba2a1a120a01796960c8c0b8b0080000169426100007e2cac2ba2a1a120a0179716960b8b0a8a00800001674264000075f52cac2ba2a1a120a0179696150b8b018080000167426976f62cac2ba2a1a120a01796960c8c0b8b0281008000016b426a2cac2baaaa22a1a120a01f17969615950b8b0a008000016b426b00002cac2bab22a1a120a01796960c8b8b01810080000167426c002cac2ba2a1a120a0179716960d8c0b8b02820080000169426d000035b52cac2baa22a1a120a0179696150b8b0080000167426e,0x2cac2baaaa21a120a01f9f169615950b8b0a00800001694234002dacac2baaa1a120a01f9f16961595140b8b0080000169423c2cac2ba3a2a1a120a01898179716960c8c0b8b008000016b4254002cac2ba2a1a120a0179696159514940b8b0900800001694256002dacac2ba2a221a120a017969615950b8b0a00800001694257002eacac2ba3a322a221a120a0179716960b8b008000016942580037acac2bab22a1a120a01f9f179696140b8b00800001694259000038adad2cac2ba2a1a120a0179696150b8b0080000167425a,0x37acac22a1a118979716960d8d0c8c0b8b02008000016941f8002cac22a1a11898179716960d8c8c0b8b0181008000016941fc002cac22a221a118979716960d8c8c0b8b0a8a008000016941fd002cac23a322a221a118979716960d8c8c0b8b008000016941fe00007efe2cac22a1a118979716960d8c8c0b8b0080000167420400762cac22a1a118979716960d8c8c0b8b0281008000016942090036acac2b22a1a118979716960d8c8c0b8b010080000169420a37adacac22a221a118979716960d8c8c0b8b02008000016b420b,0x2cac2aa9a921a120a01f1797169615950c8b8b008000016b41c3002cac21a1209f9796961595140d8c8c0b8b02008000016941d1002cac21a12097969615950e8d8d0c8c0b8b03008000016941d2002cac29a1a1209f9f1e17969615950c8c0b8b008000016941d5772cac21a12097969615950c8b8b0a03828201008000016b41e400002cac22a1a11898179716960d8d0c8c0b8b008000016741e6002cac23a322a1a11898179716960d8c8c0b8b008000016941e900762cac22a1a118979716960d8c8c0b8b0282008000016941f5,0x2cac2b21a12097969615950c8c0b8b0281008000016741b00036b52cac2bab21a120a017969615950c8b8b008000016941b20041c036b62cac2b21a12097969615950c8b8b008000016941b5002cac21a12097969615950d8c8c0b8b038302008000016941ba002cac21a1209f9e9e1796961595140c8c0b8b008000016941bd002cac21a1209f9f17969615950d8d0c8c0b8b008000016941be2cac21a120a0189797169615950e8e0d0c8b8b008000016b41bf2cac29a8a821a1209f9f1e17969615950c8b8b008000016b41c2,0x2dacac21a120a01796961595140c8b8b0080008165419a002eadad2cac22a221a12097969615950c8b8b0080000169419b007efe7d2cac21a12097969615950c8b8b0a8a008000016941a400007e2cac21a120989797169615950c8c0b8b008000016741a50075f56bea2cac21a12097969615950c8b8b01808000016941a9000075f42cac21a1209f17969615950c8b8b0a008000016741ab0076f52cac21a120a017969615950c8b8b0181008000016941ac00002cac2baa21a120a017969615950c8b8b01808000016741af,0x76f62cac21a12097969615950c8c0b8b028100800001a9418900002cac2aaa21a1209f17969615950c8b8b0a00800001a7418a002cac2bab21a120a017969615950c8b8b018100800001a9418b2cac22a1a1209797169615950d8c8c0b8b028200800001ab418c0035b52cac2baa21a120a017969615950c8b8b00800001a9418d000036b62cac2b21a12097969615950c8c0b8b00800001a7418e00002cac22a1a12097969615950c8b8b0a8a0900800001a74196002cac23a2a221a1209797169615950c8b8b0a00800001a94197,0x2eacac23a322a221a1209797169615950c8b8b00800001ab4175000038adad2cac21a120a017969615950c8b8b00800001a7417700007efe732cac21a12097969615950c8c0b8b00800001a7417e007d2cac21a12097969615950c8b8b0a8a098900800001a94181007e2cac22a1a1209797169615950c8b8b0a8a00800001a941820075f46aea2cac21a12097969615950c8b8b0a00800001a9418576f56beb2cac21a12097969615950c8b8b018100800001ab4186000075f52cac21a120a017969615950c8b8b0180800001a74188,0x752cac2ba1a1201796960d8c8c0b8b02818100800001a9412400762cac22a1a1179716960d8c8c0b8b02818100800001a94125000036acac2b21a11796960d8c8c0b8b02818100800001a74126002cac21a120a01f9696159514940b8b0a8a0900800001a9414a002dacac21a120a01f9696159514940b8b0a8a00800001a9415c002cac23a1a12098981797169615950c8c0b8b00800001a9417200002cac21a120a0179696159514940c8b8b0900800001a7417300002dacac22a221a12097969615950c8b8b0a00800001a74174,0x7dfd7c73f372f27168672cac21a116960b8b00800001a980fd007efe7d74f473f37269682cac21a116960b8b00800001a980fe002cac21a118981796960d8d0c8c0b8b02818100800001a940ff0076f66b2cac21a11796960d8c8c0b8b02818100800001a9410d0000762cac21a11796960d8c8c0b8b0282018100800001a7410f002cac21a11898179716960d8c8c0b8b02818100800001a94116007efe2cac21a1179716960d8c8c0b8b02818100800001a9411f0076f56b2cac21a11796960d8c8c0b8b02818100800001a94123,0x41c14037b736b6352cac2b21a116960b8b00800001a780c1000042c24138b837b7362d2cac21a116960b8b00800001a780c20043c34239b938b8372e2d2cac21a116960b8b00800001a980c3004bcb4a41c140c03f36352cac21a116960b8b00800001a980cb004ccc4b42c241c14037362cac21a116960b8b00800001a980cc0074f4736aea69e9685f5e2cac21a116960b8b00800001a980f40075f5746beb6aea69605f2cac21a116960b8b00800001a980f50076f6756cec6beb6a61602cac21a116960b8b00800001a980f6,0x34b4332cac2aaa29a92821a11f1e16960b8b008000026980b40035b5342cac2bab2aaa2921a1201f16960b8b008000026980b50000000036b6352cac2bab2a21a12016960b8b00800181a380b60000000037b7362dad2cac2b2221a116960b8b00800001a380b7000038b8372eae2dad2cac232221a116960b8b00800001a780b80039b9382faf2eae2d2cac242321a116960b8b00800001a980b9003fbf3e35b534b4332cac2a2921a116960b8b00800001a980bf0040c03f36b635b5342cac2b2a21a116960b8b00800001a980c0,0x2cac22a221a11898179716960d0c0b8b0080010e2580a2002cac23a32221a1199918981716960e0d0b8b0080000e2980a3002cac29a92821a11f9f1e9e1d169614130b8b0080000e2980a9002cac2aaa2921a120a01f9f1e169615140b8b0080000e2980aa000000002cac2bab2a21a120a01f1696150b8b0080048be380ab0000000000002cac2b22a221a1201716960b8b008013025f80ac0000002dad2cac23a322a221a1181716960b8b008000026580ad002eae2d2cac24a423a32221a1191816960b8b008000026980ae,0x7e2cac21a116961595140b8b0a8a09008003a5e380950000000000002cac21a11696150c8c0b8b0a010080141bdf80960000002cac21a1179716960d8d0c8c0b8b02010080011b658097002cac21a118981716960e8e0d8d0c0b8b03020080001b698098002cac21a11e9e1d169614941393120b8b09080080001b69809e002cac21a11f9f1e169615951494130b8b0a090080001b69809f000000002cac21a120a01f16961595140b8b0a00800598a380a00000000000002cac21a12017971696150c0b8b0080140e9f80a1,0x76f675f5746b6a2cac21a116960b8b01810080002ba780810077f776f6756c6b2cac21a116960b8b0282010080002ba98082007efe7dfd7c73722cac21a116960b8b0989080080002ba980890000007efe7d74732cac21a116960b8b0a8a090080002ba5808a00000000007e75742cac21a116960b8b0a0181008007a7e1808b00000076752cac21a116960c8c0b8b02820181008000a7a5808c0077762cac21a116960d8d0c0b8b038302820100800027a9808d007e7d2cac21a116961494130b8b0a8a09890800800027a98094,0x7efe75f4f42cac21a116960b8b0a8180800035e380740000000076f5f52cac21a116960c8b8b028181008001b52380750077f6f62cac21a116960d8c8b8b0382820181008000352980760078f7f72cac21a116960e8d8b8b048383028200800035298077007efdfd2cac21a1169614938b8b0a898908880080003529807d0000007efe2cac21a1169615948b8b0a8a09890080003525807e0000000000002cac21a11696158c8b8b0a8a018080132b9f807f0000007e75f574f4736a692cac21a116960b8b0080002ba58080,0x76f5ecebeb6aea61e0e02cac21a116960b8b00800035e98060007efdf4f3f372f269e8e82cac21a116960b8b00800035e9806800007ef5f4f473f36ae9e92cac21a116960b8b00800035e78069000076f5f574f46beaea2cac21a116960b8b0180800035e7806a0077f6f675f56cebeb2cac21a116960b8b028180800035e9806b0078f7f776f66decec2cac21a116960b8b038280800035e9806c007efdfd7cfc73f2f22cac21a116960b8b098880800035e9807200007efe7dfd74f3f32cac21a116960b8b0a8980800035e78073,0x5cdbd2d1d150d047c6c62cac21a116960b8b00800035e98046005ddcd3d2d251d148c7c72cac21a116960b8b00800035e98047005eddd4d3d352d249c8c82cac21a116960b8b00800035e98048005fded5d4d453d34ac9c92cac21a116960b8b00800035e980490060dfd6d5d554d44bcaca2cac21a116960b8b00800035e9804a0061e0d7d6d655d54ccbcb2cac21a116960b8b00800035e9804b0062e1d8d7d756d64dcccc2cac21a116960b8b00800035e9804c0075f4ebeaea69e960dfdf2cac21a116960b8b00800035e9805f,0x54d3cac9c948c83fbebe2cac21a116960b8b00800035e9803e0055d4cbcaca49c940bfbf2cac21a116960b8b00800035e9803f0056d5cccbcb4aca41c0c02cac21a116960b8b00800035e980400057d6cdcccc4bcb42c1c12cac21a116960b8b00800035e980410058d7cecdcd4ccc43c2c22cac21a116960b8b00800035e980420059d8cfcece4dcd44c3c32cac21a116960b8b00800035e98043005ad9d0cfcf4ece45c4c42cac21a116960b8b00800035e98044005bdad1d0d04fcf46c5c52cac21a116960b8b00800035e98045,0x4ccbc2c1c140c037b6b62cac21a116960b8b00800035e98036004dccc3c2c241c138b7b72cac21a116960b8b00800035e98037004ecdc4c3c342c239b8b82cac21a116960b8b00800035e98038004fcec5c4c443c33ab9b92cac21a116960b8b00800035e980390050cfc6c5c544c43bbaba2cac21a116960b8b00800035e9803a0051d0c7c6c645c53cbbbb2cac21a116960b8b00800035e9803b0052d1c8c7c746c63dbcbc2cac21a116960b8b00800035e9803c0053d2c9c8c847c73ebdbd2cac21a116960b8b00800035e9803d,0x44c3bab9b938b82faeae2cac21a116960b8b00800035e9802e0045c4bbbaba39b930afaf2cac21a116960b8b00800035e9802f0046c5bcbbbb3aba31b0b02cac21a116960b8b00800035e980300047c6bdbcbc3bbb32b1b12cac21a116960b8b00800035e980310048c7bebdbd3cbc33b2b22cac21a116960b8b00800035e980320049c8bfbebe3dbd34b3b32cac21a116960b8b00800035e98033004ac9c0bfbf3ebe35b4b42cac21a116960b8b00800035e98034004bcac1c0c03fbf36b5b52cac21a116960b8b00800035e98035,0x3cbbb2b1b130b02cac27a6a621a116960b8b00800035e98026003dbcb3b2b231b12cac28a7a721a116960b8b00800035e98027003ebdb4b3b332b22cac29a8a821a116960b8b00800035e98028003fbeb5b4b433b32cac2aa9a921a116960b8b00800035e980290040bfb6b5b534b42cac2baaaa21a116960b8b00800035e9802a000041c0b7b6b635b52cac2bab21a116960b8b00800035e7802b00000042c1b8b7b736b62dacac21a116960b8b00800035e5802c0043c2b9b8b837b72eadad2cac21a116960b8b00800035e9802d,0x34b3acac2aa9a928a821a11f9e9e16960b8b00800039e9801e0035b4acac2baaaa29a921a1209f9f16960b8b00800039e9801f00000036b5acac2bab2aaa21a120a016960b8b008000b9a58020000000000037b6adacac2bab22a1a116960b8b008007b5e1802100000038b7aeadad2cac23a2a221a116960b8b00800035e580220039b8afaeae2dad2cac24a3a321a116960b8b00800035e98023003ab9b0afaf2eae2cac25a4a421a116960b8b00800035e98024003bbab1b0b02faf2cac26a5a521a116960b8b00800035e98025,0x2cac2ba2a1a120a01796960b8b0080143b9f8016000000002dacac23a2a221a118979716960b8b008003b9e38017002eadacac24a3a322a221a119989816960b8b00800039e98018002faeacac25a4a423a321a11a999916960b8b00800039e980190030afacac26a5a524a421a11b9a9a16960b8b00800039e9801a0031b0acac27a6a625a521a11c9b9b16960b8b00800039e9801b0032b1acac28a7a726a621a11d9c9c16960b8b00800039e9801c0033b2acac29a8a827a721a11e9d9d16960b8b00800039e9801d,0x2cac24a3a1a11a9999189816960f8e8e0b8b0080004629800e002cac25a4a1a11b9a9a19991696108f8f0b8b0080004629800f002cac26a5a1a11c9b9b1a9a16961190900b8b00800046298010002cac27a6a1a11d9c9c1b9b16961291910b8b00800046298011002cac28a7a1a11e9d9d1c9c16961392920b8b00800046298012002cac29a8a1a11f9e9e1d9d16961493930b8b00800046298013002cac2aa9a1a1209f9f1e9e16961594940b8b008000462980140000002cac2baaa1a120a01f9f169615950b8b00800145a58015,0x2cac21a11c9b969612919110900b8b07868600800053698006002cac21a11d9c969613929211910b8b08878700800053698007002cac21a11e9d969614939312920b8b09888800800053698008002cac21a11f9e969615949413930b8b0a8989008000536980090000002cac21a1209f9696159514940b8b0a8a00800152e5800a0000000000002cac21a12097969615950c8b8b00801448df800b000000002cac22a1a118979716960d8c8c0b8b008005c623800c002cac23a2a1a1199898179716960e8d8d0b8b0080004629800d,0x2cac21a116960b8b008043d595c000000000002cac21a11796960d8c8c0b8b028181008004d3638001002cac21a1189796960e8d8d0c8c0b8b03828200800053698002002cac21a1199896960f8e8e0d8d0b8b04838300800053698003002cac21a11a999696108f8f0e8e0b8b05848400800053698004002cac21a11b9a96961190900f8f0b8b06858500800053698005]
def references : Array ℕ := #[0xc064341b0e0743c1f100844423120944c27140a4542b160b45c06038200a04018080200,0x2e174bc5f301847039178c06232198d06a361b824140b060341c0f0804424130a0542c17,0x1e0f47c3f201048443221148c4724124944b261349c4f28144a4532a154ac572c164b45b,0x4321d10894522d188d4723d20914924d28954b1b4dc6231990ca66339a0d26a359b0743b,0x56a792e984ca69369c4e9bce071391cce8753b1dcf0793d1ecf87d3f1fd00814120d0885,0x6130d88c56331d90c96532d98cd6733da0d16934d3ea050a8946a452a994ea854aa956ac,0x6eb79bee070b89c6e472b51aad6572bd60b1592cd68b55b2dd70b95d2ed78bd5f2fd80c1,0x824160d0784426150b864361d0f8844625138a455cee874ba9d6ec76b99aed86cb69b6dc,0x8dc723b1e8fc8243228b45ddcef783c5e4f37a3d5ecf77c3e5f4fb7e3f5fcff804060503,0x974be6131994ce69359b4de71399d4ee793d9f4fe8141a150e8945a351e9149a5462331a,0xe9f53abd6ebf63b3daedf729b4ea7d42a352a9d52ab4ba648e49259349e5129954ae592d,0xd9ed36bb6dbee373baddef37bbedff0383c2e1f138bc6e3f2393cae5f339bcee7f43a3d2,0xc9e532b96cbe63339acde733b9ecfe8343a2d1e934ba6d3ea353aad5eb35baed7ec363b2,0xb9dd2eb76bbde2f37abddf2fb7ebfe030382c1e130b86c3e23138ac5e331b8ec7e432392,0x156abd62b35aadd72bb5eafd82c362b1d92cb66b3da2d36ab5db2db6eb7dc2e372]
def descriptor (i : ℕ) := (descriptors[i/8]! >>> (208*(i%8))) % (2^208)
def ref (j : ℕ) := (references[j/32]! >>> (9*(j%32))) % 512
def tip (i : ℕ) : Tip :=
  let w := descriptor i
  ⟨(w >>> 14)%8,w%16384,mark (packedSlots ((w >>> 17)%32) (w >>> 39))⟩
def links (i : ℕ) : List ℕ :=
  let w := descriptor i
  let start := (w >>> 22)%512
  (List.range ((w >>> 31)%256)).map fun j => ref (start+j)
def test := Sieve.validEntry edge node tip links
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice0 : Sieve.interval test 478 (16*0) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice1 : Sieve.interval test 478 (16*1) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice2 : Sieve.interval test 478 (16*2) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice3 : Sieve.interval test 478 (16*3) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice4 : Sieve.interval test 478 (16*4) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice5 : Sieve.interval test 478 (16*5) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice6 : Sieve.interval test 478 (16*6) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice7 : Sieve.interval test 478 (16*7) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice8 : Sieve.interval test 478 (16*8) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice9 : Sieve.interval test 478 (16*9) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice10 : Sieve.interval test 478 (16*10) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice11 : Sieve.interval test 478 (16*11) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice12 : Sieve.interval test 478 (16*12) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice13 : Sieve.interval test 478 (16*13) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice14 : Sieve.interval test 478 (16*14) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice15 : Sieve.interval test 478 (16*15) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice16 : Sieve.interval test 478 (16*16) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice17 : Sieve.interval test 478 (16*17) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice18 : Sieve.interval test 478 (16*18) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice19 : Sieve.interval test 478 (16*19) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice20 : Sieve.interval test 478 (16*20) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice21 : Sieve.interval test 478 (16*21) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice22 : Sieve.interval test 478 (16*22) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice23 : Sieve.interval test 478 (16*23) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice24 : Sieve.interval test 478 (16*24) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice25 : Sieve.interval test 478 (16*25) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice26 : Sieve.interval test 478 (16*26) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice27 : Sieve.interval test 478 (16*27) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice28 : Sieve.interval test 478 (16*28) 16=true := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem slice29 : Sieve.interval test 478 (16*29) 16=true := by decide +kernel
theorem entry_ok (i : ℕ) (hi : i<478) : test i=true := by
  have blocks (b : ℕ) (hb : b<30) : Sieve.interval test 478 (16*b) 16=true := by
    interval_cases b
    · exact slice0
    · exact slice1
    · exact slice2
    · exact slice3
    · exact slice4
    · exact slice5
    · exact slice6
    · exact slice7
    · exact slice8
    · exact slice9
    · exact slice10
    · exact slice11
    · exact slice12
    · exact slice13
    · exact slice14
    · exact slice15
    · exact slice16
    · exact slice17
    · exact slice18
    · exact slice19
    · exact slice20
    · exact slice21
    · exact slice22
    · exact slice23
    · exact slice24
    · exact slice25
    · exact slice26
    · exact slice27
    · exact slice28
    · exact slice29
  exact Sieve.interval_entry (blocks (i/16) (by omega)) (by omega) (by omega) hi
theorem root : Sieve.Pass edge node (tip 477) := Sieve.verified_entries entry_ok _ (by decide)
end Batch
end PolyiamondLower.Fast10

namespace PolyiamondLower
open A392363Cube OMA.S_oeis_a392363

theorem bound10 (S : Finset Plane) (c : Cover S 10) : 23<S.card := by
  apply Correlation.lower_bound (M:=127) (skew:=11) (by decide) 7 Fast10.lanes (by decide) Fast10.lane_small Fast10.lane_valid Fast10.anchor (by decide +kernel)
    Fast10.patterns (by decide +kernel) Fast10.registered Fast10.reps_distinct Fast10.node 7 _ S c
  have he : Fast10.Batch.tip 477=⟨7,0,Fast10.start⟩ := by decide +kernel
  have h := Fast10.Batch.root
  change Sieve.check Fast10.edge Fast10.node (Fast10.Batch.tip 477).depth (Fast10.Batch.tip 477).index (Fast10.Batch.tip 477).state=true at h
  rw [he,Fast10.edge_exact] at h
  exact h

theorem finite_minima : OMA.R_oeis_a392363_R1.H3 := by
  intro n hn ht h
  rcases h with small|rfl
  · exact first_eight n hn small
  · obtain ⟨S,hs,hc,hu⟩ := upperWitness 10 (by decide) (by decide)
    apply minimum_from_witnesses S hs hc hu
    exact fun T c => bound10 T c

end PolyiamondLower

theorem OMA.solution : OMA.R_oeis_a392363_R1.H3 := PolyiamondLower.finite_minima
