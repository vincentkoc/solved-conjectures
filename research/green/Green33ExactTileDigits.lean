import Green33WindowPrefixDigits

/-! First digit blocks in an exact factorization of an initial integer interval.
This is the finite form of the initial digit argument in de Bruijn's theorem
on additive systems, presented in Nathanson, Lemma 7 (arXiv:1301.6208). -/
namespace Green33ExactInterval
open Set

/-- A unique two-factor tiling of the interval of natural numbers below L. -/
def Tiles (X Y : Set ℕ) (L : ℕ) : Prop :=
  (∀ x∈X, ∀ y∈Y, x+y<L) ∧
  (∀ n<L, ∃ x∈X, ∃ y∈Y, x+y=n) ∧
  ∀ x∈X, ∀ y∈Y, ∀ u∈X, ∀ v∈Y, x+y=u+v → y=v

/-- Until the first nonmultiple in Y, membership of X is constant on each
block, up to the cutoff. This includes a truncated last block. -/
theorem constant_before {X Y : Set ℕ} {L g D : ℕ} (tile : Tiles X Y L) (y0 : 0∈Y)
    (mult : ∀ y∈Y, y<D → g∣y) (k r : ℕ) (small : r<g) (room : k*g+r<L) (cut : k*g+r<D) :
    k*g∈X ↔ k*g+r∈X := by
  exact Green33WindowTiles.constant_before ⟨tile.2.1,tile.2.2⟩ y0 mult k r small room cut

/-- The other factor uses only multiples of the first positive digit g once
the initial block [0,g) occurs in X. -/
theorem other_multiples {X Y : Set ℕ} {L g : ℕ} (tile : Tiles X Y L)
    (x0 : 0∈X) (y0 : 0∈Y) (gp : 0<g) (yg : g∈Y) (initial : ∀ i<g,i∈X) :
    ∀ y∈Y, g∣y := by
  intro y hy
  exact Green33WindowTiles.multiples_before ⟨tile.2.1,tile.2.2⟩ x0 y0 gp yg initial y hy
    (by simpa using tile.1 0 x0 y hy)

/-- The point is incident to a pair of consecutive labels of this factor. -/
def adjacent (X : Set ℕ) (x : ℕ) : Prop := x+1∈X ∨ ∃ z∈X,z+1=x

/-- In the factor containing one, every label has a neighbour. This also
covers a singleton opposite factor and the last block of the finite interval. -/
theorem factor_adjacency {X Y : Set ℕ} {L : ℕ} (tile : Tiles X Y L)
    (x0 : 0∈X) (y0 : 0∈Y) (one : 1∈X) : ∀ x∈X, adjacent X x := by
  classical
  by_cases pos : ∃ y,0<y ∧ y∈Y
  · let g := Nat.find pos
    have gp : 0<g := (Nat.find_spec pos).1
    have gy : g∈Y := (Nat.find_spec pos).2
    have g2 : 1<g := by
      by_contra! h
      have eq : g=1 := by omega
      have diff := tile.2.2 1 one 0 y0 0 x0 g gy (by omega)
      omega
    have initial (i : ℕ) (hi : i<g) : i∈X := by
      have gl : g<L := by simpa using tile.1 0 x0 g gy
      obtain ⟨a,ha,b,hb,eq⟩ := tile.2.1 i (by omega)
      have zero : b=0 := by
        by_contra bz
        exact Nat.find_min pos (show b<g by omega) ⟨Nat.pos_of_ne_zero bz,hb⟩
      have id : a=i := by omega
      exact id ▸ ha
    have mult := other_multiples tile x0 y0 gp gy initial
    intro x hx
    have room := tile.1 x hx g gy
    let k := x/g
    let r := x%g
    have digit : k*g+r=x := by simpa [k,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x g
    have small : r<g := Nat.mod_lt _ gp
    have block (i : ℕ) (hi : i<g) : k*g∈X ↔ k*g+i∈X := by
      apply constant_before tile y0 (D:=L) (fun y hy _ => mult y hy) k i hi <;> omega
    have first := (block r small).mpr ((digit.symm ▸ hx))
    by_cases rz : r=0
    · left
      have eq : k*g+1=x+1 := by omega
      exact eq ▸ (block 1 g2).mp first
    · right
      exact ⟨k*g+(r-1),(block _ (by omega)).mp first,by omega⟩
  · have all (n : ℕ) (hn : n<L) : n∈X := by
      obtain ⟨a,ha,b,hb,eq⟩ := tile.2.1 n hn
      have bz : b=0 := by by_contra h; exact pos ⟨b,Nat.pos_of_ne_zero h,hb⟩
      have id : a=n := by omega
      exact id ▸ ha
    intro x hx
    by_cases xz : x=0
    · left; simpa [xz] using one
    · have room := tile.1 x hx 0 y0
      exact Or.inr ⟨x-1,all _ (by omega),by omega⟩

private theorem swap {X Y : Set ℕ} {L : ℕ} (t : Tiles X Y L) : Tiles Y X L := by
  refine ⟨fun y hy x hx => by simpa [Nat.add_comm] using t.1 x hx y hy,?_,?_⟩
  · intro n hn
    obtain ⟨x,hx,y,hy,eq⟩ := t.2.1 n hn
    exact ⟨y,hy,x,hx,by omega⟩
  · intro y hy x hx b hb a ha eq
    have := t.2.2 x hx y hy a ha b hb (by omega)
    omega

/-- In every exact two-factor tiling of a nontrivial interval, one entire
factor consists of labels incident to unit differences. -/
theorem one_adjacent_factor {X Y : Set ℕ} {L : ℕ} (tile : Tiles X Y L) (large : 2≤L) :
    (∀ x∈X,adjacent X x) ∨ (∀ y∈Y,adjacent Y y) := by
  obtain ⟨a,ha,b,hb,eq⟩ := tile.2.1 0 (by omega)
  have x0 : 0∈X := (show a=0 by omega) ▸ ha
  have y0 : 0∈Y := (show b=0 by omega) ▸ hb
  obtain ⟨a,ha,b,hb,eq⟩ := tile.2.1 1 (by omega)
  rcases (show a=1 ∨ b=1 by omega) with e|e
  · exact Or.inl (factor_adjacency tile x0 y0 (e ▸ ha))
  · exact Or.inr (factor_adjacency (swap tile) y0 x0 (e ▸ hb))

#print axioms Tiles
#print axioms constant_before
#print axioms other_multiples
#print axioms adjacent
#print axioms factor_adjacency
#print axioms one_adjacent_factor
end Green33ExactInterval
