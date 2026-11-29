import Green33WindowPrefixDigits

/-! Adjacency from the two exact prefixes on either side of a defect window. -/
namespace Green33WindowTiles
open Set

/-- Plain integer coordinates of a direct sum with both endpoint sites
attained and a single possibly defective run. U and V are factor maxima. -/
def Window (X Y : Set ℕ) (U V p w : ℕ) : Prop :=
  0∈X ∧ 0∈Y ∧ U∈X ∧ V∈Y ∧ (∀ x∈X,x≤U) ∧ (∀ y∈Y,y≤V) ∧
  (∀ n≤U+V,n<p ∨ p+w≤n → ∃ x∈X,∃ y∈Y,x+y=n) ∧
  ∀ x∈X,∀ y∈Y,∀ a∈X,∀ b∈Y,x+y=a+b → y=b

/-- A neighbour in either direction at positive distance at most W. -/
def near (X : Set ℕ) (W x : ℕ) : Prop :=
  ∃ j,0<j ∧ j≤W ∧ (x+j∈X ∨ ∃ z∈X,z+j=x)

private def reflected (X : Set ℕ) (U : ℕ) : Set ℕ := {z | z≤U ∧ U-z∈X}

private theorem reflected_prefix {X Y : Set ℕ} {U V p w : ℕ} (data : Window X Y U V p w) :
    Prefix (reflected X U) (reflected Y V) (U+V+1-(p+w)) := by
  obtain ⟨_,_,_,_,xm,ym,cover,uniq⟩ := data
  refine ⟨?_,?_⟩
  · intro n small
    obtain ⟨x,hx,y,hy,eq⟩ := cover (U+V-n) (by omega) (Or.inr (by omega))
    have xl := xm _ hx
    have yl := ym _ hy
    exact ⟨U-x,⟨by omega,by rwa [show U-(U-x)=x by omega]⟩,
      V-y,⟨by omega,by rwa [show V-(V-y)=y by omega]⟩,by omega⟩
  · intro x hx y hy a ha b hb eq
    obtain ⟨xl,hx⟩ := hx
    obtain ⟨yl,hy⟩ := hy
    obtain ⟨al,ha⟩ := ha
    obtain ⟨bl,hb⟩ := hb
    have := uniq _ hx _ hy _ ha _ hb (by omega)
    omega

private theorem singleton_neighbour {X : Set ℕ} {U p w : ℕ} (up : 0<U)
    (x0 : 0∈X) (xu : U∈X) (fill : ∀ n≤U,n<p ∨ p+w≤n → n∈X) (x : ℕ) (xl : x≤U) :
    near X (w+1) x := by
  by_cases zero : x=0
  · by_cases short : U≤w+1
    · exact ⟨U,up,short,Or.inl (by simpa [zero] using xu)⟩
    · by_cases first : 1<p ∨ p+w≤1
      · exact ⟨1,by omega,by omega,Or.inl (by simpa [zero] using fill 1 (by omega) first)⟩
      · exact ⟨w+1,by omega,by omega,Or.inl (by simpa [zero] using fill (w+1) (by omega) (Or.inr (by omega)))⟩
  · by_cases short : x≤w+1
    · exact ⟨x,Nat.pos_of_ne_zero zero,short,Or.inr ⟨0,x0,by omega⟩⟩
    · by_cases first : x-1<p ∨ p+w≤x-1
      · exact ⟨1,by omega,by omega,Or.inr ⟨x-1,fill _ (by omega) first,by omega⟩⟩
      · exact ⟨w+1,by omega,by omega,Or.inr ⟨x-(w+1),fill _ (by omega) (Or.inl (by omega)),by omega⟩⟩

private theorem oriented {X Y : Set ℕ} {U V p w : ℕ} (data : Window X Y U V p w)
    (nontrivial : 0<U+V) (fit : p+w≤U+V+1) (avoid : ∀ y∈Y,y+1∉Y) :
    (∀ x∈X,near X (w+1) x) ∨ (∀ y∈Y,near Y (w+1) y) := by
  obtain ⟨x0,y0,xu,yv,xm,ym,cover,uniq⟩ := data
  by_cases vz : V=0
  · left
    have fill (n : ℕ) (hn : n≤U) (good : n<p ∨ p+w≤n) : n∈X := by
      obtain ⟨a,ha,b,hb,eq⟩ := cover n (by omega) good
      have := ym _ hb
      exact (show a=n by omega) ▸ ha
    exact fun x hx => singleton_neighbour (by omega) x0 xu fill x (xm _ hx)
  by_cases small : V≤w+1
  · right
    intro y hy
    have bound := ym _ hy
    by_cases zero : y=0
    · exact ⟨V,Nat.pos_of_ne_zero vz,small,Or.inl (by simpa [zero] using yv)⟩
    · exact ⟨y,Nat.pos_of_ne_zero zero,by omega,Or.inr ⟨0,y0,by omega⟩⟩
  left
  intro x hx
  have xl := xm _ hx
  by_cases early : x+1<p
  · have pre : Prefix X Y p := ⟨fun n hn => cover n (by omega) (Or.inl hn),uniq⟩
    exact ⟨1,by omega,by omega,adjacency_before pre x0 y0 avoid x hx early⟩
  · let R := reflected X U
    let T := reflected Y V
    have pre := reflected_prefix (show Window X Y U V p w from ⟨x0,y0,xu,yv,xm,ym,cover,uniq⟩)
    have rx0 : 0∈R := ⟨by omega,by simpa using xu⟩
    have ty0 : 0∈T := ⟨by omega,by simpa using yv⟩
    have miss (b : ℕ) (hb : b∈T) (hc : b+1∈T) : False := by
      obtain ⟨bl,hb⟩ := hb
      obtain ⟨cl,hc⟩ := hc
      apply avoid _ hc
      exact (show V-(b+1)+1=V-b by omega) ▸ hb
    have xr : U-x∈R := ⟨by omega,by rwa [show U-(U-x)=x by omega]⟩
    have back := adjacency_before pre rx0 ty0 miss (U-x) xr (by omega)
    refine ⟨1,by omega,by omega,?_⟩
    rcases back with h|⟨z,hz,eq⟩
    · obtain ⟨bound,mem⟩ := h
      exact Or.inr ⟨U-(U-x+1),mem,by omega⟩
    · obtain ⟨bound,mem⟩ := hz
      exact Or.inl ((show U-z=x+1 by omega) ▸ mem)

/-- One summand consists entirely of labels incident to a step of length at
most w+1. For a wide opposite summand, unit neighbours already suffice. -/
theorem window_neighbours {X Y : Set ℕ} {U V p w : ℕ} (data : Window X Y U V p w)
    (nontrivial : 0<U+V) (fit : p+w≤U+V+1) :
    (∀ x∈X,near X (w+1) x) ∨ (∀ y∈Y,near Y (w+1) y) := by
  by_cases avoid : ∀ y∈Y,y+1∉Y
  · exact oriented data nontrivial fit avoid
  · push Not at avoid
    obtain ⟨y,hy,hy'⟩ := avoid
    obtain ⟨x0,y0,xu,yv,xm,ym,cover,uniq⟩ := data
    have other (x : ℕ) (hx : x∈X) (hx' : x+1∈X) : False := by
      have := uniq _ hx _ hy' _ hx' _ hy (by omega)
      omega
    have swapped : Window Y X V U p w := by
      refine ⟨y0,x0,yv,xu,ym,xm,?_,?_⟩
      · intro n hn good
        obtain ⟨a,ha,b,hb,eq⟩ := cover n (by omega) good
        exact ⟨b,hb,a,ha,by omega⟩
      · intro b hb a ha v hv u hu eq
        have := uniq _ ha _ hb _ hu _ hv (by omega)
        omega
    exact (oriented swapped (by omega) (by omega) other).symm

#print axioms Window
#print axioms near
#print axioms window_neighbours
end Green33WindowTiles
