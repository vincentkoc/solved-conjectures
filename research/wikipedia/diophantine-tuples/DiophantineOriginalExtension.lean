import DiophantinePellBranches

/-! # Regular extension and the remaining uniqueness question -/

namespace DiophantineTuple.RegularDescent

private theorem extend_set {S : Finset ℕ} {d : ℕ} (hS : IsIntegralDiophantineTuple S)
    (hd : 0 < d) (h : ∀ x ∈ S, IsSquare (x*d+1)) :
    IsIntegralDiophantineTuple (insert d S) := by
  constructor
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hd.ne'
    · exact hS.1 _ hx
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with hxd | hxS <;> rcases Finset.mem_insert.mp hy with hyd | hyS
    · exact (hxy (hxd.trans hyd.symm)).elim
    · rw [hxd,Nat.mul_comm]; exact h y hyS
    · rw [hyd]; exact h x hxS
    · exact hS.2 x hxS y hyS hxy

/-- The forward regular extension satisfies the canonical four-set predicate, with a
strictly larger fourth entry. These are the exact hypotheses of the host triple. -/
theorem forward_original (a b c : ℕ) (hcard : ({a,b,c} : Finset ℕ).card=3)
    (h : IsIntegralDiophantineTuple {a,b,c}) :
    IsIntegralDiophantineTuple {a,b,c,regularExtension a b c} ∧
      max a (max b c) < regularExtension a b c := by
  have hab : a≠b := by
    rintro rfl
    simp only [Finset.insert_idem] at hcard
    have := Finset.card_le_two (a:=a) (b:=c)
    omega
  have hbc : b≠c := by
    rintro rfl
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self b)] at hcard
    have := Finset.card_le_two (a:=a) (b:=b)
    omega
  have hac : a≠c := by
    rintro rfl
    have he : ({a,b,a}:Finset ℕ)={a,b} := by ext; simp; tauto
    rw [he] at hcard
    have := Finset.card_le_two (a:=a) (b:=b)
    omega
  obtain ⟨r,hr⟩ := h.2 a (by simp) b (by simp) hab
  obtain ⟨s,hs⟩ := h.2 a (by simp) c (by simp) hac
  obtain ⟨t,ht⟩ := h.2 b (by simp) c (by simp) hbc
  have R : r^2=a*b+1 := by simpa [pow_two] using hr.symm
  have S : s^2=a*c+1 := by simpa [pow_two] using hs.symm
  have T : t^2=b*c+1 := by simpa [pow_two] using ht.symm
  have hval := regular_value R S T
  have ha := Nat.pos_of_ne_zero (h.1 a (by simp))
  have hb := Nat.pos_of_ne_zero (h.1 b (by simp))
  have hc := Nat.pos_of_ne_zero (h.1 c (by simp))
  have hmax : max a (max b c) < regularExtension a b c := by rw [hval]; omega
  refine ⟨?_,hmax⟩
  have had := compatible_regular (a:=a) (b:=b) (c:=c) ⟨r,hr⟩ ⟨⟨s,hs⟩,⟨t,ht⟩⟩
  have hcd : IsSquare (c*regularExtension a b c+1) := by
    refine ⟨s*t+c*r,?_⟩
    calc
      _ = s^2*t^2+c^2*r^2+2*s*t*c*r := by rw [R,S,T,hval]; ring
      _ = _ := by ring
  have hi := extend_set h (d:=regularExtension a b c) (by omega) (by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact had.1
    · exact had.2
    · exact hcd)
  convert hi using 1
  ext x
  simp
  tauto


/-- The remaining test runs on a finite collection of explicit second-order branches.
The index on each branch is unbounded. -/
theorem uniqueness_iff {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hT : IsIntegralDiophantineTuple {a,b,c}) :
    HasUniqueExtension a b c ↔ ∀ e ≤ b, Compatible a b e → ∀ k : ℕ,
      let y := (regularExtension a b)^[k] e
      c < y → IsSquare (c*y+1) → y=regularExtension a b c := by
  have hac := hab.trans hbc
  have hr := hT.2 a (by simp) b (by simp) hab.ne
  have hm : max a (max b c)=c := by omega
  constructor
  · intro h e he hce k
    dsimp only
    let y := (regularExtension a b)^[k] e
    intro hy hcy
    have hyc : Compatible a b y := (orbit_iff ha hab.le hr y).mpr ⟨e,he,hce,k,rfl⟩
    have h4 := extend_set hT (d:=y) (by omega) (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hyc.1
      · exact hyc.2
      · exact hcy)
    have hset : ({a,b,c,y} : Finset ℕ) = insert y {a,b,c} := by ext; simp; tauto
    exact h.2 y (hset ▸ h4) (by rw [hm]; exact hy)
  · intro h
    refine ⟨hT,?_⟩
    intro y h4 hy
    rw [hm] at hy
    have hay := hac.trans hy
    have hby := hbc.trans hy
    have hcy := h4.2 c (by simp) y (by simp) hy.ne
    have hcomp : Compatible a b y :=
      ⟨h4.2 a (by simp) y (by simp) hay.ne,h4.2 b (by simp) y (by simp) hby.ne⟩
    obtain ⟨e,he,hce,k,hk⟩ := (orbit_iff ha hab.le hr y).mp hcomp
    subst y
    exact h e he hce k hy hcy

theorem original_type : (type_of% DiophantineTuple.hasUniqueExtension_of_forall) ↔
    ∀ a b c : ℕ, ({a,b,c} : Finset ℕ).card=3 → IsIntegralDiophantineTuple {a,b,c} →
      HasUniqueExtension a b c := Iff.rfl

end DiophantineTuple.RegularDescent
#print axioms DiophantineTuple.RegularDescent.forward_original
#print axioms DiophantineTuple.RegularDescent.uniqueness_iff
#print axioms DiophantineTuple.RegularDescent.original_type
