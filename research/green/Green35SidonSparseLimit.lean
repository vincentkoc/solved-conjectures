import Green35SidonBlocks

/-! The fixed-multiplicity lower bound transfers uniformly to sparse growing multiplicities. -/
namespace Green35Sidon
open Finset Filter
open scoped Topology

/-- Maximum size in the first `n` nonnegative integers at ordered cap `g`. -/
noncomputable def extremal (g n : ℕ) : ℕ := by
  classical
  exact ((range n).powerset.filter fun A => ∀ z, (fiber A z).card ≤ g).sup card

theorem le_extremal {A : Finset ℕ} {g n : ℕ} (fit : A ⊆ range n)
    (bound : ∀ z, (fiber A z).card ≤ g) : A.card ≤ extremal g n := by
  classical
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr fit,bound⟩)

theorem extremal_attained (g n : ℕ) :
    ∃ A ⊆ range n, (∀ z, (fiber A z).card ≤ g) ∧ A.card = extremal g n := by
  classical
  let F := (range n).powerset.filter (fun A => ∀ z, (fiber A z).card ≤ g)
  have empty : (∅ : Finset ℕ) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [fiber]⟩
  obtain ⟨A,hA,e⟩ := F.exists_mem_eq_sup ⟨_,empty⟩ card
  obtain ⟨sub,bound⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp sub,bound,e.symm⟩

theorem extremal_mono {g n G N : ℕ} (hg : g≤G) (hn : n≤N) :
    extremal g n ≤ extremal G N := by
  obtain ⟨A,fit,bound,eq⟩ := extremal_attained g n
  rw [←eq]
  exact le_extremal (fit.trans (range_mono hn)) (fun z => (bound z).trans hg)

theorem extremal_block (g n : ℕ) {k : ℕ} (hk : 0<k) :
    k*extremal g n ≤ extremal (k*g) (k*n) := by
  obtain ⟨A,fit,bound,eq⟩ := extremal_attained g n
  simpa only [card_block,eq] using
    le_extremal (block_subset fit k) (block_cap hk bound)

/-- An epsilon form of the lower half of the iterated limit, in squared normalization. -/
def FixedLower (b : ℝ) : Prop :=
  ∀ c : ℝ, 0<c → c<b → ∃ g : ℕ, 0<g ∧ ∀ᶠ n : ℕ in atTop,
    c*(g:ℝ)*n ≤ (extremal g n : ℝ)^2

/-- Uniformity as both the cap and the interval length per unit of cap grow. -/
def SparseLower (b : ℝ) : Prop :=
  ∀ c : ℝ, 0<c → c<b → ∃ G D : ℕ, ∀ g n : ℕ, G≤g → D*g≤n →
    c*(g:ℝ)*n ≤ (extremal g n : ℝ)^2

private theorem floor_loss {t g x : ℕ} (hg : 0<g) (h : t≤x/g) :
    t*x ≤ (t+1)*(x/g)*g := by
  have u := Nat.lt_mul_div_succ x hg
  calc t*x ≤ t*(g*(x/g+1)) := Nat.mul_le_mul_left _ u.le
       _ = t*(x/g)*g+t*g := by ring
       _ ≤ t*(x/g)*g+(x/g)*g := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
       _ = _ := by ring

private theorem choose_scale {c a : ℝ} (hc : 0<c) (ca : c<a) :
    ∃ t : ℕ, 0<t ∧ c*((t:ℝ)+1)^2 ≤ a*(t:ℝ)^2 := by
  obtain ⟨s,hs⟩ := exists_nat_gt (3*c/(a-c))
  refine ⟨s+1,by omega,?_⟩
  have h : 3*c < (s:ℝ)*(a-c) := (div_lt_iff₀ (by linarith)).mp hs
  have ht : (1:ℝ) ≤ (s+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
  push_cast at ht ⊢
  have h' : 3*c ≤ (a-c)*((s:ℝ)+1) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0≤(s:ℝ)+1 by positivity),
    mul_nonneg hc.le (show 0≤(s:ℝ) by positivity)]

/-- No rate of convergence in the fixed-cap theorem is required. -/
theorem fixedLower_iff_sparseLower (b : ℝ) : FixedLower b ↔ SparseLower b := by
  constructor
  · intro fixed c hc cb
    obtain ⟨a,ca,ab⟩ := exists_between cb
    obtain ⟨g,hg,hn⟩ := fixed a (hc.trans ca) ab
    obtain ⟨n₀,threshold⟩ := eventually_atTop.1 hn
    obtain ⟨t,ht,margin⟩ := choose_scale hc ca
    refine ⟨t*g,max n₀ t,?_⟩
    intro G N hG hN
    let k := G/g
    let n := N/k
    have tk : t≤k := (Nat.le_div_iff_mul_le hg).2 hG
    have hk : 0<k := ht.trans_le tk
    have kn : max n₀ t ≤ n := (Nat.le_div_iff_mul_le hk).2
      ((Nat.mul_le_mul_left _ (Nat.div_le_self G g)).trans hN)
    have fixedBound := threshold n ((le_max_left ..).trans kn)
    have ku : k*g≤G := Nat.div_mul_le_self ..
    have nu : k*n≤N := by simpa [n,Nat.mul_comm] using Nat.div_mul_le_self N k
    have enlarge := (extremal_block g n hk).trans (extremal_mono ku nu)
    have grid₁ := floor_loss hg tk
    have grid₂ := floor_loss hk ((le_max_right ..).trans kn)
    have datum : t^2*G*N ≤ (t+1)^2*(k^2*g*n) := by
      calc t^2*G*N = (t*G)*(t*N) := by ring
           _ ≤ _ := Nat.mul_le_mul grid₁ grid₂
           _ = _ := by dsimp [k,n];ring
    have dataR : (t:ℝ)^2*G*N ≤ ((t:ℝ)+1)^2*((k:ℝ)^2*g*n) := by exact_mod_cast datum
    have big : (k:ℝ)*(extremal g n:ℝ) ≤ extremal G N := by exact_mod_cast enlarge
    have tp : 0<(t:ℝ)^2 := by positivity
    apply le_of_mul_le_mul_left (a:= (t:ℝ)^2) _ tp
    calc (t:ℝ)^2*(c*G*N) = c*((t:ℝ)^2*G*N) := by ring
         _ ≤ c*(((t:ℝ)+1)^2*((k:ℝ)^2*g*n)) := mul_le_mul_of_nonneg_left dataR hc.le
         _ = (c*((t:ℝ)+1)^2)*((k:ℝ)^2*g*n) := by ring
         _ ≤ (a*(t:ℝ)^2)*((k:ℝ)^2*g*n) := mul_le_mul_of_nonneg_right margin (by positivity)
         _ = ((t:ℝ)^2*(k:ℝ)^2)*(a*g*n) := by ring
         _ ≤ ((t:ℝ)^2*(k:ℝ)^2)*(extremal g n:ℝ)^2 :=
           mul_le_mul_of_nonneg_left fixedBound (by positivity)
         _ = (t:ℝ)^2*((k:ℝ)*(extremal g n:ℝ))^2 := by ring
         _ ≤ (t:ℝ)^2*(extremal G N:ℝ)^2 :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) big _) tp.le
  · intro joint c hc cb
    obtain ⟨G,D,h⟩ := joint c hc cb
    refine ⟨G+1,by omega,eventually_atTop.2 ⟨D*(G+1),?_⟩⟩
    intro n hn
    exact h _ n (by omega) hn

#print axioms extremal
#print axioms le_extremal
#print axioms extremal_attained
#print axioms extremal_mono
#print axioms extremal_block
#print axioms FixedLower
#print axioms SparseLower
#print axioms fixedLower_iff_sparseLower
end Green35Sidon
