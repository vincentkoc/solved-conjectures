import Erdos478SmallProductRelations
import Erdos478ProductCarrierUnits
import Erdos478UniformPowerObstruction
import Erdos478SmallDoublingCollisionCapacity

/-! A multiplicative small-doubling carrier cannot intercept more than a
fixed number of disjoint square-separated factorial collision pairs. -/
namespace Erdos478.MultiplicativeErasures
open PrimeSpacing ProgressionErasures Finset
open scoped Pointwise Classical
noncomputable section

def ProductCarrier (p K m : ℕ) (W : Finset ℕ) : Prop :=
  ∃ C : Finset (ZMod p),(C*C).card≤K*C.card ∧ C.card^(m+1)≤p^m ∧ ∀ y∈W,(y:ZMod p)∈C

theorem product_pair_capacity {K m n p T B : ℕ} [Fact p.Prime] (x k : Fin n → ℕ)
    (pairs : ∀ i,Collision p (x i) (k i)) (cap : ∀ i,k i≤T) (two : ∀ i,1<k i)
    (sq : ∀ i j,i<j → (k i)^2<k j) (bp : 0<B) (root : p≤B^(wordDimension (2*K) m+2))
    (high : wordConstant (2*K) m^(m+1)≤B) (clear : ¬ShortRelation (wordDimension (2*K) m) T p B)
    {W : Finset ℕ} (carrier : ProductCarrier p K m W) :
    (univ.filter (fun i => x i∈W ∨ x i+k i∈W)).card≤wordDimension (2*K) m+1 := by
  let s := wordDimension (2*K) m
  let E := univ.filter (fun i => x i∈W ∨ x i+k i∈W)
  by_contra! many
  have size : s+2≤E.card := many
  let f (j : Fin (s+2)) := E.orderEmbOfFin rfl (j.castLE size)
  have inc : StrictMono f := fun i j lt => (E.orderEmbOfFin rfl).strictMono (by exact lt)
  let g (i : Fin s) := f ⟨i.val+2,by omega⟩
  have strict : StrictMono g := fun i j h => inc (show i.val+2<j.val+2 by exact Nat.add_lt_add_right h _)
  let j₀ : Fin (s+2) := ⟨0,by omega⟩
  let j₁ : Fin (s+2) := ⟨1,by omega⟩
  have first := two (f j₀)
  have next := sq _ _ (inc (show j₀<j₁ from (by decide : 0<1)))
  have large (i : Fin s) : 6≤k (g i) := by
    let hidx : Fin (s+2) := ⟨i.val+2,by omega⟩
    have after : j₁<hidx := by change 1 < i.val+2;omega
    have h := sq _ _ (inc after)
    change _<k (g i) at h
    nlinarith [Nat.zero_le (k (f j₁))]
  have chooseEnd (i : Fin s) : ∃ y∈W,y=x (g i) ∨ y=x (g i)+k (g i) := by
    have hit := (mem_filter.mp (E.orderEmbOfFin_mem rfl
      ((⟨i.val+2,by omega⟩ : Fin (s+2)).castLE size))).2
    rcases hit with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  choose y inside side using chooseEnd
  choose t eligible degree roots using fun i => endpoint_root Fact.out (pairs (g i)) (cap (g i)) (side i)
  obtain ⟨C,small,lim,contains⟩ := carrier
  have nz (i) : (y i:ZMod p)≠0 := by
    have ci := pairs (g i)
    have lo := ci.1
    have hi := ci.2.2.1
    have dis := side i
    exact fun z => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff ..).mp z)
  let j : Fin s := ⟨0,by dsimp [s,wordDimension];omega⟩
  obtain ⟨U,uc,dbl,cover⟩ := carrier_units C small ⟨_,contains _ (inside j),nz j⟩
  choose u mem eq using fun i => cover _ (contains _ (inside i)) (nz i)
  obtain ⟨a,ne,short,rel⟩ := relation_in_product_carrier bp root high U dbl
    ((Nat.pow_le_pow_left uc _).trans lim) u mem
  have same := congrArg (Units.val : (ZMod p)ˣ → ZMod p) rel
  apply clear
  exact ⟨t,fun i => (y i:ZMod p),a,eligible,fun i => (degree i).symm ▸ large i,
    fun i j h => by rw [degree,degree];exact sq _ _ (strict h),roots,ne,short,by
      simpa only [WordRelation,Units.coe_prod,Units.val_pow_eq_pow_val,eq] using same⟩

#print axioms product_pair_capacity
end
end Erdos478.MultiplicativeErasures
