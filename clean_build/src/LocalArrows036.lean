import NativePacketGlue
import P053E29OriginalLocalQuotientAtlas

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Knot036.Tail
open Set
open Function
open Filter
open Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat

universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {m n : ℕ} {ι : Type u}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (base : ZMod n → Diffeomorph I I M M ∞)
  {X : Type u} [TopologicalSpace X] (D : P043LocalQuotientAtlas.CoverData I C base X)

local notation "QAtlas" => P043LocalQuotientAtlas.atlas I C base D
local notation "QArrow" => P043LocalQuotientAtlas.Arrow (ι := ι) (n := n)

private theorem chart_arrow_shift {i j : ι} (a : P038NativePacket.Arrow QAtlas i j) :
    ∃ k : ZMod n, a.val = (⟨i, j, k⟩ : QArrow) := by
  let v : QArrow := a.val
  have hi : v.source = i := a.source
  have hj : v.target = j := a.target
  refine ⟨v.shift, ?_⟩
  calc
    a.val = (⟨v.source, v.target, v.shift⟩ : QArrow) := rfl
    _ = (⟨i, j, v.shift⟩ : QArrow) :=
      congrArg₂ (fun s t => (⟨s, t, v.shift⟩ : QArrow)) hi hj

private theorem chart_arrow_dom {i j : ι} (a : P038NativePacket.Arrow QAtlas i j)
    {k : ZMod n} (hk : a.val = (⟨i, j, k⟩ : QArrow)) (z : NativeE m) :
    z ∈ a.dom ↔ z ∈ (C i).target ∧ base k ((C i).symm z) ∈ (C j).source := by
  change z ∈ (QAtlas).arrowDomain a.val ↔ _
  rw [hk]
  exact P043LocalQuotientAtlas.change_source I C base k i j z

private theorem chart_arrow_map {i j : ι} (a : P038NativePacket.Arrow QAtlas i j)
    {k : ZMod n} (hk : a.val = (⟨i, j, k⟩ : QArrow)) (z : NativeE m) :
    a.map z = C j (base k ((C i).symm z)) := by
  exact congrArg (fun v : QArrow => (QAtlas).arrow v z) hk

/-- Two overlapping lifts differ by a deck transformation of the target chart. -/
theorem local_shift_deck
    (hs : ∀ i k, ∀ q ∈ (C i).source, base k q ∈ (C i).source →
      ∃ l, D.localIndex i l = k) : P038NativePacket.DeckLocal QAtlas := by
  intro i j a b x hax hbx
  obtain ⟨ka, ha⟩ := chart_arrow_shift I C base D a
  obtain ⟨kb, hb⟩ := chart_arrow_shift I C base D b
  have hcompose (p : M) : base (ka - kb) (base kb p) = base ka p := by
    rw [← D.base_add, sub_add_cancel]
  have hax' := (chart_arrow_dom I C base D a ha x).mp hax
  have hbx' := (chart_arrow_dom I C base D b hb x).mp hbx
  have hacted : base (ka - kb) (base kb ((C i).symm x)) ∈ (C j).source :=
    (hcompose ((C i).symm x)).symm ▸ hax'.2
  obtain ⟨g, hg⟩ := hs j (ka - kb) _ hbx'.2 hacted
  refine ⟨g, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ b.dom := ((QAtlas).arrowDomain_open b.val).mem_nhds hbx
  filter_upwards [hnear] with y hy
  have hyb := ((chart_arrow_dom I C base D b hb y).mp hy).2
  rw [chart_arrow_map I C base D a ha y, chart_arrow_map I C base D b hb y,
    P043LocalQuotientAtlas.deck_read I C base D j g]
  rw [P043LocalQuotientAtlas.chart_left I C j _ hyb, hg, hcompose]

/-- Equality on a germ determines the physical shift when each nonzero shift has no
open set of fixed points. -/
theorem local_shift_germ
    (hd : ∀ k : ZMod n, k ≠ 0 → ∀ V : Set M, IsOpen V →
      (∀ q ∈ V, base k q = q) → V = ∅) :
    let A := P043LocalQuotientAtlas.atlas I C base D
    ∀ {i j : A.Chart} (a b : P038NativePacket.Arrow A i j), ∀ x ∈ a.dom,
      x ∈ b.dom → a.map =ᶠ[𝓝 x] b.map → a.val = b.val := by
  dsimp only
  intro i j a b x hax hbx hab
  obtain ⟨ka, ha⟩ := chart_arrow_shift I C base D a
  obtain ⟨kb, hb⟩ := chart_arrow_shift I C base D b
  have hnearA : ∀ᶠ y in 𝓝 x, y ∈ a.dom := ((QAtlas).arrowDomain_open a.val).mem_nhds hax
  have hnearB : ∀ᶠ y in 𝓝 x, y ∈ b.dom := ((QAtlas).arrowDomain_open b.val).mem_nhds hbx
  have hnear : ∀ᶠ y in 𝓝 x, (y ∈ a.dom ∧ y ∈ b.dom) ∧ a.map y = b.map y :=
    (hnearA.and hnearB).and hab
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hnear
  have hUsub : U ⊆ (C i).target := by
    intro y hy
    exact ((chart_arrow_dom I C base D a ha y).mp (hU hy).1.1).1
  let V : Set M := (fun y => (C i).symm y) '' U
  have hVopen : IsOpen V :=
    (C i).symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source hUopen hUsub
  have hfix : ∀ q ∈ V, base (ka - kb) q = q := by
    rintro q ⟨y, hy, rfl⟩
    obtain ⟨⟨hya, hyb⟩, hEq⟩ := hU hy
    have hpa := ((chart_arrow_dom I C base D a ha y).mp hya).2
    have hpb := ((chart_arrow_dom I C base D b hb y).mp hyb).2
    change a.map y = b.map y at hEq
    rw [chart_arrow_map I C base D a ha y, chart_arrow_map I C base D b hb y] at hEq
    have hAct : base ka ((C i).symm y) = base kb ((C i).symm y) :=
      calc
        _ = (C j).symm (C j (base ka ((C i).symm y))) := ((C j).left_inv hpa).symm
        _ = (C j).symm (C j (base kb ((C i).symm y))) := congrArg (fun z => (C j).symm z) hEq
        _ = _ := (C j).left_inv hpb
    rw [sub_eq_add_neg, add_comm ka (-kb), D.base_add, hAct,
      P043LocalQuotientAtlas.base_neg I C base D]
  have hzero : ka - kb = 0 := by
    by_contra hne
    have hmem : (C i).symm x ∈ V := ⟨x, hxU, rfl⟩
    rw [hd _ hne V hVopen hfix] at hmem
    exact hmem
  have hshift : ka = kb := sub_eq_zero.mp hzero
  rw [ha, hb, hshift]

#print axioms local_shift_deck
#print axioms local_shift_germ

end Knot036.Tail
end
