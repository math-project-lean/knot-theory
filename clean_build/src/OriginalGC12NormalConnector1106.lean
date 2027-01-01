import ActualGC12SameCoverPrZero1104
import Mathlib.Topology.Homotopy.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC02 GC03 GC04 GC05 GC06 GC07

universe u
variable {E H M : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
variable {m : ℕ} (G : FibreTensor (M:=M) I) (e : OrdinaryChart (M:=M) I m)
local notation "V" => Coord m
local notation "g" => nativeChartMatrix I G e.chart

/-- Fixed source chart and fixed original normal data, no choice in x or t. -/
def originalNormalArc1106 {K O : Set V} {D₀ : GC03Data g K O O}
    (B₀ : GC05Data D₀) (x b : M) (t : ℝ) : M :=
  e.chart.symm (normalPath B₀ (e.chart x,e.chart b) t).1

/-- The same affine-time normal connector in one ball equals the connector
in the whole intersection by the original single-ball uniqueness. -/
theorem fixedOriginalNormalFamily1106
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    {K O : Set V} {D₀ : GC03Data g K O O} (A₀ : GC04Data D₀) (B₀ : GC05Data D₀)
    {z₀ : V} {r w : ℝ} (h₀ : StrongNormalBall B₀ O z₀ r w)
    (fit : pathBall g O z₀ r ⊆ e.chart.target)
    (U : Set M) (inc : U ⊆ e.chart.symm '' pathBall g O z₀ r)
    (law : GeodesicBallLaws (m:=m) I G U) (b : M) (hb : b ∈ U) :
    (∀ x ∈ U, originalNormalArc1106 I G e B₀ x b 0 = x ∧
      originalNormalArc1106 I G e B₀ x b 1 = b ∧
      NativeGeo (m:=m) I G (originalNormalArc1106 I G e B₀ x b) ∧
      MapsTo (originalNormalArc1106 I G e B₀ x b) (Icc 0 1) U) ∧
    (∀ t ∈ Icc (0:ℝ) 1, originalNormalArc1106 I G e B₀ b b t = b) ∧
    Continuous (fun q : unitInterval × ↥U => originalNormalArc1106 I G e B₀ q.2.val b q.1.val) := by
  let c := e.chart
  let A := pathBall g O z₀ r
  have loc (x : M) (hx : x ∈ U) : x ∈ c.source ∧ c x ∈ A := by
    obtain ⟨z,hz,rfl⟩ := inc hx
    exact ⟨c.map_target (fit hz),by rwa [c.right_inv (fit hz)]⟩
  have enters (x : M) (hx : x ∈ U) :=
    h₀.connects _ (loc x hx).2 _ (loc b hb).2
  have single := native_ball_laws I G sm sym pos e B₀ h₀ fit
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have h := enters x hx
    let Y := normalPath B₀ (c x,c b)
    let N := originalNormalArc1106 I G e B₀ x b
    have e0 : N 0 = x := (congrArg c.symm h.2.1).trans (c.left_inv (loc x hx).1)
    have e1 : N 1 = b := (congrArg c.symm h.2.2.1).trans (c.left_inv (loc b hb).1)
    have ng : NativeGeo (m:=m) I G N :=
      geo_of_local_lift I G sm sym pos e Y
        (fun t ht => ⟨fit ((h.2.2.2 t ht).1),(h.2.2.2 t ht).2⟩)
    have nm : MapsTo N (Icc 0 1) (c.symm '' A) := fun t ht => ⟨(Y t).1,(h.2.2.2 t ht).1,rfl⟩
    obtain ⟨f,f0,f1,fg,fm⟩ := law.1 x hx b hb
    have eq := single.2 N f ng fg (e0.trans f0.symm) (e1.trans f1.symm) nm (fun _ ht => inc (fm ht))
    refine ⟨e0,e1,ng,?_⟩
    intro t ht
    change N t ∈ U
    rw [eq ht]
    exact fm ht
  · intro t ht
    let Y : ℝ → Phase m := fun _ => (c b,(0:V))
    have Ylaw (u : ℝ) (_hu : u ∈ Icc (0:ℝ) 1) :
        (Y u).1 ∈ A ∧ HasDerivAt Y (spray g (Y u)) u :=
      ⟨(loc b hb).2,by simpa only [Y,spray_zero] using
          (hasDerivAt_const u (c b)).prodMk (hasDerivAt_const u (0:V))⟩
    have hit := h₀.unique Y Ylaw ht
    have q := congrArg (fun p : Phase m => c.symm p.1) hit
    exact q.symm.trans (c.left_inv (loc b hb).1)
  · have ec : Continuous (fun x : ↥U => c x.val) := continuous_iff_continuousAt.mpr fun x =>
      (c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds (loc x.val x.property).1)).comp
        continuous_subtype_val.continuousAt
    let Z := fun q : unitInterval × ↥U => ((c q.2.val,c b),q.1.val)
    have contZ : Continuous Z :=
      ((ec.comp continuous_snd).prodMk continuous_const).prodMk (continuous_subtype_val.comp continuous_fst)
    apply continuous_iff_continuousAt.mpr
    intro q
    have p := enters q.2.val q.2.property
    have normal := normalPath_laws A₀ B₀ _ p.1
    let Ncoord : Phase m × ℝ → V := fun z => (normalPath B₀ z.1 z.2).1
    have ph : ContinuousAt Ncoord (Z q) :=
      ((normal.2.2 q.1.val q.1.property).2.2).continuousAt.fst
    have hz : ContinuousAt Z q := contZ.continuousAt
    have hh : ContinuousAt (Ncoord ∘ Z) q := ph.comp hz
    have wi : Ncoord (Z q) ∈ c.target := fit (p.2.2.2 q.1.val q.1.property).1
    have hi : ContinuousAt (c.symm : V → M) (Ncoord (Z q)) :=
      c.continuousOn_invFun.continuousAt (c.open_target.mem_nhds wi)
    have out : ContinuousAt ((c.symm : V → M) ∘ (Ncoord ∘ Z)) q :=
      ContinuousAt.comp (f := Ncoord ∘ Z) (x := q) hi hh
    exact out

#print axioms fixedOriginalNormalFamily1106
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
