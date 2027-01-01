import OriginalGC12NormalConnector1106
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
local notation "Iv" => 𝓘(ℝ,V)
local notation "It" => 𝓘(ℝ,ℝ)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- The exact chosen coordinate connector is jointly smooth at the
original endpoint pair and every closed-interval time, including both
endpoints. No different logarithm, spray or time is chosen. -/
theorem originalNormalPath1106_coordinateSmooth
    {K O : Set V} {D₀ : GC03Data g K O O} (A₀ : GC04Data D₀) (B₀ : GC05Data D₀)
    {z₀ : V} {r w : ℝ} (h₀ : StrongNormalBall B₀ O z₀ r w)
    (x b : M) (hx : e.chart x ∈ pathBall g O z₀ r)
    (hb : e.chart b ∈ pathBall g O z₀ r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun q : Phase m × ℝ => (normalPath B₀ q.1 q.2).1)
      ((e.chart x,e.chart b),t) := by
  have hz := (h₀.connects _ hx _ hb).1
  have laws := normalPath_laws A₀ B₀ (e.chart x,e.chart b) hz
  exact ((laws.2.2 t ht).2.2).fst

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- Read joint ambient smoothness back through the precise original
smooth chart and inverse, at a point of the same closed prism. The
codomain is the original ambient carrier, not a new manifold on W. -/
theorem originalNormalArc1106_ambientSmooth
    {K O : Set V} {D₀ : GC03Data g K O O} (A₀ : GC04Data D₀) (B₀ : GC05Data D₀)
    {z₀ : V} {r w : ℝ} (h₀ : StrongNormalBall B₀ O z₀ r w)
    (fit : pathBall g O z₀ r ⊆ e.chart.target)
    (x b : M) (hx : x ∈ e.chart.symm '' pathBall g O z₀ r)
    (hb : b ∈ e.chart.symm '' pathBall g O z₀ r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ContMDiffAt (I.prod It) I ∞
      (fun q : M × ℝ => originalNormalArc1106 I G e B₀ q.1 b q.2) (x,t) := by
  have loc (y : M) (hy : y ∈ e.chart.symm '' pathBall g O z₀ r) :
      y ∈ e.chart.source ∧ e.chart y ∈ pathBall g O z₀ r := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨e.chart.map_target (fit hz),by rwa [e.chart.right_inv (fit hz)]⟩
  have hx' := loc x hx
  have hb' := loc b hb
  have hc : ContMDiffAt I Iv ∞ (e.chart : M → V) x :=
    e.smooth.contMDiffAt (e.chart.open_source.mem_nhds hx'.1)
  have h1 : ContMDiffAt (I.prod It) Iv ∞ (fun q : M × ℝ => e.chart q.1) (x,t) :=
    hc.comp (x,t) contMDiffAt_fst
  have h2 : ContMDiffAt (I.prod It) Iv ∞ (fun _ : M × ℝ => e.chart b) (x,t) :=
    contMDiffAt_const
  have h3 : ContMDiffAt (I.prod It) It ∞ (Prod.snd : M × ℝ → ℝ) (x,t) :=
    contMDiffAt_snd
  let Z : M × ℝ → Phase m × ℝ := fun q => ((e.chart q.1,e.chart b),q.2)
  have hZ : ContMDiffAt (I.prod It) 𝓘(ℝ,Phase m × ℝ) ∞ Z (x,t) :=
    (h1.prodMk_space h2).prodMk_space h3
  let N : Phase m × ℝ → V := fun q => (normalPath B₀ q.1 q.2).1
  have hN : ContDiffAt ℝ ∞ N (Z (x,t)) :=
    originalNormalPath1106_coordinateSmooth I G e A₀ B₀ h₀ x b hx'.2 hb'.2 t ht
  have hNZ : ContMDiffAt (I.prod It) Iv ∞ (N ∘ Z) (x,t) :=
    hN.comp_contMDiffAt hZ
  have htarget : N (Z (x,t)) ∈ e.chart.target :=
    fit (((h₀.connects _ hx'.2 _ hb'.2).2.2.2 t ht).1)
  have hinv : ContMDiffAt Iv I ∞ (e.chart.symm : V → M) (N (Z (x,t))) :=
    e.inverse.contMDiffAt (e.chart.open_target.mem_nhds htarget)
  exact hinv.comp (x,t) hNZ

/-- The public same-witness packet need not retain the Prop GC04Data:
the exact original metric proves it for its existing D₀, without
replacing either the spray or the stored GC05 endpoint chart B₀. -/
theorem originalNormalArc1106_ambientSmooth_sameMetric
    (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    {z₀ : V} {D₀ : GC03Data g {z₀} e.chart.target e.chart.target} (B₀ : GC05Data D₀)
    {r w : ℝ} (h₀ : StrongNormalBall B₀ e.chart.target z₀ r w)
    (fit : pathBall g e.chart.target z₀ r ⊆ e.chart.target)
    (x b : M) (hx : x ∈ e.chart.symm '' pathBall g e.chart.target z₀ r)
    (hb : b ∈ e.chart.symm '' pathBall g e.chart.target z₀ r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ContMDiffAt (I.prod It) I ∞
      (fun q : M × ℝ => originalNormalArc1106 I G e B₀ q.1 b q.2) (x,t) := by
  have hsrc : ({z₀} : Set V) ⊆ e.chart.target := singleton_subset_iff.mpr (fit h₀.center)
  let A₀ := buildGC04 D₀ hsrc e.chart.open_target Subset.rfl
    (native_matrix_smooth I G sm e.chart e.inverse)
    (fun q hq => (native_matrix_positive I G sym pos e.chart e.inverse e.smooth q hq).det_pos.ne')
  exact originalNormalArc1106_ambientSmooth I G e A₀ B₀ h₀ fit x b hx hb t ht

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
