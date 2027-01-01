import P015FixedProductGeometry
import P015IncomingFixedProductGeometry
import P015IncomingFixedParameter
import P015OutgoingRegularSmooth
import Mathlib.Geometry.Manifold.LocalDiffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
  (I : ModelWithCorners ℝ E H) (e : OpenPartialHomeomorph Y BoundaryCoord)

theorem chart_native_smooth
    (he : ContMDiffOn I 𝓘(ℝ,BoundaryCoord) ∞ e e.source) (a : ℝ) :
    ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Model) ∞ (chart e a) (chart e a).source := by
  intro p hp
  have hb : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,BoundaryCoord) ∞
      (fun z : Y × ℝ => e z.1) p :=
    (he.contMDiffAt (e.open_source.mem_nhds hp.1)).comp p contMDiffAt_fst
  have ht : ContMDiffAt (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun z : Y × ℝ => z.2+a) p := contMDiffAt_snd.add contMDiffAt_const
  exact (hb.prodMk_space ht).contMDiffWithinAt

theorem chart_native_inverse_smooth
    (hei : ContMDiffOn 𝓘(ℝ,BoundaryCoord) I ∞ e.symm e.target) (a : ℝ) :
    ContMDiffOn 𝓘(ℝ,Model) (I.prod 𝓘(ℝ,ℝ)) ∞ (chart e a).symm (chart e a).target := by
  intro q hq
  have hb : ContMDiffAt 𝓘(ℝ,Model) I ∞
      (fun z : BoundaryCoord × ℝ => e.symm z.1) q :=
    (hei.contMDiffAt (e.open_target.mem_nhds hq.1)).comp q
      (ContinuousLinearMap.fst ℝ BoundaryCoord ℝ).contMDiff.contMDiffAt
  have ht : ContMDiffAt 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞
      (fun z : BoundaryCoord × ℝ => z.2-a) q :=
    (ContinuousLinearMap.snd ℝ BoundaryCoord ℝ).contMDiff.contMDiffAt.sub contMDiffAt_const
  exact (hb.prodMk ht).contMDiffWithinAt

/-- A literal translated finite chart, with its proven native C∞ maps. -/
def chartNativeDiffeomorph
    (he : ContMDiffOn I 𝓘(ℝ,BoundaryCoord) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ,BoundaryCoord) I ∞ e.symm e.target) (a : ℝ) :
    PartialDiffeomorph (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,Model) (Y × ℝ) Model ∞ where
  toPartialEquiv := (chart e a).toPartialEquiv
  open_source := (chart e a).open_source
  open_target := (chart e a).open_target
  contMDiffOn_toFun := chart_native_smooth I e he a
  contMDiffOn_invFun := chart_native_inverse_smooth I e hei a

theorem chartNativeDiffeomorph_same_chart
    (he : ContMDiffOn I 𝓘(ℝ,BoundaryCoord) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ,BoundaryCoord) I ∞ e.symm e.target) (a : ℝ) :
    (chartNativeDiffeomorph I e he hei a).toOpenPartialHomeomorph = chart e a := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Product

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open GG41Product

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- The selected outgoing boundary chart is a chart of the ORIGINAL native
full boundary atlas, at its stored original GC01 center. -/
theorem outgoingFixedBoundaryChart_native_smooth (i : OutgoingChartIndex x d n hn) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiffOn 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞
      (outgoingFixedBoundaryChart x d n hn i) (outgoingFixedBoundaryChart x d n hn i).source ∧
    ContMDiffOn 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞
      (outgoingFixedBoundaryChart x d n hn i).symm (outgoingFixedBoundaryChart x d n hn i).target := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  have he : outgoingFixedBoundaryChart x d n hn i ∈
      (outgoingBoundaryChartedSpace x d n hn).atlas := ⟨i.val,rfl⟩
  exact ⟨contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he),
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)⟩

theorem outgoingFixedBoundaryChart_native_inverse_smoothAt
    (i : OutgoingChartIndex x d n hn) (q : BoundaryCoord)
    (hq : q ∈ (outgoingFixedBoundaryChart x d n hn i).target) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiffAt 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord) ∞
      (outgoingFixedBoundaryChart x d n hn i).symm q := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact (outgoingFixedBoundaryChart_native_smooth x d n hn i).2.contMDiffAt
    ((outgoingFixedBoundaryChart x d n hn i).open_target.mem_nhds hq)

def outgoingCylinderChartNativeDiffeomorph (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    PartialDiffeomorph OutgoingNativeProductModel 𝓘(ℝ,GG41Product.Model)
      (OutgoingCylinder x d n) GG41Product.Model ∞ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact chartNativeDiffeomorph 𝓘(ℝ,BoundaryCoord) (outgoingFixedBoundaryChart x d n hn i)
    (outgoingFixedBoundaryChart_native_smooth x d n hn i).1
    (outgoingFixedBoundaryChart_native_smooth x d n hn i).2 a

theorem outgoingCylinderChartNativeDiffeomorph_exact
    (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    (outgoingCylinderChartNativeDiffeomorph x d n hn i a).toOpenPartialHomeomorph =
      outgoingCylinderChart x d n hn i a := rfl

/-- Both directions of every selected raw translate are C∞ in the unchanged
native outgoing product structure, including the full divisor. -/
theorem outgoingCylinderChart_native_smooth (i : OutgoingChartIndex x d n hn) (a : ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiffOn OutgoingNativeProductModel 𝓘(ℝ,GG41Product.Model) ∞
      (outgoingCylinderChart x d n hn i a) (outgoingCylinderChart x d n hn i a).source ∧
    ContMDiffOn 𝓘(ℝ,GG41Product.Model) OutgoingNativeProductModel ∞
      (outgoingCylinderChart x d n hn i a).symm (outgoingCylinderChart x d n hn i a).target := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact ⟨(outgoingCylinderChartNativeDiffeomorph x d n hn i a).contMDiffOn_toFun,
    (outgoingCylinderChartNativeDiffeomorph x d n hn i a).contMDiffOn_invFun⟩

/-- Incoming finite charts retain the original native E3 sphere model and its
explicit norm-presentation equivalence into the fixed Fin 3 coordinates. -/
theorem incomingFixedBoundaryChart_native_smooth (i : IncomingChartIndex) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ,BoundaryCoord) ∞
      (incomingFixedBoundaryChart i) (incomingFixedBoundaryChart i).source ∧
    ContMDiffOn 𝓘(ℝ,BoundaryCoord) (𝓡 3) ∞
      (incomingFixedBoundaryChart i).symm (incomingFixedBoundaryChart i).target := by
  refine ⟨?_,fun u hu => (GG41.incomingFixedBoundaryChart_inverse_smoothAt i u hu).contMDiffWithinAt⟩
  rw [incomingFixedBoundaryChart,incomingBoundaryChart_source]
  exact incomingBoundaryCoordinateEquiv.toContinuousLinearMap.contMDiff.comp_contMDiffOn
    (contMDiffOn_chart (I := 𝓡 3) (n := ∞) (x := i.val))

def incomingCylinderChartNativeDiffeomorph (i : IncomingChartIndex) (a : ℝ) :
    PartialDiffeomorph SphereTimeModel 𝓘(ℝ,GG41Product.Model)
      IncomingCylinder GG41Product.Model ∞ :=
  chartNativeDiffeomorph (𝓡 3) (incomingFixedBoundaryChart i)
    (incomingFixedBoundaryChart_native_smooth i).1 (incomingFixedBoundaryChart_native_smooth i).2 a

theorem incomingCylinderChartNativeDiffeomorph_exact (i : IncomingChartIndex) (a : ℝ) :
    (incomingCylinderChartNativeDiffeomorph i a).toOpenPartialHomeomorph = incomingCylinderChart i a := rfl

theorem incomingCylinderChart_native_smooth (i : IncomingChartIndex) (a : ℝ) :
    ContMDiffOn SphereTimeModel 𝓘(ℝ,GG41Product.Model) ∞
      (incomingCylinderChart i a) (incomingCylinderChart i a).source ∧
    ContMDiffOn 𝓘(ℝ,GG41Product.Model) SphereTimeModel ∞
      (incomingCylinderChart i a).symm (incomingCylinderChart i a).target :=
  ⟨(incomingCylinderChartNativeDiffeomorph i a).contMDiffOn_toFun,
    (incomingCylinderChartNativeDiffeomorph i a).contMDiffOn_invFun⟩

#print axioms outgoingCylinderChartNativeDiffeomorph_exact
#print axioms outgoingCylinderChart_native_smooth
#print axioms incomingCylinderChartNativeDiffeomorph_exact
#print axioms incomingCylinderChart_native_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
