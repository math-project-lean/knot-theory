import P037DiffeomorphicNativeAtlas
import P015FiniteNativeAtlasBridge

/-! Literal full-native 3D boundary and 4D cylinder atlases, formed from the
accepted original finite P015 charts. All raw real translations are retained.
The only coordinate change is the already established native linear norm
presentation. This file constructs actual atlases, not an assumed manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open GG41Original GG41Product GG41ProductMeasure P037NativeAtlas
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Every original outgoing finite boundary chart, in the native E3 model. -/
def outgoingBoundaryChartE3 (i : OutgoingChartIndex x d n hn) :
    letI := outgoingBoundaryChartedSpace x d n hn
    PartialDiffeomorph 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,NativeE 3)
      (OutgoingBoundary x d n) (NativeE 3) ∞ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  let e : PartialDiffeomorph 𝓘(ℝ,BoundaryCoord) 𝓘(ℝ,BoundaryCoord)
      (OutgoingBoundary x d n) BoundaryCoord ∞ := {
    toPartialEquiv := (outgoingFixedBoundaryChart x d n hn i).toPartialEquiv
    open_source := (outgoingFixedBoundaryChart x d n hn i).open_source
    open_target := (outgoingFixedBoundaryChart x d n hn i).open_target
    contMDiffOn_toFun := (outgoingFixedBoundaryChart_native_smooth x d n hn i).1
    contMDiffOn_invFun := (outgoingFixedBoundaryChart_native_smooth x d n hn i).2 }
  exact recoordinateChart 𝓘(ℝ,BoundaryCoord) incomingBoundaryCoordinateEquiv.symm e

theorem outgoingBoundaryChartE3_source (i : OutgoingChartIndex x d n hn) :
    letI := outgoingBoundaryChartedSpace x d n hn
    (outgoingBoundaryChartE3 x d n hn i).source =
      (outgoingFixedBoundaryChart x d n hn i).source := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact recoordinateChart_source _ _ _

def outgoingBoundaryNativeAtlas : NativeAtlasData (OutgoingBoundary x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  apply ofDiffeomorphicCover 𝓘(ℝ,BoundaryCoord) (outgoingBoundaryChartE3 x d n hn)
  intro p
  obtain ⟨i, hi⟩ := outgoingFixedBoundaryChart_cover x d n hn p
  exact ⟨i, (outgoingBoundaryChartE3_source x d n hn i).symm ▸ hi⟩

/-- The actual incoming boundary is the original native UnitS3. -/
def incomingBoundaryChartE3 (i : IncomingChartIndex) :
    PartialDiffeomorph (𝓡 3) 𝓘(ℝ,NativeE 3)
      IncomingBoundary (NativeE 3) ∞ :=
  recoordinateChart (𝓡 3) incomingBoundaryCoordinateEquiv.symm {
    toPartialEquiv := (incomingFixedBoundaryChart i).toPartialEquiv
    open_source := (incomingFixedBoundaryChart i).open_source
    open_target := (incomingFixedBoundaryChart i).open_target
    contMDiffOn_toFun := (incomingFixedBoundaryChart_native_smooth i).1
    contMDiffOn_invFun := (incomingFixedBoundaryChart_native_smooth i).2 }

theorem incomingBoundaryChartE3_source (i : IncomingChartIndex) :
    (incomingBoundaryChartE3 i).source = (incomingFixedBoundaryChart i).source :=
  recoordinateChart_source _ _ _

def incomingBoundaryNativeAtlas : NativeAtlasData IncomingBoundary :=
  ofDiffeomorphicCover (𝓡 3) incomingBoundaryChartE3 (fun p => by
    obtain ⟨i, hi⟩ := incomingFixedBoundaryChart_cover p
    exact ⟨i, (incomingBoundaryChartE3_source i).symm ▸ hi⟩)

/-- The exact original outgoing finite chart at every raw real translate. -/
def outgoingCylinderChartE4 (ia : OutgoingChartIndex x d n hn × ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    PartialDiffeomorph OutgoingNativeProductModel 𝓘(ℝ,NativeE 4)
      (OutgoingCylinder x d n) (NativeE 4) ∞ := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact recoordinateChart OutgoingNativeProductModel originalProductCoordinates.symm
    (outgoingCylinderChartNativeDiffeomorph x d n hn ia.1 ia.2)

theorem outgoingCylinderChartE4_source (ia : OutgoingChartIndex x d n hn × ℝ) :
    letI := outgoingBoundaryChartedSpace x d n hn
    (outgoingCylinderChartE4 x d n hn ia).source =
      (outgoingCylinderChart x d n hn ia.1 ia.2).source := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact recoordinateChart_source _ _ _

def outgoingCylinderNativeAtlas : NativeAtlasData (OutgoingCylinder x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  apply ofDiffeomorphicCover OutgoingNativeProductModel (outgoingCylinderChartE4 x d n hn)
  intro p
  obtain ⟨i, hi⟩ := outgoingCylinderChart_cover x d n hn (fun _ => 0) p
  exact ⟨(i,0), (outgoingCylinderChartE4_source x d n hn (i,0)).symm ▸ hi⟩

def incomingCylinderChartE4 (ia : IncomingChartIndex × ℝ) :
    PartialDiffeomorph SphereTimeModel 𝓘(ℝ,NativeE 4)
      IncomingCylinder (NativeE 4) ∞ :=
  recoordinateChart SphereTimeModel originalProductCoordinates.symm
    (incomingCylinderChartNativeDiffeomorph ia.1 ia.2)

theorem incomingCylinderChartE4_source (ia : IncomingChartIndex × ℝ) :
    (incomingCylinderChartE4 ia).source = (incomingCylinderChart ia.1 ia.2).source :=
  recoordinateChart_source _ _ _

def incomingCylinderNativeAtlas : NativeAtlasData IncomingCylinder :=
  ofDiffeomorphicCover SphereTimeModel incomingCylinderChartE4 (fun p => by
    obtain ⟨i, hi⟩ := incomingFixedBoundaryChart_cover p.1
    refine ⟨(i,0), ?_⟩
    rw [incomingCylinderChartE4_source]
    exact ⟨hi, Set.mem_univ _⟩)

theorem outgoingCylinderNativeAtlas_dimension :
    (outgoingCylinderNativeAtlas x d n hn).dimension = 4 := rfl

theorem incomingCylinderNativeAtlas_dimension :
    incomingCylinderNativeAtlas.dimension = 4 := rfl

theorem outgoingBoundaryNativeAtlas_dimension :
    (outgoingBoundaryNativeAtlas x d n hn).dimension = 3 := rfl

theorem incomingBoundaryNativeAtlas_dimension :
    incomingBoundaryNativeAtlas.dimension = 3 := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037ActualNative
