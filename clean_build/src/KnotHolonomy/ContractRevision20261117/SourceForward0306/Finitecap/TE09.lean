import TE09ConstructionTrace
import TE09CenteredCharts
import TE09ActualTangent
import TE09ActualNormal

/- P018 / C0306-322. Exact original TE09 contract.
The auxiliary modules prove the material compact-preservation, regular-value,
actual tangent-frame, and literal physical-normal-frame constructions.
This canonical file defines TE09Data and constructs both original instances. -/
noncomputable section

set_option autoImplicit false
open Set Function Filter Manifold IsManifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open TE09
universe u v w
variable {M : Type u} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold 𝓘(ℝ, Plane) ∞ M] [T2Space M] [CompactSpace M]
  {E : M → Type v} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]

/-- One actual smooth section, its finite supported-translation construction, and
disjoint centered disks at exactly its own zeros. Every chart and frame remains
on the supplied original base and original dependent fibers. -/
structure TE09Data (A : OrientedBundleAtlas.{u,v,w} E) where
  sectionValue : ∀ y, E y
  smooth : A.Smooth sectionValue
  plateauCover : PlateauCover A.openCover
  construction : A.Built plateauCover
    (@Finset.univ plateauCover.Index plateauCover.finiteIndex) sectionValue
  finite_zeros : (A.ZeroSet sectionValue).Finite
  chartIndex : A.ZeroSet sectionValue → A.Index
  chart_contains : ∀ z, (z : M) ∈ (A.chart (chartIndex z)).base.source
  regular : ∀ z, Bijective
    (fderiv ℝ ((A.chart (chartIndex z)).coefficient sectionValue)
      ((A.chart (chartIndex z)).base z))
  disks : TE09LocalAnalysis.DisjointCoordinateDisks (A.ZeroSet sectionValue)
    (fun z => ((A.chart (chartIndex z)).centered z).base)

namespace TE09Data
variable {A : OrientedBundleAtlas.{u,v,w} E} (D : TE09Data A)

/-- This is definitionally the zero set of the recorded final section. -/
def Z : Set M := A.ZeroSet D.sectionValue

def zeros : Finset M := D.finite_zeros.toFinset

@[simp] theorem mem_Z (y : M) : y ∈ D.Z ↔ D.sectionValue y = 0 := Iff.rfl

@[simp] theorem mem_zeros (y : M) : y ∈ D.zeros ↔ D.sectionValue y = 0 := by
  simp only [zeros, Set.Finite.mem_toFinset, OrientedBundleAtlas.ZeroSet, mem_setOf_eq]

def centeredChart (z : D.Z) : BundleChart E :=
  (A.chart (D.chartIndex z)).centered z

@[simp] theorem centeredChart_source (z : D.Z) :
    (D.centeredChart z).base.source = (A.chart (D.chartIndex z)).base.source :=
  BundleChart.centered_source _ _

@[simp] theorem centeredChart_origin (z : D.Z) : (D.centeredChart z).base z = 0 :=
  BundleChart.centered_origin _ _

@[simp] theorem centeredChart_frame (z : D.Z) (y : M) :
    (D.centeredChart z).frame y = (A.chart (D.chartIndex z)).frame y := rfl

/-- The vertical derivative is the actual Frechet derivative of this final
section's coefficients in its recorded centered chart and unchanged frame. -/
def verticalDerivative (z : D.Z) : Plane →L[ℝ] Plane :=
  fderiv ℝ ((D.centeredChart z).coefficient D.sectionValue) 0

theorem verticalDerivative_eq (z : D.Z) :
    D.verticalDerivative z =
      fderiv ℝ ((A.chart (D.chartIndex z)).coefficient D.sectionValue)
        ((A.chart (D.chartIndex z)).base z) := by
  apply BundleChart.centered_fderiv
  exact ((D.smooth (D.chartIndex z)).contDiffAt
    ((A.chart (D.chartIndex z)).base.open_target.mem_nhds
      ((A.chart (D.chartIndex z)).base.map_source (D.chart_contains z)))).differentiableAt
        (by simp)

theorem verticalDerivative_bijective (z : D.Z) : Bijective (D.verticalDerivative z) := by
  rw [D.verticalDerivative_eq z]
  exact D.regular z

def verticalEquiv (z : D.Z) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofBijective (D.verticalDerivative z).toLinearMap
    (D.verticalDerivative_bijective z)).toContinuousLinearEquiv

@[simp] theorem verticalEquiv_is_actual (z : D.Z) :
    (D.verticalEquiv z : Plane →L[ℝ] Plane) =
      fderiv ℝ ((D.centeredChart z).coefficient D.sectionValue) 0 := by
  ext v
  rfl

theorem transverse : A.RegularOn D.sectionValue univ := by
  intro j y _ hj hz
  let z : D.Z := ⟨y, hz⟩
  let i := D.chartIndex z
  have hi := D.chart_contains z
  rw [A.derivative_change_at_zero D.smooth j i y hj hi hz]
  have hH : Bijective
      (fderiv ℝ ((A.chart j).baseChange (A.chart i)) ((A.chart j).base y)) := by
    apply (P018.TE09.affinePlane_bijective_iff_det_ne_zero _).mpr
    apply ne_of_gt
    apply A.base_change_positive j i
    refine ⟨(A.chart j).base.map_source hj, ?_⟩
    change (A.chart j).base.symm ((A.chart j).base y) ∈ (A.chart i).base.source
    rwa [(A.chart j).base.left_inv hj]
  exact ((A.chart j).change (A.chart i) y).bijective.comp ((D.regular z).comp hH)

/-- Positive changes of base coordinates and bundle frames preserve the sign
of the recorded actual derivative of the same final section. -/
theorem derivative_sign_independent (z : D.Z) (j : A.Index)
    (hj : (z : M) ∈ (A.chart j).base.source) :
    SignType.sign (D.verticalDerivative z).det =
      SignType.sign (fderiv ℝ ((A.chart j).coefficient D.sectionValue)
        ((A.chart j).base z)).det := by
  rw [D.verticalDerivative_eq]
  exact A.derivative_sign_independent D.smooth (D.chartIndex z) j z
    (D.chart_contains z) hj z.property

/-- The same sign law for any further positive differentiable coordinates and
frame, specified by their ordinary local coefficient-change equation. -/
theorem derivative_sign_in_positive_coordinates (z : D.Z)
    (g h : Plane → Plane) (B : Plane → Plane →L[ℝ] Plane)
    (hg : DifferentiableAt ℝ g (h 0)) (hh : DifferentiableAt ℝ h 0)
    (hB : DifferentiableAt ℝ B 0)
    (heq : g ∘ h =ᶠ[𝓝 (0 : Plane)]
      fun u => B u ((D.centeredChart z).coefficient D.sectionValue u))
    (hBpos : 0 < (B 0).det) (hhpos : 0 < (fderiv ℝ h 0).det) :
    SignType.sign (fderiv ℝ g (h 0)).det = SignType.sign (D.verticalDerivative z).det := by
  let a := A.chart (D.chartIndex z)
  have hf : DifferentiableAt ℝ (a.coefficient D.sectionValue) (a.base z) :=
    ((D.smooth (D.chartIndex z)).contDiffAt
      (a.base.open_target.mem_nhds (a.base.map_source (D.chart_contains z)))).differentiableAt
        (by simp)
  have hfc : DifferentiableAt ℝ ((D.centeredChart z).coefficient D.sectionValue) 0 := by
    rw [show D.centeredChart z = a.centered z from rfl, a.centered_coefficient]
    have ht : DifferentiableAt ℝ (fun u : Plane => u + a.base z) 0 :=
      differentiableAt_id.add_const _
    have hf' : DifferentiableAt ℝ (a.coefficient D.sectionValue) (0 + a.base z) := by
      simpa only [zero_add] using hf
    exact hf'.comp 0 ht
  have hz : (D.centeredChart z).coefficient D.sectionValue 0 = 0 := by
    simpa only [D.centeredChart_origin z] using
      (((D.centeredChart z).coefficient_zero_iff D.sectionValue
        (by simpa using D.chart_contains z)).mpr z.property)
  exact TE09LocalAnalysis.det_sign_of_intertwining _ _ _ _
    (TE09LocalAnalysis.zero_chart_frame_derivative _ g h B 0 hfc hg hh hB hz heq)
    hBpos hhpos

theorem positive_disk_coordinates (z : D.Z) (j : A.Index) (u : Plane)
    (hu : u ∈ (D.centeredChart z).overlap (A.chart j)) :
    0 < (fderiv ℝ ((D.centeredChart z).baseChange (A.chart j)) u).det :=
  A.centered_base_change_positive (D.chartIndex z) j z u hu

theorem positive_disk_frames (z : D.Z) (j : A.Index) (y : M)
    (hy : y ∈ (D.centeredChart z).base.source) (hj : y ∈ (A.chart j).base.source) :
    0 < ((D.centeredChart z).change (A.chart j) y : Plane →L[ℝ] Plane).det := by
  exact A.frame_change_positive (D.chartIndex z) j y (by simpa using hy) hj

def zeroDisk (z : D.Z) : Set M :=
  TE09LocalAnalysis.coordinateDisk (D.centeredChart z).base (D.disks.radius z)

theorem zeroDisk_compact (z : D.Z) : IsCompact (D.zeroDisk z) := D.disks.compact z

theorem zeroDisk_disjoint : Pairwise fun z w => Disjoint (D.zeroDisk z) (D.zeroDisk w) :=
  D.disks.disjoint

theorem zeroDisk_exact (z : D.Z) (y : M) (hy : y ∈ D.zeroDisk z) :
    D.sectionValue y = 0 ↔ y = z := D.disks.zero_exact z y hy

/-- The material constructor uses GC10, actual compact preservation, and DG09.
It requires no transverse section, Euler/Thom theorem, or generic Sard input. -/
theorem nonempty (A : OrientedBundleAtlas.{u,v,w} E) : Nonempty (TE09Data A) := by
  classical
  obtain ⟨P, s, hs, hb, hf, hr⟩ := A.exists_finite_regular_section_with_trace
  let idx : A.ZeroSet s → A.Index := fun z => Classical.choose (hr z z.property)
  have hidx : ∀ z : A.ZeroSet s, (z : M) ∈ (A.chart (idx z)).base.source ∧
      Bijective (fderiv ℝ ((A.chart (idx z)).coefficient s) ((A.chart (idx z)).base z)) :=
    fun z => Classical.choose_spec (hr z z.property)
  obtain ⟨disks⟩ := TE09LocalAnalysis.exists_disjoint_coordinate_disks
    (A.ZeroSet s) hf (fun z => ((A.chart (idx z)).centered z).base)
    (fun z => by simpa only [BundleChart.centered_source] using (hidx z).1)
    (fun z => BundleChart.centered_origin _ _)
  exact ⟨⟨s, hs, P, hb, hf, idx, fun z => (hidx z).1, fun z => (hidx z).2, disks⟩⟩

def ofAtlas (A : OrientedBundleAtlas.{u,v,w} E) : TE09Data A := Classical.choice (nonempty A)

#print axioms nonempty
#print axioms ofAtlas
#print axioms transverse
#print axioms verticalEquiv_is_actual
#print axioms derivative_sign_independent
#print axioms derivative_sign_in_positive_coordinates
#print axioms positive_disk_coordinates
#print axioms positive_disk_frames
end TE09Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open Geometry.GP01
open GP031045V2 GP031044Record GP031046 GP031047 GP031048 GP031049 GP031050 GP031051
open GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceActualTwoCapDivisor001 GP031045ReadbackV2 GP031052
open Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover Incoming809
open GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open GP031062 GP031063 Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031059 GP031065 GP031061
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (D7 : GG07Data x d n S hn)

local instance : ChartedSpace TE09.Plane (OriginalSigma x d S.completion) :=
  originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace KnotHolonomy.Dots.SharedGeometry.E4
    (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ, TE09.Plane) ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


local instance : CompactSpace (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).1

local instance : T2Space (OriginalSigma x d S.completion) :=
  GP031054.originalSigmaHausdorff x d S.completion

/-- The TE09 construction on the literal tangent fibers of the original GP03 surface. -/
def tangent : TE09Data (TE09ActualTangent.tangentAtlas x d n S hn D7) :=
  TE09Data.ofAtlas (TE09ActualTangent.tangentAtlas x d n S hn D7)

/-- The recorded final tangent section is smooth into the native tangent total space. -/
theorem tangent_smooth :
    ContMDiff 𝓘(ℝ, TE09.Plane) 𝓘(ℝ, TE09.Plane).tangent ∞
      (TE09.tangentSectionMap (tangent x d n S hn D7).sectionValue) :=
  TE09ActualTangent.tangent_section_smooth x d n S hn D7 _
    (tangent x d n S hn D7).smooth

/-- The actual inverse-frame basis on every recorded zero disk has exactly
    the original surface orientation. -/
theorem tangent_disk_positive (z : (tangent x d n S hn D7).Z)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (tangent x d n S hn D7).zeroDisk z) :
    actualSigmaRay x d S.completion (actual_same_completion x d n S) y
      (fun k => (((tangent x d n S hn D7).centeredChart z).frame y).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ k)) := by
  apply TE09ActualTangent.positive_chart_original_ray x d n S hn D7
    ((tangent x d n S hn D7).chartIndex z) y
  have h := (tangent x d n S hn D7).disks.source z hy
  rw [TE09.BundleChart.centered_source] at h
  exact h

/-- Literal consumer readback for TE10/TE11: these are the same tangent section,
    exact zeros, centered disks and actual invertible derivatives. -/
theorem tangent_consumer :
    let D := tangent x d n S hn D7
    (∀ y, y ∈ D.zeros ↔ D.sectionValue y = 0) ∧
    (∀ z : D.Z, 0 < D.disks.radius z ∧
      (D.centeredChart z).base z = 0 ∧
      Function.Bijective (D.verticalDerivative z) ∧
      (D.verticalEquiv z : TE09.Plane →L[ℝ] TE09.Plane) =
        fderiv ℝ ((D.centeredChart z).coefficient D.sectionValue) 0 ∧
      ∀ y ∈ D.zeroDisk z, D.sectionValue y = 0 ↔ y = z) ∧
    Pairwise (fun z w => Disjoint (D.zeroDisk z) (D.zeroDisk w)) := by
  dsimp only
  refine ⟨(tangent x d n S hn D7).mem_zeros, ?_, (tangent x d n S hn D7).zeroDisk_disjoint⟩
  intro z
  exact ⟨(tangent x d n S hn D7).disks.radius_pos z,
    (tangent x d n S hn D7).centeredChart_origin z,
    (tangent x d n S hn D7).verticalDerivative_bijective z,
    (tangent x d n S hn D7).verticalEquiv_is_actual z,
    (tangent x d n S hn D7).zeroDisk_exact z⟩


open GP041070 GP031067Consumer TE09PhysicalNormal TE09NormalDensity GP041073

/-- The identical TE09 construction applied to the literal physical normal quotient. -/
def normal : TE09Data (TE09ActualNormal.normalAtlas x d n S hn D7) :=
  TE09Data.ofAtlas (TE09ActualNormal.normalAtlas x d n S hn D7)

/-- The final normal section has the actual ambient tangent/image quotient as
its fiber type; no isomorphic substitute is inserted. -/
def normalSection : ∀ y : OriginalSigma x d S.completion,
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y.val ⧸
      LinearMap.range (mfderiv 𝓘(ℝ, TE09.Plane) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : OriginalSigma x d S.completion →
          ActualTwoCapAttachment x d S.completion) y).toLinearMap :=
  (normal x d n S hn D7).sectionValue

theorem normalSection_is_same :
    normalSection x d n S hn D7 = (normal x d n S hn D7).sectionValue := rfl

/-- The actual quotient-frame atlas is the smoothness atlas of this same section. -/
theorem normal_smooth :
    (TE09ActualNormal.normalAtlas x d n S hn D7).Smooth (normalSection x d n S hn D7) :=
  (normal x d n S hn D7).smooth

/-- On every recorded normal zero disk, placing any original positive tangent
basis first gives exactly the original positive ambient quotient-frame ray. -/
theorem normal_disk_positive (z : (normal x d n S hn D7).Z)
    (y : OriginalSigma x d S.completion)
    (hy : y ∈ (normal x d n S hn D7).zeroDisk z)
    (b : Module.Basis (Fin 2) ℝ TE09.Plane)
    (hb : actualSigmaRay x d S.completion (actual_same_completion x d n S) y b) :
    GP041071.positiveQuotientFrame x d S.completion y.val
      (GP041073.adaptedBasis x d n S hn D7 (GP03.actual x d n S hn D7) y b
        (TE09.LocalFrame.basis (((normal x d n S hn D7).centeredChart z).frame y))) := by
  apply TE09ActualNormal.positive_physical_quotient_frame x d n S hn D7
    ((normal x d n S hn D7).chartIndex z) y _ b hb
  have h := (normal x d n S hn D7).disks.source z hy
  rw [TE09.BundleChart.centered_source] at h
  exact h

/-- Literal consumer readback for NE02: all fields concern this same section
of the original physical quotient, including its actual centered derivative. -/
theorem normal_consumer :
    let D := normal x d n S hn D7
    (∀ y, y ∈ D.zeros ↔ normalSection x d n S hn D7 y = 0) ∧
    (∀ z : D.Z, 0 < D.disks.radius z ∧
      (D.centeredChart z).base z = 0 ∧
      Function.Bijective (D.verticalDerivative z) ∧
      (D.verticalEquiv z : TE09.Plane →L[ℝ] TE09.Plane) =
        fderiv ℝ ((D.centeredChart z).coefficient (normalSection x d n S hn D7)) 0 ∧
      ∀ y ∈ D.zeroDisk z, normalSection x d n S hn D7 y = 0 ↔ y = z) ∧
    Pairwise (fun z w => Disjoint (D.zeroDisk z) (D.zeroDisk w)) := by
  dsimp only
  refine ⟨(normal x d n S hn D7).mem_zeros, ?_, (normal x d n S hn D7).zeroDisk_disjoint⟩
  intro z
  exact ⟨(normal x d n S hn D7).disks.radius_pos z,
    (normal x d n S hn D7).centeredChart_origin z,
    (normal x d n S hn D7).verticalDerivative_bijective z,
    (normal x d n S hn D7).verticalEquiv_is_actual z,
    (normal x d n S hn D7).zeroDisk_exact z⟩


end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open Geometry.GP01
open GP031045V2 GP031044Record GP031046 GP031047 GP031048 GP031049 GP031050 GP031051
open GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
open SourceActualTwoCapDivisor001 GP031045ReadbackV2 GP031052
open Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover Incoming809
open GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open GP031062 GP031063 Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031059 GP031065 GP031061
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (D7 : GG07Data x d n S hn)

local instance : ChartedSpace TE09.Plane (OriginalSigma x d S.completion) :=
  originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace KnotHolonomy.Dots.SharedGeometry.E4
    (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
local instance : IsManifold 𝓘(ℝ, TE09.Plane) ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


local instance : CompactSpace (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).1

local instance : T2Space (OriginalSigma x d S.completion) :=
  GP031054.originalSigmaHausdorff x d S.completion


/-- The complete P018 output on both original bundles, constructed on the same
original surface and original input tuple, without any additional hypothesis. -/
def actual :
    TE09Data (TE09ActualTangent.tangentAtlas x d n S hn D7) ×
      TE09Data (TE09ActualNormal.normalAtlas x d n S hn D7) :=
  ⟨TE09Applications.tangent x d n S hn D7, TE09Applications.normal x d n S hn D7⟩

@[simp] theorem actual_tangent :
    (actual x d n S hn D7).1 = TE09Applications.tangent x d n S hn D7 := rfl

@[simp] theorem actual_normal :
    (actual x d n S hn D7).2 = TE09Applications.normal x d n S hn D7 := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09.actual
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.tangent_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.tangent_disk_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.tangent_consumer
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.normal_smooth
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.normalSection_is_same
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.normal_disk_positive
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.TE09Applications.normal_consumer
