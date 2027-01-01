import K036TargetReadbacks
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037OriginalCalibratedCopyData
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P053N12OriginalCoreDefect
import RegularDetection
import OrdinaryStar
import CylinderRanks
import AllRanks
import CylinderHodgeInverse
import K036PhysicalMixed
import CapSupport
import CanonicalOutput
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace Knot036.SelectedOutput
open Knot036.Return
open KnotHolonomy.ContractRevision20261117.SourceForward0306 P043OriginalOrdinaryHodge
open P037PairedSourceMetric P037SameWitness P043RotationOrdinaryDescent
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open P026Hodge P037Hodge P037BandFields P030ExactHodge P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain) (z : E4)
  (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z∈
    (retained949RegularChart x d n S q).domain)
local notation "P" => ordinaryPoint x d S q a z
local notation "T" => ordinaryOriginalTangent x d n S q a z hz


variable (hn : 0<n) (hS : S.GeometryConditions) (anchor : Circle)
  (w : Paired x d n S hn anchor)
local notation "jᵒ" => P043RotationOrdinaryDescent.index x d n S q a
local notation "g₀" => sourceTensor x d n S hn anchor w hS (jᵒ) z

theorem alternating_of_chart
    (Y : TangentSpace (𝓡 4) P [×2]→L[ℝ] Fiber S.bundle P)
    (B : E4 [⋀^Fin 2]→L[ℝ] AdjointModel)
    (hy : ∀ v : Fin 2 → E4, (actualOriginalFrame S.bundle P).symm
        (Y (fun j => T (v j))) = B v) :
    ∃ A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ] Fiber S.bundle P,
      Y = A.toContinuousMultilinearMap ∧ pull x d n S q a z hz A = B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have h : ∀ v : Fin 2 → TangentSpace (𝓡 4) P, v 0 = v 1 → Y v = 0 := by
    intro v hv
    have h0 := hy (fun j => (T).symm (v j))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h0
    apply (actualOriginalFrame S.bundle P).symm.injective
    rw [map_zero,h0]
    exact diagonal_zero B (T).symm v hv
  obtain ⟨A,hA⟩ := exists_alt Y h
  refine ⟨A,hA,?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hA] at hy
  exact hy v

include hz in
theorem sd_of_chart (hv : z ∈ (retained809OrdinaryNormalizedChart x d n S w.B.D.charts.beta q a).domain)
    (Y : TangentSpace (𝓡 4) P [×2]→L[ℝ] Fiber S.bundle P)
    (B : E4 [⋀^Fin 2]→L[ℝ] AdjointModel)
    (hb : calibratedHodge nativeBasis (g₀) 1 B = B)
    (c : ℝ)
    (hy : letI := S.completion.ambientCharts
          letI := S.completion.ambientManifold
          letI := S.completion.ambientT2
          ∀ v : Fin 2 → E4, (actualOriginalFrame S.bundle P).symm
            (Y (fun j => mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z (v j))) = c • B v) :
    ∃ A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ] Fiber S.bundle P,
      Y = A.toContinuousMultilinearMap ∧ hodgeAt S.completion S.metricData.metric P A = A := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have ht : ∀ v : Fin 2 → E4, (actualOriginalFrame S.bundle P).symm
        (Y (fun j => T (v j))) = (c • B) v := by
    intro v
    simp only [P043OriginalOrdinaryHodge.tangent_read x d n S q a z hz]
    exact hy v
  obtain ⟨A,hA,h'⟩ := alternating_of_chart x d n S q a z hz Y (c • B) ht
  refine ⟨A,hA,ordinary_inverse x d n S q a z hz hn hS anchor w hv A ?_⟩
  rw [h']
  exact P043CoreCapCylinderPositiveHodge.selfDual_smul _ _ _ hb

#print axioms alternating_of_chart
#print axioms sd_of_chart
end Knot036.SelectedOutput
end
