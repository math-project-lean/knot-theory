import P043RotationOrdinarySmooth
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The true normalized ordinary parameter as an actual partial
smooth diffeomorphism into the unchanged original regular complement. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinaryParameter
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 GG08Reentry1032
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
local notation "L" => retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)

def parameter : letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ASDGeometry.Complement S.completion) ∞ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact (L).symm.toDiffeomorph.toPartialDiffeomorph.trans (ordinary1032Parameter x d n S q a)

theorem parameter_value (z : E4) :
    parameter x d n S q a z=ordinaryPoint x d S q a z := rfl

theorem parameter_source (β : ℝ) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) :
    z∈(parameter x d n S q a).source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  refine ⟨mem_univ _,?_⟩
  exact ordinary1032_source x d n S q a _ hz.1

def tangent (β : ℝ) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) :
    E4≃L[ℝ]E4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact ((parameter x d n S q a).isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
    (parameter_source x d n S q a β z hz)).mfderivToContinuousLinearEquiv (by simp)

theorem tangent_value (β : ℝ) (z : E4)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    tangent x d n S q a β z hz v=mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinaryParameter
