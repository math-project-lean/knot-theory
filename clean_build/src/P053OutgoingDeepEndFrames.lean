import P053OriginalDeepEndGeometry
import P053OriginalEndFrameTransport

import P053OutgoingDeepEndFrameValues

/- Checked reference-cover and original frame readbacks are isolated in the preceding module. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open Geometry.GG20 Geometry.GG22 Geometry.GG24 Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open Geometry.GG41Original Geometry.GG41Product P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness P037BandPoints P053OriginalDeepEnd
open KnotHolonomy.ContractRevision20261125.P003 BoundaryEndColour BoundaryConnectionRestriction
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace


universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

variable (pos : PositiveNormalConvention S)
section Parameter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : E → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (z : E)
  (hp : ContinuousAt p z)

#check "P053OutgoingDeepEndFibreSmooth_globalFrame_smoothAt_BEGIN"



include pos hp in
theorem globalFrame_smoothAt :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,E) (𝓡 4) ∞ (fun y => outgoingSourcePoint x d n S (p y)) z →
    ContDiffAt ℝ ∞
      (fun y => (globalFrame x d n S hn anchor w hS hAb (p y)).toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP
  have he := (outgoingCover_continuous x d n S hn anchor w).continuousAt.comp hp
  have hs := P026OutgoingGlobal.isometry_smoothAt x d S hS hAb anchor pos (P026OriginalContext.originalD20 x d n S anchor)
    (fun y => outgoingCover x d n S hn anchor w (p y)) z he
    (by simpa only [P026OutgoingGlobal.point,outgoingCover_point] using hP)
  simpa only [globalFrame_eq_original] using hs

#check "P053OutgoingDeepEndFibreSmooth_globalFrame_product_smoothAt_BEGIN"



include pos in
theorem globalFrame_product_smoothAt
    (hparameter : ContMDiffAt 𝓘(ℝ,E) OutgoingNativeProductModel ∞ p z) :
    ContDiffAt ℝ ∞
      (fun y => (globalFrame x d n S hn anchor w hS hAb (p y)).toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact globalFrame_smoothAt x d n S hn anchor w hS hAb pos p z hparameter.continuousAt
    ((outgoingSourcePoint_smooth x d n hn S).contMDiffAt.comp z hparameter)

#check "P053OutgoingDeepEndFibreSmooth_globalFrame_inverse_smoothAt_BEGIN"



include pos hp in
theorem globalFrame_inverse_smoothAt :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,E) (𝓡 4) ∞ (fun y => outgoingSourcePoint x d n S (p y)) z →
    ContDiffAt ℝ ∞
      (fun y => (globalFrame x d n S hn anchor w hS hAb (p y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP
  have he := (outgoingCover_continuous x d n S hn anchor w).continuousAt.comp hp
  have hs := P026OutgoingGlobal.inverse_smoothAt x d S hS hAb anchor pos (P026OriginalContext.originalD20 x d n S anchor)
    (fun y => outgoingCover x d n S hn anchor w (p y)) z he
    (by simpa only [P026OutgoingGlobal.point,outgoingCover_point] using hP)
  simpa only [globalFrame_eq_original] using hs

#check "P053OutgoingDeepEndFibreSmooth_globalFrame_product_inverse_smoothAt_BEGIN"



include pos in
theorem globalFrame_product_inverse_smoothAt
    (hparameter : ContMDiffAt 𝓘(ℝ,E) OutgoingNativeProductModel ∞ p z) :
    ContDiffAt ℝ ∞
      (fun y => (globalFrame x d n S hn anchor w hS hAb (p y)).symm.toContinuousLinearEquiv.toContinuousLinearMap) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact globalFrame_inverse_smoothAt x d n S hn anchor w hS hAb pos p z hparameter.continuousAt
    ((outgoingSourcePoint_smooth x d n hn S).contMDiffAt.comp z hparameter)
end Parameter

#print axioms referenceBand_end_coordinates
#print axioms globalFrame_eq_original
#print axioms globalFrame_smoothAt
#print axioms globalFrame_inverse_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section

/- Original source: P053OutgoingDeepEndFibreParallel.lean. Public names and proof bodies preserved. -/
#check "P053OutgoingDeepEndFibreParallel_IMPORTS_READY"

/-! The outgoing deep-time fibre obeys the actual original reference
connection in every tangent direction.  Parallelism is obtained from the
same GG24 cover frame via P026; no connection equation is a supplied field. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors ASDNormalConventions
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeCoverCoefficientCurvature PositiveWeightSupply
open Geometry.GG41Original Geometry.GG41Product P026Ordinary
open P037OriginalProduct P037OriginalFlat P037SameWitness

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0 < n)
  (anchor : Circle) (w : Paired x d n S hn anchor) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (pos : PositiveNormalConvention S)

attribute [local instance] outgoingDeepBoundaryCharts outgoingDeepBoundarySmooth

section Parameter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (p : E → outgoingRegularBoundaryOpen x d n × Completion.PositiveTime) (z : E)

#check "P053OutgoingDeepEndFibreParallel_globalFrame_parallel_along_BEGIN"



include pos in
theorem globalFrame_parallel_along (hp : ContinuousAt p z) (ht : 1 < (p z).2.val)
    (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffAt 𝓘(ℝ,E) (𝓡 4) ∞ (fun y => outgoingSourcePoint x d n S (p y)) z →
    ∀ v : E,
    fderiv ℝ (fun y => globalFrame x d n S hn anchor w hS hAb (p y) A) z v +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
        (outgoingSourcePoint x d n S (p z))
        (mfderiv 𝓘(ℝ,E) (𝓡 4) (fun y => outgoingSourcePoint x d n S (p y)) z v)
        (globalFrame x d n S hn anchor w hS hAb (p z) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hP v
  have he := (outgoingCover_continuous x d n S hn anchor w).continuousAt.comp hp
  have htime : 1 < actualAttachedTime d.disk
      (P026OutgoingGlobal.point x d S (outgoingCover x d n S hn anchor w (p z))).val := by
    rw [show P026OutgoingGlobal.point x d S (outgoingCover x d n S hn anchor w (p z)) =
      outgoingSourcePoint x d n S (p z) from outgoingCover_point x d n S hn anchor w (p z),
      outgoingSourcePoint_time]
    exact ht
  have h := P026OutgoingGlobal.parallel_along x d S hS hAb anchor pos (P026OriginalContext.originalD20 x d n S anchor)
    (fun y => outgoingCover x d n S hn anchor w (p y)) z he htime A
    (by simpa only [P026OutgoingGlobal.point,outgoingCover_point] using hP) v
  let P₀ : E → Complement S.completion :=
    fun y => (outgoingCover x d n S hn anchor w (p y)).val.2.val
  let P : E → Complement S.completion := fun y => outgoingSourcePoint x d n S (p y)
  have he : P₀ = P := funext (fun y => outgoingCover_point x d n S hn anchor w (p y))
  change fderiv ℝ (fun y => globalFrame x d n S hn anchor w hS hAb (p y) A) z v +
    actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (P₀ z)
      (mfderiv 𝓘(ℝ,E) (𝓡 4) P₀ z v)
      (globalFrame x d n S hn anchor w hS hAb (p z) A) = 0 at h
  rw [he] at h
  exact h

#check "P053OutgoingDeepEndFibreParallel_globalFrame_product_parallel_BEGIN"



include pos in
theorem globalFrame_product_parallel
    (hparameter : ContMDiffAt 𝓘(ℝ,E) OutgoingNativeProductModel ∞ p z)
    (ht : 1 < (p z).2.val) (A : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ v : E,
    fderiv ℝ (fun y => globalFrame x d n S hn anchor w hS hAb (p y) A) z v +
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint
        (outgoingSourcePoint x d n S (p z))
        (mfderiv 𝓘(ℝ,E) (𝓡 4) (fun y => outgoingSourcePoint x d n S (p y)) z v)
        (globalFrame x d n S hn anchor w hS hAb (p z) A) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact globalFrame_parallel_along x d n S hn anchor w hS hAb pos p z
    hparameter.continuousAt ht A
    ((outgoingSourcePoint_smooth x d n hn S).contMDiffAt.comp z hparameter)
end Parameter

#print axioms globalFrame_parallel_along
#print axioms globalFrame_product_parallel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053OutgoingDeepEnd

end -- original top-level noncomputable section

