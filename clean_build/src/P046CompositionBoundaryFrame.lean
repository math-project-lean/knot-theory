import P046CompositionBoundaryAdjoint
import P046CompositionBoundaryFourier
import BoundaryPhysicalFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators

namespace P046.BoundaryExteriorCoordinates
open P046.ExteriorSymbol
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem readout_smooth {U : Set X} (b : X → Module.Basis (Fin 3) ℝ E)
    (hb : ∀ j, ContDiffOn ℝ ∞ (fun z => b z j) U)
    (form : Graded (E := E) (V := V)) :
    ContDiffOn ℝ ∞ (fun z => readout (b z) form) U := by
  apply contDiffOn_pi.mpr
  intro j
  fin_cases j
  · exact contDiffOn_const
  · change ContDiffOn ℝ ∞ (fun z => form 1 ![b z 0]) U
    apply (form 1).toContinuousMultilinearMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact hb 0
  · change ContDiffOn ℝ ∞ (fun z => form 1 ![b z 1]) U
    apply (form 1).toContinuousMultilinearMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact hb 1
  · change ContDiffOn ℝ ∞ (fun z => form 1 ![b z 2]) U
    apply (form 1).toContinuousMultilinearMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact hb 2
  · change ContDiffOn ℝ ∞ (fun z => form 2 ![b z 1,b z 2]) U
    apply (form 2).toContinuousMultilinearMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact hb 1
    · exact hb 2
  · change ContDiffOn ℝ ∞ (fun z => form 2 ![b z 2,b z 0]) U
    apply (form 2).toContinuousMultilinearMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact hb 2
    · exact hb 0
  · change ContDiffOn ℝ ∞ (fun z => form 2 ![b z 0,b z 1]) U
    apply (form 2).toContinuousMultilinearMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact hb 0
    · exact hb 1
  · change ContDiffOn ℝ ∞ (fun z => form 3 (b z)) U
    exact (form 3).toContinuousMultilinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hb)

end P046.BoundaryExteriorCoordinates

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open P038Geometry P037OriginalFlat P046.ExteriorSymbol
open P046.BoundaryExteriorCoordinates
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "g" => BoundaryActualMetric.metric S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor

/-- Fixed coordinates use the same original physical fibre and the literal
Euclidean coordinate basis; they are used only to differentiate sections. -/
def fixedCoordinates :
    ActualGraded x d S hS hAb anchor side ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 24) :=
  ((exteriorEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).trans
    (LinearEquiv.piCongrRight (fun _ : Fin 8 =>
      (originalColour x d S hS hAb anchor).toLinearEquiv))).trans
    (flattenEuclidean 8 3).toLinearEquiv

/-- Smooth change from the actual fixed original tensors to the actual
metric exterior frame, with all degrees retained. -/
def fullFrame (i : (A).Chart) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) ≃L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  ((fixedCoordinates x d S hS hAb anchor side).symm.trans
    (physicalCoordinates x d S hS hAb anchor side i z)).toContinuousLinearEquiv

theorem fullFrame_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (fun z => (fullFrame x d S hS hAb anchor side i z).toContinuousLinearMap)
      ((A).domain i) := by
  apply contDiffOn_clm_apply.mpr
  intro a
  change ContDiffOn ℝ ∞ (fun z => flattenEuclidean 8 3 (fun j => originalColour x d S hS hAb anchor
    (readout (actualTangentBasis g i z) ((fixedCoordinates x d S hS hAb anchor side).symm a) j)))
    ((A).domain i)
  apply (flattenEuclidean 8 3).contDiff.comp_contDiffOn
  apply (ContinuousLinearEquiv.piCongrRight (fun _ : Fin 8 =>
    (originalColour x d S hS hAb anchor).toContinuousLinearEquiv)).contDiff.comp_contDiffOn
  exact readout_smooth (fun z => actualTangentBasis g i z)
    (boundaryTangentBasis_smooth x d S hS side i) _

theorem fullFrame_inverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (fun z => (fullFrame x d S hS hAb anchor side i z).symm.toContinuousLinearMap)
      ((A).domain i) := by
  intro z hz
  have h := (contDiffAt_map_inverse (fullFrame x d S hS hAb anchor side i z)).comp_contDiffWithinAt z
    (fullFrame_smooth x d S hS hAb anchor side i z hz)
  have he : (ContinuousLinearMap.inverse ∘
      (fun y => (fullFrame x d S hS hAb anchor side i y).toContinuousLinearMap)) =
      (fun y => (fullFrame x d S hS hAb anchor side i y).symm.toContinuousLinearMap) := by
    funext y
    exact ContinuousLinearMap.inverse_equiv (fullFrame x d S hS hAb anchor side i y)
  rwa [he] at h

def fullNormalization (i : (A).Chart) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  P038.BoundaryPhysicalFrames.halfDensity S hS side i z •
    (fullFrame x d S hS hAb anchor side i z).toContinuousLinearMap

def fullNormalizationInverse (i : (A).Chart) (z : (A).Model) :
    EuclideanSpace ℝ (Fin 24) →L[ℝ] EuclideanSpace ℝ (Fin 24) :=
  (P038.BoundaryPhysicalFrames.halfDensity S hS side i z)⁻¹ •
    (fullFrame x d S hS hAb anchor side i z).symm.toContinuousLinearMap

theorem fullNormalization_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (fullNormalization x d S hS hAb anchor side i) ((A).domain i) :=
  (P038.BoundaryPhysicalFrames.halfDensity_smooth S hS side i).smul
    (fullFrame_smooth x d S hS hAb anchor side i)

theorem fullNormalizationInverse_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (fullNormalizationInverse x d S hS hAb anchor side i) ((A).domain i) :=
  ((P038.BoundaryPhysicalFrames.halfDensity_smooth S hS side i).inv
    (fun z hz => (P038.BoundaryPhysicalFrames.halfDensity_positive S hS side i z hz).ne')).smul
    (fullFrame_inverse_smooth x d S hS hAb anchor side i)

theorem fullNormalization_inverse (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (a : EuclideanSpace ℝ (Fin 24)) :
    fullNormalization x d S hS hAb anchor side i z
      (fullNormalizationInverse x d S hS hAb anchor side i z a) = a := by
  let h : ℝ := P038.BoundaryPhysicalFrames.halfDensity S hS side i z
  have hh : h ≠ 0 := (P038.BoundaryPhysicalFrames.halfDensity_positive S hS side i z hz).ne'
  change h • (fullFrame x d S hS hAb anchor side i z)
    (h⁻¹ • (fullFrame x d S hS hAb anchor side i z).symm a) = a
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hh, one_smul]

theorem inverse_fullNormalization (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (a : EuclideanSpace ℝ (Fin 24)) :
    fullNormalizationInverse x d S hS hAb anchor side i z
      (fullNormalization x d S hS hAb anchor side i z a) = a := by
  let h : ℝ := P038.BoundaryPhysicalFrames.halfDensity S hS side i z
  have hh : h ≠ 0 := (P038.BoundaryPhysicalFrames.halfDensity_positive S hS side i z hz).ne'
  change h⁻¹ • (fullFrame x d S hS hAb anchor side i z).symm
    (h • (fullFrame x d S hS hAb anchor side i z) a) = a
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hh, one_smul]

/-- Exact original boundary-density norm identity for every physical
0-,1-,2-,3-form coefficient, not merely an abstract equivalent norm. -/
theorem fullNormalization_norm_sq (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (a : EuclideanSpace ℝ (Fin 24)) :
    ‖fullNormalization x d S hS hAb anchor side i z a‖ ^ 2 =
      P038.BoundaryPhysicalFrames.density S hS side i z *
        ∑ j : Fin 8, ‖readout (actualTangentBasis g i z)
          ((fixedCoordinates x d S hS hAb anchor side).symm a) j‖ ^ 2 := by
  change ‖P038.BoundaryPhysicalFrames.halfDensity S hS side i z •
    physicalCoordinates x d S hS hAb anchor side i z
      ((fixedCoordinates x d S hS hAb anchor side).symm a)‖ ^ 2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    P038.BoundaryPhysicalFrames.halfDensity,
    Real.sq_sqrt (P038.BoundaryPhysicalFrames.density_positive S hS side i z hz).le,
    physicalCoordinates_norm_sq]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046RD02
