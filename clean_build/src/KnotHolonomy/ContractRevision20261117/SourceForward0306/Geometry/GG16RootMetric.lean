import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16ParallelFrame
import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG13Physical
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The ORIGINAL diagonal generator; no rescaling of H. -/
def originalNativeH : AdjointModel := nativeHilbertEquiv.symm (SU2HilbertTrace.diagonal 1)

/-- Exact adopted056 LOWER coordinate; no new fibre or norm is introduced. -/
def originalNativeLowerRoot (a : ℂ) : AdjointModel := nativeHilbertEquiv.symm (lowerRoot a)

/-- ONE fixed original unit lower root, used for every subsequent transport. -/
def originalNativeUnitRoot : AdjointModel := originalNativeLowerRoot 1

theorem originalNativeH_matrix : modelMatrix originalNativeH = H := by
  rw [← toMatrix_nativeHilbertEquiv]
  simp only [originalNativeH,LinearEquiv.apply_symm_apply]
  rw [toMatrix_diagonal]
  simp

theorem originalNativeLowerRoot_norm (a : ℂ) : ‖originalNativeLowerRoot a‖ = ‖a‖ := by
  rw [← nativeHilbertEquiv_norm]
  simp [originalNativeLowerRoot,lowerRoot,rootFlip]

theorem originalNativeUnitRoot_norm : ‖originalNativeUnitRoot‖ = 1 := by
  simpa only [originalNativeUnitRoot,norm_one] using originalNativeLowerRoot_norm 1

theorem originalNativeUnitRoot_ne_zero : originalNativeUnitRoot ≠ 0 := by
  intro h
  have hn := originalNativeUnitRoot_norm
  rw [h,norm_zero] at hn
  norm_num at hn

theorem originalNativeLowerRoot_orthogonal (a : ℂ) :
    inner ℝ originalNativeH (originalNativeLowerRoot a) = 0 := by
  rw [← nativeHilbertEquiv_inner]
  simp only [originalNativeH,originalNativeLowerRoot,LinearEquiv.apply_symm_apply,lowerRoot]
  exact diagonal_root_orthogonal 1 (rootFlip a)

theorem originalNativeLowerRoot_lower_entry (a : ℂ) :
    modelMatrix (originalNativeLowerRoot a) 1 0 = a := by
  rw [← toMatrix_nativeHilbertEquiv]
  simp only [originalNativeLowerRoot,LinearEquiv.apply_symm_apply,lowerRoot]
  rw [toMatrix_root]
  simp [rootFlip,X]

theorem originalNativeLowerRoot_upper_entry (a : ℂ) :
    modelMatrix (originalNativeLowerRoot a) 0 1 = -star a := by
  rw [← toMatrix_nativeHilbertEquiv]
  simp only [originalNativeLowerRoot,LinearEquiv.apply_symm_apply,lowerRoot]
  rw [toMatrix_root]
  simp [rootFlip,X]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)

theorem actual_transport_original_unitRoot_norm (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    ‖actualFlatMetricFrame S hS hAb p z hz x hx originalNativeUnitRoot‖ = 1 := by
  rw [(actualFlatMetricFrame S hS hAb p z hz x hx).norm_map,originalNativeUnitRoot_norm]

theorem actual_transport_original_Cartan_root_orthogonal (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) :
    inner ℝ (actualFlatMetricFrame S hS hAb p z hz x hx originalNativeH)
      (actualFlatMetricFrame S hS hAb p z hz x hx originalNativeUnitRoot) = 0 := by
  rw [(actualFlatMetricFrame S hS hAb p z hz x hx).inner_map_map]
  exact originalNativeLowerRoot_orthogonal 1

theorem actual_original_unitRoot_parallel (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)) (v : Model 4) :
    fderiv ℝ (fun y => actualLocalColourField S hS p z y originalNativeUnitRoot) x v +
      actualReferenceCoverCoefficients S hS p x v
        (actualLocalColourField S hS p z x originalNativeUnitRoot) = 0 :=
  actualFlatMetricVector_parallel S hS hAb p z hz x hx v originalNativeUnitRoot

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeH_matrix
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeUnitRoot_norm
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeLowerRoot_lower_entry
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.actual_original_unitRoot_parallel
