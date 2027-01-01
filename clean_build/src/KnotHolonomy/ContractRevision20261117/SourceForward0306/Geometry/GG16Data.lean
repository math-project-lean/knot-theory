import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16RootTransport
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16Orientation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG13 Geometry.GG14 Geometry.GG15Transport Geometry.GG16
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Actual original local metric-Lie frame. Every field is produced below from
S,hS,hAb; no desired frame or preservation premise is a SOURCE input. The
original fibre volume is the literal 3-coordinate determinant, not a base
four-orientation. Original H is unscaled and the root convention is lower056. -/
structure GG16Data (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
    (z : Model 4) (hz : z ∈ actualStrictTail S p) where
  radius_positive : 0 < actualFlatMetricRadius S hS hAb p z hz
  frame : ∀ x (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz)),
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel
  actual_frame : ∀ x hx, frame x hx = actualFlatMetricFrame S hS hAb p z hz x hx
  field_smooth : ContDiffOn ℝ ∞ (actualLocalColourField S hS p z)
    (fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
  initial_value : ∀ a, actualLocalColourField S hS p z z a = a
  parallel : ∀ x hx v a,
    fderiv ℝ (fun y => actualLocalColourField S hS p z y a) x v +
      actualReferenceCoverCoefficients S hS p x v (frame x hx a) = 0
  metric : ∀ x hx a b, inner ℝ (frame x hx a) (frame x hx b) = inner ℝ a b
  bracket : ∀ x hx a b, frame x hx (actualModelBracket a b) =
    actualModelBracket (frame x hx a) (frame x hx b)
  backwards : ∀ x hx a, (frame x hx).symm a =
    nativeBackwardFourCoordinateFrame S hS p z x (ContinuousLinearEquiv.refl ℝ AdjointModel) a
  inverse_bracket : ∀ x hx a b, (frame x hx).symm (actualModelBracket a b) =
    actualModelBracket ((frame x hx).symm a) ((frame x hx).symm b)
  volume : ∀ x hx a b c, originalNativeVolume (frame x hx a) (frame x hx b) (frame x hx c) =
    originalNativeVolume a b c
  root_unit : ‖originalNativeUnitRoot‖ = 1
  root_original_lower : ∀ a, originalNativeLowerRoot a =
    KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification.nativeHilbertEquiv.symm
      (Geometry.GG13Physical.lowerRoot a)
  root_orthogonal : inner ℝ originalNativeH originalNativeUnitRoot = 0
  root_J : ∀ a, originalNativeJroot (originalNativeLowerRoot a) = originalNativeLowerRoot (Complex.I*a)
  J_intertwines : ∀ x hx a,
    (-1/2 : ℝ) • actualModelBracket (frame x hx originalNativeH) (frame x hx a) =
      frame x hx (originalNativeJroot a)
  root_plane : ∀ x hx a, inner ℝ (frame x hx originalNativeH) a = 0 ↔
    ∃ c : ℂ, a = frame x hx (originalNativeLowerRoot c)
  root_unit_transport : ∀ x hx, ‖frame x hx originalNativeUnitRoot‖ = 1
  lower_order : originalNativeVolume originalNativeH originalNativeUnitRoot
    (originalNativeJroot originalNativeUnitRoot) = -1

namespace GG16Data
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (p : Completion.Surface d)
    (z : Model 4) (hz : z ∈ actualStrictTail S p)

def ofActual : GG16Data S hS hAb p z hz where
  radius_positive := actualFlatMetricRadius_pos S hS hAb p z hz
  frame := actualFlatMetricFrame S hS hAb p z hz
  actual_frame := fun _ _ => rfl
  field_smooth := (actualLocalColourField_smooth S hS p z hz.1).mono
    (actualFlatMetricBox_in_metric S hS hAb p z hz)
  initial_value := by
    intro a
    have h := (GG14Data.ofActual S hS p z hz.1).initial_value
      (ContinuousLinearMap.id ℝ AdjointModel)
    exact congrArg (fun L : ActualModelEnd => L a) h
  parallel := actualFlatMetricVector_parallel S hS hAb p z hz
  metric := fun x hx a b => (actualFlatMetricFrame S hS hAb p z hz x hx).inner_map_map a b
  bracket := actualFlatMetricFrame_bracket S hS hAb p z hz
  backwards := fun x hx a => actualLocalColourFrame_inverse S hS p z hz.1 x
    (actualFlatMetricBox_in_metric S hS hAb p z hz hx) a
  inverse_bracket := actualFlatMetricFrame_inverse_bracket S hS hAb p z hz
  volume := fun x hx a b c => actual_native_frame_volume S hS p z hz.1 x
    (actualFlatMetricBox_in_metric S hS hAb p z hz hx) a b c
  root_unit := originalNativeUnitRoot_norm
  root_original_lower := fun _ => rfl
  root_orthogonal := originalNativeLowerRoot_orthogonal 1
  root_J := originalNativeJroot_lower
  J_intertwines := actualTransportedJroot_intertwines S hS hAb p z hz
  root_plane := actualTransportedRoot_plane S hS hAb p z hz
  root_unit_transport := by
    intro x hx
    rw [(actualFlatMetricFrame S hS hAb p z hz x hx).norm_map,originalNativeUnitRoot_norm]
  lower_order := originalNativeVolume_lower_order

/-- Intrinsic orientation preservation is an exact determinant equality,
so BOTH choices of fibre orientation are preserved. -/
theorem intrinsic_orientation (x : Model 4)
    (hx : x ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (a b c : AdjointModel) :
    (0 < originalNativeVolume ((ofActual S hS hAb p z hz).frame x hx a)
      ((ofActual S hS hAb p z hz).frame x hx b) ((ofActual S hS hAb p z hz).frame x hx c)) ↔
      0 < originalNativeVolume a b c := by
  rw [(ofActual S hS hAb p z hz).volume]

end GG16Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG16Data.ofActual
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG16Data.intrinsic_orientation
