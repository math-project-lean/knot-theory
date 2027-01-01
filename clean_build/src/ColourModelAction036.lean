import OrbitFourier036
import ModelMatrix036
import ColourTrace036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open GG28Construction Geometry.GG02.NormalizedFamily809
open SourceActualDeckCharacter SourceActualDeckCurvature SourceAdjointTrace SourceIdentityHeatCurvature
open SourceCliffordTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open Geometry.GG21PositiveAxisPoint Geometry.GG06.Rescue809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)


open SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable [NeZero n]


open P030Original Real
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

theorem inverse_character (p : Completion.Surface d.disk) (ell : ℕ)
    (hcomp : (n:ℝ) * (x.omega : ℝ) = (ell:ℝ)) (m : ℕ) :
    (nativeIsotropyRealMatrix S.bundle (S.atlas.charts p) (-(m:ℤ))).trace - 3 =
      2 * cos ((2*ell:ℕ) * deckAngle n m) - 2 := by
  have h := actual_virtual_character S.bundle (S.atlas.charts p) (-(m:ℤ))
  have ha : SourceActualDeckCharacter.angle n (-(m:ℤ)) = -deckAngle n m := by
    unfold SourceActualDeckCharacter.angle deckAngle
    push_cast
    ring
  rw [nativeIsotropyComplex,map_trace_real,virtualCharacter_eq,ha,
    chart_ell x d n S p ell hcomp, mul_neg, Real.cos_neg] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat,Complex.one_re,Complex.one_im,zero_mul,sub_zero] at hr
  linarith only [hr]

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
    (D7 : GG07Data x d n S hn)
local notation "𝓔" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "𝓑" => selectedBracket x d n S hS hAb anchor hn D7
local notation "𝓓" => selectedDeck x d n S hS hAb anchor hn D7
local notation "𝓕" => selectedFibre x d n S hS hAb anchor hn D7
local notation "𝓘" => fun i => S.atlas.charts (rotationAnchor x d n S anchor (D7.charts.finite.index i))

theorem selected_hue (i : D7.native.Chart) (k : ZMod (D7.native.order i)) (hk : k ≠ 0)
    (T : (𝓕) i ≃ₗᵢ[ℝ] RGB) :
    (colourMatrix (colourPull T ((𝓓) i k).toContinuousLinearEquiv)).trace =
      (nativeIsotropyRealMatrix S.bundle ((𝓘) i) (-(k.val:ℤ))).trace := by
  rw [hue_trace T (hueCoordinates ((𝓔) i))]
  have he := selected_inverse_iso x d n hn S anchor hS hAb D7 i k hk
  apply congrArg Matrix.trace
  k036_done deck_coordinate_matrix x d n S ((𝓔) i) ((𝓓) i k).toContinuousLinearEquiv
    (rotationAnchor x d n S anchor (D7.charts.finite.index i)) (-(k.val:ℤ)) he

theorem selected_field_hue (i : D7.native.Chart) (k : ZMod (D7.native.order i)) (hk : k ≠ 0)
    (T : (𝓕) i ≃ₗᵢ[ℝ] RGB) (v : (𝓕) i) :
    Matrix.trace (colourMatrix (colourPull T ((𝓓) i k).toContinuousLinearEquiv) *
      colourMatrix (recolour T ((𝓑) i v))) =
    Matrix.trace (nativeIsotropyRealMatrix S.bundle ((𝓘) i) (-(k.val:ℤ)) *
      adjointMatrix (nativeHilbertEquiv ((𝓔) i v))) := by
  have he := selected_inverse_iso x d n hn S anchor hS hAb D7 i k hk
  have hd := deck_coordinate_matrix x d n S ((𝓔) i) ((𝓓) i k).toContinuousLinearEquiv
    (rotationAnchor x d n S anchor (D7.charts.finite.index i)) (-(k.val:ℤ)) he
  have hf := bracket_coordinate_matrix ((𝓔) i) ((𝓑) i v) v
    (selected_bracket_read x d n S hS hAb anchor hn D7 i v)
  rw [hue_curvature_trace T (hueCoordinates ((𝓔) i)),hd,hf]

#print axioms inverse_character
#print axioms selected_hue
#print axioms selected_field_hue
end Knot036.Chart
end
