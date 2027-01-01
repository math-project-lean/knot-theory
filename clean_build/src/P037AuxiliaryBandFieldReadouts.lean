import P037AuxiliaryBandCoefficients

/-! Literal exact-band scalar, source-one-form, and genuine SD2 fields.
The coefficient fibre remains the original initial fibre; the same actual
base reflection acts in every tangent slot. The dependent field inverse is
restricted to the actual partial diffeomorphism's source and target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
open P037BandCoordinates P037BandMaps P037BandPoints P037Matching P037Hodge
open P037OutgoingCalibration P037ProductCalibration P037OriginalFlat
open Geometry.GG41Original Geometry.GG41Product Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) [NeZero n]
local notation "F" => InitialFibre x d S hS hAb anchor

-- The original coefficient identification is identity, used once.
theorem outgoingFieldEquiv_scalar (ia : OutgoingChartIndex x d n hn × ℝ)
    (s : OutgoingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (outgoingTransition x d n hn S anchor B ia).source) :
    (outgoingFieldEquiv x d n hn S hS hAb anchor B ia s z).1 =
      (s ((outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).1 :=
  congrArg (fun t : Coefficients (V:=F) => t.1) (outgoingFieldEquiv_coefficients x d n hn S hS hAb anchor B ia s z)

theorem outgoingFieldEquiv_source_one_slot (ia : OutgoingChartIndex x d n hn × ℝ)
    (s : OutgoingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (outgoingTransition x d n hn S anchor B ia).source) (v : E4) :
    (outgoingFieldEquiv x d n hn S hS hAb anchor B ia s z).2.1 v =
      (s ((outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.1
        (fderiv ℝ (outgoingTransition x d n hn S anchor B ia) z.val v) := by
  have hc := congrArg (fun t : Coefficients (V:=F) => t.2.1 v)
    (outgoingFieldEquiv_coefficients x d n hn S hS hAb anchor B ia s z)
  exact hc.trans (congrArg
    ((s ((outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.1)
    (congrArg (fun L : E4 →L[ℝ] E4 => L v)
      (outgoingTransition_derivative x d n hn S anchor B ia z.val z.property)).symm)

theorem outgoingFieldEquiv_true_two_slots (ia : OutgoingChartIndex x d n hn × ℝ)
    (s : OutgoingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (outgoingTransition x d n hn S anchor B ia).source) (v : Fin 2 → E4) :
    (outgoingFieldEquiv x d n hn S hS hAb anchor B ia s z).2.2.val v =
      (s ((outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.2.val
        (fun j => fderiv ℝ (outgoingTransition x d n hn S anchor B ia) z.val (v j)) := by
  have hc := congrArg (fun t : Coefficients (V:=F) => t.2.2 v)
    (outgoingFieldEquiv_coefficients x d n hn S hS hAb anchor B ia s z)
  exact hc.trans (congrArg
    ((s ((outgoingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.2.val)
    (funext fun j => (congrArg (fun L : E4 →L[ℝ] E4 => L (v j))
      (outgoingTransition_derivative x d n hn S anchor B ia z.val z.property)).symm))

theorem incomingFieldEquiv_scalar (ia : IncomingChartIndex × ℝ)
    (s : IncomingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (incomingTransition x d n hn S anchor B ia).source) :
    (incomingFieldEquiv x d n hn S hS hAb anchor B ia s z).1 =
      (s ((incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).1 :=
  congrArg (fun t : Coefficients (V:=F) => t.1) (incomingFieldEquiv_coefficients x d n hn S hS hAb anchor B ia s z)

theorem incomingFieldEquiv_source_one_slot (ia : IncomingChartIndex × ℝ)
    (s : IncomingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (incomingTransition x d n hn S anchor B ia).source) (v : E4) :
    (incomingFieldEquiv x d n hn S hS hAb anchor B ia s z).2.1 v =
      (s ((incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.1
        (fderiv ℝ (incomingTransition x d n hn S anchor B ia) z.val v) := by
  have hc := congrArg (fun t : Coefficients (V:=F) => t.2.1 v)
    (incomingFieldEquiv_coefficients x d n hn S hS hAb anchor B ia s z)
  exact hc.trans (congrArg
    ((s ((incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.1)
    (congrArg (fun L : E4 →L[ℝ] E4 => L v)
      (incomingTransition_derivative x d n hn S anchor B ia z.val z.property)).symm)

theorem incomingFieldEquiv_true_two_slots (ia : IncomingChartIndex × ℝ)
    (s : IncomingCylinderFields x d n hn S hS hAb anchor B ia)
    (z : (incomingTransition x d n hn S anchor B ia).source) (v : Fin 2 → E4) :
    (incomingFieldEquiv x d n hn S hS hAb anchor B ia s z).2.2.val v =
      (s ((incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.2.val
        (fun j => fderiv ℝ (incomingTransition x d n hn S anchor B ia) z.val (v j)) := by
  have hc := congrArg (fun t : Coefficients (V:=F) => t.2.2 v)
    (incomingFieldEquiv_coefficients x d n hn S hS hAb anchor B ia s z)
  exact hc.trans (congrArg
    ((s ((incomingTransition x d n hn S anchor B ia).toPartialEquiv.toEquiv z)).2.2.val)
    (funext fun j => (congrArg (fun L : E4 →L[ℝ] E4 => L (v j))
      (incomingTransition_derivative x d n hn S anchor B ia z.val z.property)).symm))

theorem outgoingFieldEquiv_left_inverse (ia : OutgoingChartIndex x d n hn × ℝ)
    (s : OutgoingCylinderFields x d n hn S hS hAb anchor B ia) :
    (outgoingFieldEquiv x d n hn S hS hAb anchor B ia).symm
      (outgoingFieldEquiv x d n hn S hS hAb anchor B ia s) = s :=
  (outgoingFieldEquiv x d n hn S hS hAb anchor B ia).symm_apply_apply s

theorem incomingFieldEquiv_left_inverse (ia : IncomingChartIndex × ℝ)
    (s : IncomingCylinderFields x d n hn S hS hAb anchor B ia) :
    (incomingFieldEquiv x d n hn S hS hAb anchor B ia).symm
      (incomingFieldEquiv x d n hn S hS hAb anchor B ia s) = s :=
  (incomingFieldEquiv x d n hn S hS hAb anchor B ia).symm_apply_apply s

theorem outgoingFieldEquiv_right_inverse (ia : OutgoingChartIndex x d n hn × ℝ)
    (s : OutgoingCapFields x d n hn S hS hAb anchor B ia) :
    outgoingFieldEquiv x d n hn S hS hAb anchor B ia
      ((outgoingFieldEquiv x d n hn S hS hAb anchor B ia).symm s) = s :=
  (outgoingFieldEquiv x d n hn S hS hAb anchor B ia).apply_symm_apply s

theorem incomingFieldEquiv_right_inverse (ia : IncomingChartIndex × ℝ)
    (s : IncomingCapFields x d n hn S hS hAb anchor B ia) :
    incomingFieldEquiv x d n hn S hS hAb anchor B ia
      ((incomingFieldEquiv x d n hn S hS hAb anchor B ia).symm s) = s :=
  (incomingFieldEquiv x d n hn S hS hAb anchor B ia).apply_symm_apply s

#print axioms outgoingPointCopy
#print axioms incomingPointCopy
#print axioms outgoingFieldEquiv
#print axioms incomingFieldEquiv
#print axioms outgoingFieldEquiv_true_two_slots
#print axioms incomingFieldEquiv_true_two_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037BandFields
