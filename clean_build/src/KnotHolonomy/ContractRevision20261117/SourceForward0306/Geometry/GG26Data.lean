import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CoreData
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG26CanonicalPhysical
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25UnconditionalGG27InEveryOriginalPhysicalCartanSlot
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
open GG26CanonicalFibre KnotHolonomy.FullContracts20261013.ASDNormalConventions
variable (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
variable {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)




open GG21AdjointConjugation
local instance singleGG26DataGNormedGroup : NormedAddCommGroup ActualModelEnd := ContinuousLinearMap.toNormedAddCommGroup
local instance singleGG26DataGNormedSpace : NormedSpace ℝ ActualModelEnd := ContinuousLinearMap.toNormedSpace
local instance singleGG26DataGOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance singleGG26DataGOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
open GG24 GG25Axis GG14 GG16 GG24Overlap
open KnotHolonomy.ContractRevision20261109 SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable [NeZero n]
open GG21PhysicalCoefficient
local notation "TC" => TruePhysicalFrameChart x d S hS hAb anchor
open GG26CanonicalFibre
open GG21PositiveAxisPoint GG16 GG17 GG26
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
/-- The representation lives in the actual original physical initial fibre V. -/
structure GG26Data where
  boundary : GG25Data x d S hS hAb anchor
  action : ZMod n →+ Additive (V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor)
  read (k : ZMod n) (v : V S hS hAb anchor) :
    (initialFrame S hS hAb anchor).symm ((Additive.toMul (action k)) v)=
      GG26.originalFiniteIsometry S.bundle (S.atlas.charts (positiveAxisSurface (d:=d.disk) anchor)) k
        ((initialFrame S hS hAb anchor).symm v)
  add (k l : ZMod n) (v : V S hS hAb anchor) : Additive.toMul (action (k+l)) v=Additive.toMul (action k) (Additive.toMul (action l) v)
  order : (Additive.toMul (action 1))^n=1
  metric (k : ZMod n) (v w : V S hS hAb anchor) :
    inner ℝ (Additive.toMul (action k) v) (Additive.toMul (action k) w)=inner ℝ v w
  bracket (k : ZMod n) (v w : V S hS hAb anchor) :
    Additive.toMul (action k) (originalFibreBracket v w)=originalFibreBracket (Additive.toMul (action k) v) (Additive.toMul (action k) w)
  orientation (k : ZMod n) (v w t : V S hS hAb anchor) :
    fibreVolume S hS hAb anchor (Additive.toMul (action k) v) (Additive.toMul (action k) w) (Additive.toMul (action k) t)=fibreVolume S hS hAb anchor v w t
  volume_normalization (v w t : V S hS hAb anchor) : fibreVolume S hS hAb anchor v w t=(1/2:ℝ)*inner ℝ (originalFibreBracket v w) t
  lower_orientation : fibreVolume S hS hAb anchor (Cartan S hS hAb anchor) (unitRoot S hS hAb anchor)
    (Jroot S hS hAb anchor (unitRoot S hS hAb anchor))= -1
  cartan (k : ZMod n) : Additive.toMul (action k) (Cartan S hS hAb anchor)=Cartan S hS hAb anchor
  lower_generator (c : ℂ) : Additive.toMul (action 1) (lower S hS hAb anchor c)=lower S hS hAb anchor ((physicalEta S hS hAb anchor)⁻¹*c)
  lower_powers (k : ZMod n) (c : ℂ) : Additive.toMul (action k) (lower S hS hAb anchor c)=lower S hS hAb anchor
    ((lowerGeneratorCharacter x.omega)^k.val*c)
  physical_loop_return : originalPositiveOperator S hS hAb anchor=(Additive.toMul (action 1)).symm
  chart_core (p : Completion.Surface d.disk) : GG26OriginalIsotropyCore S.bundle (S.atlas.charts p)
  transported_full_chart (T : TC) (k : ℕ) (q : axisBox T.a T.A.r) (v : V S hS hAb anchor) :
    GG26.originalFiniteIsometry S.bundle (S.atlas.charts T.p) (k:ZMod n) (fullRealPostingFrame x d S hS hAb anchor T.A q v)=
      fullRealPostingFrame x d S hS hAb anchor T.A ((physicalFullPositive n (NeZero.pos n))^[k] q) (Additive.toMul (action (k:ZMod n)) v)
  regular_return (b : regularInterior x d n) (v : V S hS hAb anchor) :
    HEq (boundary.frame (actualOutgoingFilledDeckHomeomorph x d n (NeZero.pos n) b.val) (Additive.toMul (action 1) v)) (boundary.frame b.val v)
  transported_axis (z : ActualOutgoingFilledSeam x d n) (br : z.val.2∈range (capBranchInclusion x d n))
      (u : RegisteredAt x d S hS hAb anchor z) (k : ℕ) (v : V S hS hAb anchor) :
    HEq (inTrueChart x d S hS hAb anchor z u (GG26.originalFiniteIsometry S.bundle (S.atlas.charts u.val.p) (k:ZMod n)
       (registeredFrameAtCenter x d S hS hAb anchor u.val v))) (boundary.frame z (Additive.toMul (action (k:ZMod n)) v))
include hPositive D20 in
def GG26Data.ofActual : GG26Data x d S hS hAb anchor where
  boundary := GG25Data.ofActual x d S hS hAb hPositive anchor D20
  action := cyclicAction S hS hAb anchor
  read := rho_readback S hS hAb anchor
  add := rho_add S hS hAb anchor
  order := rho_generator_pow S hS hAb anchor
  metric := rho_metric S hS hAb anchor
  bracket := rho_bracket S hS hAb anchor
  orientation := rho_volume S hS hAb anchor
  volume_normalization _ _ _ := rfl
  lower_orientation := GG26CanonicalFibre.lower_orientation S hS hAb anchor
  cartan := rho_Cartan S hS hAb anchor
  lower_generator := forward_lower_inverse_physical_eta S hS hAb anchor
  lower_powers := rho_lower S hS hAb anchor
  physical_loop_return := originalPositiveOperator_inverse S hS hAb anchor
  chart_core p := originalIsotropyCore S.bundle (S.atlas.charts p)
  transported_full_chart := (GG25Data.ofActual x d S hS hAb hPositive anchor D20).allChartPowers
  regular_return := (GG25Data.ofActual x d S hS hAb hPositive anchor D20).regularClock
  transported_axis := (GG25Data.ofActual x d S hS hAb hPositive anchor D20).divisorClock
#print axioms GG26Data.ofActual
end KnotHolonomy.ContractRevision20261117.SourceForward0306
