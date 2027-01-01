import P043OriginalOutgoingInverseTensor
import P043RotationTensorPostSmooth
import P043OriginalOutgoingAxisTensor
import P043NativeCoreLocalReading
import P043RotationOriginalLocalCore
import P043SourceInverseAssembly02
import P043OriginalOutgoingLocalColour
import P043OriginalOutgoingBandParameter
import P043CoreCapCylinderRefinementOrdered
import P043OutgoingPhysicalSourceLift
import P043RotationIncomingCapSource
import P043RotationCapSources
import P043RotationCanonicalGlue
import P043RotationSelectedCore
import P043SourceCapsBetaTransport
import P043RotationSelectedCoreReadback
import P043RotationSelectedCoreLinearity
import P043RotationCanonicalLinearity
import P043RotationCompactFullData
import P043SourceInversePrefixAssembly01
import P043RotationCompactOriginal
import P043RotationSelectedRoundtrip
import P043RotationCompactToIncoming
import P043OriginalIncomingCylinderRegular
import P043OriginalIncomingClockFrame
import P043OriginalIncomingPhysicalForward
import P043OriginalOutgoingCylinderRegular
import P043RotationOutgoingInteriorAtlas
import P043RotationCanonicalSourceReadbacks
import P043RotationOrderedBetaTransport
import P043RotationCanonicalWeightedReadback
import P043NativeCoreDenseWeight
/-! Preserved helper: P043SourceInverseAssembly03. -/
section P043SourceLocalInverseAssemblyPart1

set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043OriginalOutgoingInverseRegular; exact post-import bytes follow. -/
section SourceAssemblyPart2

/-! Ordinary original-chart witnesses for the actual outgoing inverse
SOURCE column, using its proved local physical inverse and canonical
coefficient field. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseRegular
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037ActualNative P037ActualProductDeck
open P043RotationNativeCoordinates P043RotationPhysicalCutoff
open P043OriginalOutgoingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036LocalSmoothDescent KnotHolonomy.P036NativeLocalSmoothPullback
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0<n) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local notation "J" => OutgoingNativeProductModel
local notation "VT" => BoundaryCoord×ℝ
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "base" => outgoingCylinderFiniteDiffeomorph x d n hn
variable {r : ℕ} (s : OrderedCore x d S hS hAb anchor (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) r)
  (hs : OrderedSigned x d S hS hAb anchor D26 (OutgoingNativeProductModel) (P043OutgoingCylinderAtlas.oldCharts x d n hn) (P043OutgoingCylinderAtlas.oldCharts_cover x d n hn) (outgoingCylinderFiniteDiffeomorph x d n hn) s)
  (p0 : deep x d n) (q : Complement S.completion)
local notation "D" => P043OriginalOutgoingInverseCharts.cylinderChart x d n S hS hn anchor B p0
local notation "F" => P043OriginalRegularPushforwardLocal.inverseChart x d S J D q
local notation "U" => (F).source
local notation "inc" => P043OriginalOutgoingInverseCharts.inclusion x d n p0
local notation "T" => P043OriginalOutgoingInverseTensor.tensor x d n S hS hAb anchor hn B s

def liftPoint (z : Model 4) : deep x d n := (inc).symm (F z)

theorem lift_value (z : Model 4) (hz : z∈U) :
    (liftPoint x d n S hS anchor hn B p0 q z).val=F z :=
  (inc).right_inv ((F).map_source hz).1.1

theorem lift_square (z : Model 4) (hz : z∈U) :
    posting x d n S (liftPoint x d n S hS anchor hn B p0 q z)=originalRegularPoint S q z :=
  (P043OriginalOutgoingInverseCharts.cylinderChart_read x d n S hS hn anchor B p0
    (F z) ((F).map_source hz).1).symm.trans
      (P043OriginalRegularPushforwardLocal.change_square x d S J D q z hz)

def activeParameter (z : Model 4) : P043OriginalOutgoingCylinderTensor.active x d n :=
  activePoint x d n (liftPoint x d n S hS anchor hn B p0 q z)

theorem activeParameter_smooth : ContMDiffOn (𝓡 4) J ∞
    (activeParameter x d n S hS anchor hn B p0 q) U :=
  (activePoint_smooth x d n).comp_contMDiffOn
    ((inc).symm.contMDiffOn_toFun.comp (F).contMDiffOn_toFun (fun z hz=>((F).map_source hz).1.1))

def colourField (z : Model 4) : V0→L[ℝ]AdjointModel :=
  P043OriginalOutgoingLocalColour.field x d n S hS hAb anchor
    (activeParameter x d n S hS anchor hn B p0 q) z

theorem colourField_read (z : Model 4) (v : V0) :
    colourField x d n S hS hAb anchor hn B p0 q z v=
      colour x d n S hS anchor hAb (liftPoint x d n S hS anchor hn B p0 q z) v := by
  rw [colourField,P043OriginalOutgoingLocalColour.field_read,colour_read]
  rfl

include pos in
theorem colourField_smooth : ContDiffOn ℝ ∞
    (colourField x d n S hS hAb anchor hn B p0 q) U :=
  P043OriginalOutgoingLocalColour.field_smooth x d n S hS hAb pos anchor
    (activeParameter x d n S hS anchor hn B p0 q) U (F).open_source
      (activeParameter_smooth x d n S hS anchor hn B p0 q)

def scalar (z : Model 4) : ℝ := gOutgoing x d n S hn anchor B (F z)

theorem scalar_smooth : ContDiffOn ℝ ∞ (scalar x d n S hS anchor hn B p0 q) U :=
  ((outgoing_g_smooth x d n S hn anchor B hS).comp_contMDiffOn (F).contMDiffOn_toFun).contDiffOn

theorem inverse_tangent (z : Model 4) (hz : z∈U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (derivative x d n hn S hS anchor B (liftPoint x d n S hS anchor hn B p0 q z)).symm
      (originalPreferredChartTangentMap S q z v)=mfderiv (𝓡 4) J F z v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply (derivative x d n hn S hS anchor B
    (liftPoint x d n S hS anchor hn B p0 q z)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have h := P043OriginalRegularPushforwardLocal.change_derivative x d S J D q z hz v
  rw [P043OriginalOutgoingInverseCharts.cylinderChart_derivative x d n S hS hn anchor B
    p0 (F z) ((F).map_source hz).1] at h
  exact h.symm

include pos hs in
theorem global_read (z : Model 4) (hz : z∈U) (v : Fin r→Model 4) :
    (actualOriginalFrame S.bundle (originalRegularPoint S q z)).symm
      (T (originalRegularPoint S q z) (fun j=>originalPreferredChartTangentMap S q z (v j)))=
      scalar x d n S hS anchor hn B p0 q z •
        colourField x d n S hS hAb anchor hn B p0 q z
          (P043NativeCoreLocalReading.field x d S hS hAb anchor J C cv s F z v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  rw [←lift_square x d n S hS anchor hn B p0 q z hz]
  change (actualOriginalFrame S.bundle
      (posting x d n S (liftPoint x d n S hS anchor hn B p0 q z))).symm
    (actualOriginalFrame S.bundle
      (posting x d n S (liftPoint x d n S hS anchor hn B p0 q z))
      (P043OriginalOutgoingInverseTensor.modelTensor x d n S hS hAb anchor hn B s
        (posting x d n S (liftPoint x d n S hS anchor hn B p0 q z))
        (fun j=>originalPreferredChartTangentMap S q z (v j))))=_
  rw [LinearIsometryEquiv.symm_apply_apply]
  rw [P043OriginalOutgoingInverseTensor.modelTensor_read x d n S hS hAb anchor hn B pos D26 s hs]
  have hv : (fun j=>(derivative x d n hn S hS anchor B
        (liftPoint x d n S hS anchor hn B p0 q z)).symm
        (originalPreferredChartTangentMap S q z (v j)))=
      (fun j=>mfderiv (𝓡 4) J F z (v j)) := by
    funext j
    exact inverse_tangent x d n S hS anchor hn B p0 q z hz (v j)
  rw [hv,lift_value x d n S hS anchor hn B p0 q z hz,colourField_read]
  rfl

include pos hs in
def localData (z : Model 4) (hz : z∈U) :
    LocalSmoothData ((originalNativeAtlas S).domain (.inr q))
      (originalNativeOffAxisSet S (.inr q)) (rawNativeReading S T (.inr q)) z :=
  P043OriginalRegularPushforwardLocal.localData x d S hS hAb anchor J D q C cv s
    (scalar x d n S hS anchor hn B p0 q)
    (scalar_smooth x d n S hS anchor hn B p0 q)
    (colourField x d n S hS hAb anchor hn B p0 q)
    (colourField_smooth x d n S hS hAb pos anchor hn B p0 q)
    T (global_read x d n S hS hAb pos anchor hn B D26 s hs p0 q) z hz

#print axioms global_read
#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingInverseRegular

end
end SourceAssemblyPart2


end P043SourceLocalInverseAssemblyPart1
