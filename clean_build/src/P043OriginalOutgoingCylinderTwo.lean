import P043OriginalOutgoingCylinderSigned
import P043OriginalOutgoingCylinderHodge
import P043RotationAlternatingLinear

set_option linter.unusedSectionVars false

/-! The outgoing original two-form term has exactly both physical slots.
The native alternating projection is read back as the literal physical
two-form wherever the original end is regular, and as zero below cutoff. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderTarget
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative
open P043RotationNativeCoordinates P039FlatSignedSource P043RotationPhysicalCutoff
open P043OriginalOutgoingCylinderTensor P043OriginalOutgoingCylinderCore
open P043OriginalOutgoingCylinderHodge
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "Y" => OutgoingBoundary x d n
local instance : T2Space Y := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "J" => OutgoingNativeProductModel
local notation "C" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "cv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "O" => P043OriginalOutgoingCylinderLocal.known x d n
local notation "F" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "A" => ofDiffeomorphicCover J C cv
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Rout" => nativeOrdered x d S hS hAb anchor A 2
local notation "Raout" => nativeAlternating x d S hS hAb anchor A 2
local notation "AC" => ActualNativeCores.TwoForm A V B Raout
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

def twoLinear : OriginalAlternatingCore S Ra→ₗ[ℝ]AC :=
  (P043RotationAlternatingLinear.linear A V B Rout Raout).comp
    ((linear x d n S hS hAb hPositive anchor hn w R2).comp
      (NativeTargetJets.alternatingCoreToOrdered Ra R2))

theorem two_low (s : OriginalAlternatingCore S Ra) (i) (z : E4)
    (hz : z∈(C i).target) (hk : (C i).symm z∈O)
    (ht : ((C i).symm z).2≤2+w.B.gamma/3) :
    (twoLinear x d n S hS hAb hPositive anchor hn w Ra R2 s).val i z=0 := by
  change P043AlternatingTwoProjection.project
    ((core x d n S hS hAb hPositive anchor hn w R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s)).val i z)=0
  rw [core_read x d n S hS hAb hPositive anchor hn w R2 _ i z hz hk,
    tensor_low x d n S hS hAb anchor R2 _ hn w.B ((C i).symm z) ht]
  change P043AlternatingTwoProjection.continuousLinear (0 : NativeOrdered 4 2 V0)=0
  exact map_zero _

set_option maxHeartbeats 1000000 in
theorem two_active_read (s : OriginalAlternatingCore S Ra) (p : active x d n)
    (i) (z : E4) (hz : z∈(C i).target) (hb : (C i).symm z=p.val) :
    (twoLinear x d n S hS hAb hPositive anchor hn w Ra R2 s).val i z=
      gOutgoing x d n S hn anchor w.B p.val •
        positivePull x d n S hS hAb anchor hn p i z
          (physicalAlternating S Ra s (point x d n S p)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let T := gOutgoing x d n S hn anchor w.B p.val •
    positivePull x d n S hS hAb anchor hn p i z
      (physicalAlternating S Ra s (point x d n S p))
  have hk : (C i).symm z∈O := by
    rw [hb]
    exact Or.inr p.property.1
  have he : (core x d n S hS hAb hPositive anchor hn w R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s)).val i z=T.toContinuousMultilinearMap := by
    have hcore := core_read x d n S hS hAb hPositive anchor hn w R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) i z hz hk
    have hpoint := congrArg
      (fun q : OutgoingBoundary x d n×ℝ => P043OriginalOutgoingCylinderTensor.tensor
        x d n S hS hAb anchor R2
          (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) hn w.B q) hb
    have hactive := tensor_active x d n S hS hAb anchor R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) hn w.B p
    have hslots := congrArg
      (fun Q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => BoundaryCoord×ℝ) V0 =>
        Q.compContinuousLinearMap (fun _=>mfderiv (𝓡 4) J (C i).symm z))
      (hpoint.trans hactive)
    refine hcore.trans (hslots.trans ?_)
    apply ContinuousMultilinearMap.ext
    intro v
    change gOutgoing x d n S hn anchor w.B p.val •
      regularTensor x d n S hS hAb anchor R2
        (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) p
          (fun a=>mfderiv (𝓡 4) J (C i).symm z (v a))=T v
    have hregular := regularTensor_apply x d n S hS hAb anchor R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) p
      (fun a=>mfderiv (𝓡 4) J (C i).symm z (v a))
    have hphysical := congrArg
      (fun Q : ContinuousMultilinearMap ℝ
          (fun _ : Fin 2 => TangentSpace (𝓡 4) (point x d n S p))
          (Fiber S.bundle (point x d n S p)) =>
        Q (fun a=>mfderiv J (𝓡 4) (point x d n S) p
          (mfderiv (𝓡 4) J (C i).symm z (v a))))
      (physicalTensor_orderedAlternating S Ra R2 s (point x d n S p))
    have hcolour := congrArg
      (fun b : Fiber S.bundle (point x d n S p) =>
        (physicalFrame x d n S hS hAb anchor p).symm b) hphysical
    have hpull := positivePull_read x d n S hS hAb anchor hn p i z hz
      (physicalAlternating S Ra s (point x d n S p)) v
    exact congrArg (fun b : V0 => gOutgoing x d n S hn anchor w.B p.val • b)
      ((hregular.trans hcolour).trans hpull.symm)
  change P043AlternatingTwoProjection.project
    ((core x d n S hS hAb hPositive anchor hn w R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s)).val i z)=T
  exact (congrArg
    (fun Q : NativeOrdered 4 2 V0 => P043AlternatingTwoProjection.project Q) he).trans
      (P043AlternatingTwoProjection.project_alternating T)

variable (D26 : GG26Data x d S hS hAb anchor)

theorem two_signed (s : OriginalAlternatingCore S Ra) :
    OrderedSigned x d S hS hAb anchor D26 J C cv F
      (NativeTargetJets.alternatingCoreToOrdered Raout Rout
        (twoLinear x d n S hS hAb hPositive anchor hn w Ra R2 s)) := by
  intro k i j z hz v
  let U := core x d n S hS hAb hPositive anchor hn w R2
    (NativeTargetJets.alternatingCoreToOrdered Ra R2 s)
  exact P043AlternatingTwoProjection.natural
    (U.val i z) (U.val j (globalDeckChange J C F k i j z))
    (fderiv ℝ (globalDeckChange J C F k i j) z)
    (signedTransport x d S hS hAb anchor D26 k).toContinuousLinearMap
    (core_signed x d n S hS hAb hPositive anchor hn w D26 R2
      (NativeTargetJets.alternatingCoreToOrdered Ra R2 s) k i j z hz) v

#print axioms twoLinear
#print axioms two_active_read
#print axioms two_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingCylinderTarget
