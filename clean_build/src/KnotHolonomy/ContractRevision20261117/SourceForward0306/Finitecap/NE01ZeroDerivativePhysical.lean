import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01ExactOpenImageInverse


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance cp036DerivativeAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp036DerivativeAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp036DerivativeAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp036DerivativeAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp036DerivativeAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp036DerivativeAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

/-- Read the exact raw zero derivative back in the original tangent
spaces: input via actual Dα and the physical quotient frame; output via
the actual inverse Dβ and the exact GC03 coordinate encoding. -/
def actualNormalExpPhysicalZeroDerivative
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (u : V2) (q : physicalNormalFiber x d n S y) : V4 :=
  (actualAmbientChange x d n S i.1 y).inverse
    (actualNormalExpChartEncoding
      (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y
        (actualBaseChange x d n S i.1 y u, (positiveFrameCover x d n S hn D7 P).frame i y q)))

set_option backward.isDefEq.respectTransparency false in
/-- Exact original tangent and actual metric-orthogonal physical normal
blocks after both original chart derivatives have been accounted for. -/
theorem actualNormalExpPhysicalZeroDerivative_readback
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (u : V2) (q : physicalNormalFiber x d n S y) :
    actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y u q =
      (show V4 from mfderiv I2 I4 (Subtype.val : Sigma → X) y u) +
        actualOrthogonalRepresentative x d n S hn D7 P g D5 y q := by
  let p := actualNormalPatch x d n S hn D7 P i.1
  let Sα := actualBaseChange x d n S i.1 y
  let R := actualAmbientChange x d n S i.1 y
  let C := positiveFrameCover x d n S hn D7 P
  let e := actualNormalExpChartEncoding
  let T : V2 →L[ℝ] V4 := mfderiv I2 I4 (Subtype.val : Sigma → X) y
  let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  have hp : y ∈ p.source := (actualFrameCover x d n S hn D7 P).signedSource_subset
    (actualNormalForm x d n S hn D7 P) i.1 i.2 hy
  have hh₀ (w : V2) : actualChartTangent x d n S hn D7 P i y
      (actualBaseChange x d n S i.1 y w) =
      (actualAmbientChange x d n S i.1 y)
        (mfderiv I2 I4 (Subtype.val : Sigma → X) y w) := by
    simpa [p,TE09PhysicalNormal.ActualNormalPatch.block,blockMap_apply,actualChartTangent] using
      p.block_first y hp w
  have hh : actualChartTangent x d n S hn D7 P i y (Sα u) = R (T u) := hh₀ u
  have hv : actualNormalExpChartVelocity x d n S hn D7 P g D5 i y (C.frame i y q) =
      e.symm (R (L q)) := by
    change e.symm (R (L ((C.frame i y).symm (C.frame i y q)))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hB : actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y (Sα u,C.frame i y q) =
      e.symm (R (T u + L q)) := by
    rw [actualNormalExpFullZeroBlock_apply,hh,hv,R.map_add,e.symm.map_add]
  have hinv := actualAmbientChange_invertible x d n S hn D7 P i.1 y hp.1.2
  change R.inverse (e (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y (Sα u,C.frame i y q))) =
    T u + L q
  apply hinv.injective
  rw [hB,e.apply_symm_apply,hinv.self_apply_inverse]

/-- The normal component of the literal derivative recovers the same
original physical quotient, in particular acts as identity on it. -/
theorem actualNormalExpPhysicalZeroDerivative_projection
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (q : physicalNormalFiber x d n S y) :
    physicalNormalProjection x d n S y
      (actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y 0 q) = q := by
  let T : V2 →L[ℝ] V4 := mfderiv I2 I4 (Subtype.val : Sigma → X) y
  let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  let Q := physicalNormalProjection x d n S y
  have h : actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y 0 q = T 0 + L q :=
    actualNormalExpPhysicalZeroDerivative_readback x d n S hn D7 P g D5 i y hy 0 q
  change Q (actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y 0 q) = q
  rw [h,T.map_zero,zero_add]
  exact actualOrthogonalRepresentative_section x d n S hn D7 P g D5 y q

/-- The raw zero derivative is positive in the original tangent-first
orientation after transport by actual Dα and inverse Dβ. It is not a
claim about the sign of the raw determinant in unsigned chart bases. -/
theorem actualNormalExpPhysicalZeroDerivative_tangentFirst
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hy : y ∈ (positiveFrameCover x d n S hn D7 P).source i)
    (b : Module.Basis (Fin 2) ℝ V2)
    (hb : actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b) :
    let c := TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)
    (actualGP02 x d n S).positive y.val
      (fun k : Fin 4 => actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y
        (((b.prod c).reindex finSumFinEquiv k).1) (((b.prod c).reindex finSumFinEquiv k).2)) := by
  let c := TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)
  let L := actualOrthogonalRepresentative x d n S hn D7 P g D5 y
  let S₀ := tangentNormalSplitting x d n S hn D7 P y
  have hsplit (u : V2) : S₀ (u,0) = (show V4 from mfderiv I2 I4 (Subtype.val : Sigma → X) y u) := by
    change tangentNormalSplitting x d n S hn D7 P y (u,0) = _
    rw [tangentNormalSplitting_apply]
    simp only [map_zero]
    exact add_zero (show V4 from mfderiv I2 I4 (Subtype.val : Sigma → X) y u)
  have h := actualOrthogonalRepresentative_positive x d n S hn D7 P g D5 i y hy b hb
  change (actualGP02 x d n S).positive y.val
    (fun k : Fin 4 => S₀ (((b.prod c).reindex finSumFinEquiv k).1, 0) +
      L (((b.prod c).reindex finSumFinEquiv k).2)) at h
  change (actualGP02 x d n S).positive y.val
    (fun k : Fin 4 => actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y
      (((b.prod c).reindex finSumFinEquiv k).1) (((b.prod c).reindex finSumFinEquiv k).2))
  have he : (fun k : Fin 4 => actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y
      (((b.prod c).reindex finSumFinEquiv k).1) (((b.prod c).reindex finSumFinEquiv k).2)) =
    (fun k : Fin 4 => S₀ (((b.prod c).reindex finSumFinEquiv k).1, 0) +
      L (((b.prod c).reindex finSumFinEquiv k).2)) := by
    funext k
    rw [actualNormalExpPhysicalZeroDerivative_readback x d n S hn D7 P g D5 i y hy,hsplit]
  rwa [he]

/-- Genuine use: the actual retained H at each true zero has this
literal raw derivative, fixes the original zero point, and its
transport recovers both the same projection and original orientation. -/
theorem actualNormalCompactSeedZeroDerivative_physical
    (c₀ : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c₀)
    (y : Sigma) (hy : y ∈ closure v.val.innerOpen) :
    let i := v.val.frameIndex
    let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c₀ v y 0
    let H := v.val.inverseChart
    HasFDerivAt (⇑H) (actualNormalExpFullZeroBlock x d n S hn D7 P g D5 i y) z ∧
      actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c₀ v y 0 = y.val ∧
      (∀ q : physicalNormalFiber x d n S y, physicalNormalProjection x d n S y
        (actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y 0 q) = q) ∧
      ∀ b : Module.Basis (Fin 2) ℝ V2,
        actualSigmaRay x d S.completion (GP031044Record.actual_same_completion x d n S) y b →
        let c := TE09.LocalFrame.basis ((positiveFrameCover x d n S hn D7 P).frame i y)
        (actualGP02 x d n S).positive y.val
          (fun k : Fin 4 => actualNormalExpPhysicalZeroDerivative x d n S hn D7 P g D5 i y
            (((b.prod c).reindex finSumFinEquiv k).1) (((b.prod c).reindex finSumFinEquiv k).2)) := by
  let i := v.val.frameIndex
  have hsrc : y ∈ (positiveFrameCover x d n S hn D7 P).source i := v.property.2.2.2.1 hy
  have h := actualNormalCompactSeedZeroChart x d n S hn D7 P g D5 c₀ v y hy
  exact ⟨h.2.1,h.2.2,
    actualNormalExpPhysicalZeroDerivative_projection x d n S hn D7 P g D5 i y hsrc,
    actualNormalExpPhysicalZeroDerivative_tangentFirst x d n S hn D7 P g D5 i y hsrc⟩

#print axioms actualNormalExpPhysicalZeroDerivative
#print axioms actualNormalExpPhysicalZeroDerivative_readback
#print axioms actualNormalExpPhysicalZeroDerivative_projection
#print axioms actualNormalExpPhysicalZeroDerivative_tangentFirst
#print axioms actualNormalCompactSeedZeroDerivative_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
