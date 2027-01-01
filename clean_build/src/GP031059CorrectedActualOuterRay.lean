import GP031059ActualRaySingleOutgoingSeam
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031058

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
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)


local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2


open KnotHolonomy.Geometry.SurfaceLocalGeometry

open Filter Topology
open scoped Topology
set_option quotPrecheck false
local notation "S" => (sourceCapSurface x).core.carrier
local notation "SC" => OpenPartialHomeomorph S HalfPlane



def planeXY : Plane →ₗ[ℝ] ℝ×ℝ where
  toFun z := (z 0,z 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def capNativeChart (e : SC) : outgoingParameterOpen x d → Plane :=
  (e.extend boundaryModel) ∘ Subtype.val
def capNativeArea (e : SC) (z : outgoingParameterOpen x d) : Plane [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (cartesianArea.compLinearMap planeXY).compLinearMap (mfderiv boundaryModel I2 (capNativeChart x d e) z).toLinearMap
def correctedOutRay (r : ℝ) (z : outgoingParameterOpen x d) (w : SigmaFrame) : Prop :=
  ∃ e ∈ (sourceCapSurface x).core.orientation.charts, z.val ∈ e.source ∧ 0 < r * capNativeArea x d e z w
theorem trueOuterArea_readback (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (p : ℝ × capAttachmentTimeOpen x d) (hp : capAngleRaw x d G p ∈ e.source) :
    capNativeArea x d e (literalOuterAngleCap x d G p)
      (fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p
        (SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame i)) = angleChartDensity x d G e p := by
  let c := literalOuterAngleCap x d G
  let a := capNativeChart x d e
  have h₀ : ContMDiffAt boundaryModel I2 ∞ (e.extend boundaryModel) (c p).val := OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp
  have ha : ContMDiffAt boundaryModel I2 ∞ a (c p) := h₀.comp (c p) (f := (Subtype.val : outgoingParameterOpen x d → S)) (contMDiff_subtype_val (n:=∞) (c p))
  have eq (v : ℝ×ℝ) : mfderiv J I2 (angleChartMap x d G e) p v =
      mfderiv boundaryModel I2 a (c p) (mfderiv J boundaryModel c p v) := by
    change mfderiv J I2 (a ∘ c) p v = _
    rw [mfderiv_comp p (ha.mdifferentiableAt (by simp)) ((literalOuterAngleCap_smooth x d G p).mdifferentiableAt (by simp))]; rfl
  unfold angleChartDensity; rw [det_eq_coordinate_formula]
  change cartesianArea _ = _
  rw [cartesianArea_value]
  have hn : swapAxes normalVector = (0,1) := by
    change (normalVector.ofLp 1,normalVector.ofLp 0) = _; simp [normalVector_apply_zero,normalVector_apply_one]
  have ht : swapAxes tangentVector = (1,0) := by
    change (tangentVector.ofLp 1,tangentVector.ofLp 0) = _; simp [tangentVector_apply_zero,tangentVector_apply_one]
  let L : (ℝ×ℝ) →L[ℝ] Plane := mfderiv J I2 (angleChartMap x d G e) p
  change _ = (L (swapAxes normalVector)) 0 * (L (swapAxes tangentVector)) 1 - (L (swapAxes tangentVector)) 0 * (L (swapAxes normalVector)) 1
  rw [hn,ht]
  have h0 : L (0,1) = mfderiv boundaryModel I2 a (c p) (mfderiv J boundaryModel c p (0,1)) := eq _
  have h1 : L (1,0) = mfderiv boundaryModel I2 a (c p) (mfderiv J boundaryModel c p (1,0)) := eq _
  rw [h0,h1]; rfl
theorem actualOuterAllFrame (r : ℝ) (p : ℝ × capAttachmentTimeOpen x d)
    (hr : ∀ e ∈ (sourceCapSurface x).core.orientation.charts, capAngleRaw x d G p ∈ e.source →
      0 < r * angleChartDensity x d G e p) (w : Fin 2 → ℝ×ℝ) :
    letI := G.surfaceCharts
    correctedOutRay x d r (literalOuterAngleCap x d G p)
      (fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p (w i)) ↔
      0 < G.surfaceOrientation.topForm (outgoingRetainedAngleParam x d p)
        (fun i => mfderiv J I2 (outgoingRetainedAngleParam x d) p (w i)) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let b := SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame
  let B : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ := (G.surfaceOrientation.topForm (outgoingRetainedAngleParam x d p)).toAlternatingMap.compLinearMap
    (mfderiv J I2 (outgoingRetainedAngleParam x d) p).toLinearMap
  have hb : 0 < B b := outgoingRetainedAngle_positive x d G p
  have hi : LinearIndependent ℝ b := by by_contra h; exact hb.ne' (B.map_linearDependent _ h)
  let bs := basisOfLinearIndependentOfCardEqFinrank hi (by simp)
  have bs_eq : (bs : Fin 2 → ℝ×ℝ) = b := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have eval (A : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) : A w = A b * bs.det w := by
    have hh := congrArg (fun L : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ => L w) (A.eq_smul_basis_det bs)
    simpa only [AlternatingMap.smul_apply,smul_eq_mul,bs_eq] using hh
  have iffB (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts) (hs : capAngleRaw x d G p ∈ e.source) :
      0 < r * capNativeArea x d e (literalOuterAngleCap x d G p)
        (fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p (w i)) ↔ 0 < B w := by
    let A : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ := (capNativeArea x d e (literalOuterAngleCap x d G p)).compLinearMap
      (mfderiv J boundaryModel (literalOuterAngleCap x d G) p).toLinearMap
    have hh : A b = angleChartDensity x d G e p := trueOuterArea_readback x d G e he p hs
    change 0 < r * A w ↔ _
    rw [eval A,eval B,←mul_assoc,hh]
    exact (mul_pos_iff_of_pos_left (hr e he hs)).trans (mul_pos_iff_of_pos_left hb).symm
  constructor
  · rintro ⟨e,he,hs,h⟩; exact (iffB e he hs).mp h
  · intro h
    obtain ⟨e,he,hs⟩ := (sourceCapSurface x).core.orientation.covers (capAngleRaw x d G p)
    exact ⟨e,he,hs,(iffB e he hs).mpr h⟩
#print axioms actualOuterAllFrame
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
