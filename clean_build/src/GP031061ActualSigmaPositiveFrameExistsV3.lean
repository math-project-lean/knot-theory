import GP031061CorrectedRayEveryTrueChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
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

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031059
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





theorem surfaceTopForm_pos (A : Plane [⋀^Fin 2]→L[ℝ] ℝ) (hA : A ≠ 0) : ∃ v, 0 < A v := by
  classical
  have h : ∃ w : SigmaFrame, A w ≠ 0 := by
    by_contra! hb
    apply hA; ext w; exact hb w
  obtain ⟨w,hw⟩ := h
  rcases lt_or_gt_of_ne hw with h|h
  · refine ⟨Function.update w 0 ((-1:ℝ) • w 0),?_⟩
    change 0 < A.toAlternatingMap _
    rw [AlternatingMap.map_update_smul]
    simp only [Function.update_eq_self,neg_one_smul,neg_pos]
    exact h
  · exact ⟨w,h⟩
theorem capNativeChart_bijective (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ e.source) :
    Bijective (mfderiv boundaryModel I2 (capNativeChart x d e) z) := by
  have es : e ∈ IsManifold.maximalAtlas boundaryModel 1 S := by
    apply IsManifold.maximalAtlas_subset_of_le (n:=∞) (by simp)
    exact (sourceCapSurface x).core.orientation.smooth he
  have ec : Injective (seifertChartCol x e z.val) := (isInvertible_mfderiv_extend es hz).injective
  have hi : Injective (mfderiv boundaryModel I2 (capNativeChart x d e) z) := by
    rw [capNativeChart_factor x d e he z hz]
    exact ec.comp ((Manifold.IsSmoothEmbedding.of_opens (I:=boundaryModel) (n:=∞) (outgoingParameterOpen x d)).isImmersion.mfderiv_injective (by simp) z)
  exact ⟨hi,(LinearMap.linearEquivOfInjective (mfderiv boundaryModel I2 (capNativeChart x d e) z).toLinearMap hi (by rfl)).surjective⟩
def signedPlaneTest (r : ℝ) : SigmaFrame := ![r • normalVector,tangentVector]
theorem signedPlaneTest_value (r : ℝ) : cartesianArea (fun i => planeXY (signedPlaneTest r i)) = r := by
  rw [cartesianArea_value]
  simp [planeXY,signedPlaneTest,normalVector_apply_zero,normalVector_apply_one,tangentVector_apply_zero,tangentVector_apply_one]
theorem actualSigmaRay_nonempty (P : GP01Data x d G) (y : OriginalSigma x d G) :
    ∃ w, actualSigmaRay x d G P y w := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  obtain ⟨q,rfl⟩ := surfacePiecePoint_surjective x d G y
  have choosePiece (w : SigmaFrame) (h : originalBranchRay x d G (correctedOutRay x d (outgoingSign x d G P)) q w) :
      ∃ v, actualSigmaRay x d G P (surfacePiecePoint x d G q) v :=
    ⟨w,(actualSigmaRay_on_every_piece x d G P q w).mpr h⟩
  rcases q with (q|q)|q
  · let r := outgoingSign x d G P
    obtain ⟨e,he,hs⟩ := (sourceCapSurface x).core.orientation.covers q.val
    choose v hv using fun i => (capNativeChart_bijective x d e he q hs).2 (signedPlaneTest r i)
    apply choosePiece (fun i => mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) q (v i))
    refine ⟨v,fun _ => rfl, (correctedOutRay_chart x d r e he q hs v).mpr ?_⟩
    change 0 < r * cartesianArea (fun i => planeXY (mfderiv boundaryModel I2 (capNativeChart x d e) q (v i)))
    simp_rw [hv]; rw [signedPlaneTest_value]
    rcases (outgoingSign_spec x d G P).1 with h|h <;> change r = _ at h <;> rw [h] <;> norm_num
  · let v := signedPlaneTest 1
    apply choosePiece (fun i => mfderiv I2 I2 (incomingDiskInDivisor x d G) q (v i))
    refine ⟨v,fun _ => rfl,?_⟩
    change 0 < cartesianArea (fun i => planeXY (signedPlaneTest 1 i))
    rw [signedPlaneTest_value]; norm_num
  · obtain ⟨v,hv⟩ := surfaceTopForm_pos (G.surfaceOrientation.topForm q.val) (G.surfaceOrientation.nonvanishing _)
    apply choosePiece (fun i => mfderiv I2 I2 (retainedInDivisor x d G) q (v i))
    exact ⟨v,fun _ => rfl,hv⟩
#print axioms actualSigmaRay_nonempty
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031061
