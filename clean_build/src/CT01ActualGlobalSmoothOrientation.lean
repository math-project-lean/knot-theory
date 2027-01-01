import CT01ActualOriginalSurfaceRay
import CT01OriginalCompactSurfaceOrientationRealization
import CT01OriginalSurfaceBranchDiffeomorphisms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualGlobalSmoothOrientation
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

open CT01ActualOriginalSurfaceRay CT01ActualOutgoingNativeParity CT01OriginalSurfaceBranchDiffeomorphisms
open CT01OriginalCompactSurfaceOrientationRealization.SurfaceOrient
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CT01ActualOutgoingRetRay CT01ActualOutgoingPostedFrame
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
def planeAreaForm : Plane [⋀^Fin 2]→L[ℝ] ℝ :=
  let A := cartesianArea.compLinearMap planeXY
  { toContinuousMultilinearMap := { toMultilinearMap:=A.toMultilinearMap
                                    cont:= by
                                      change Continuous (fun w : Fin 2→Plane=> cartesianArea (fun i => planeXY (w i)))
                                      simp_rw [cartesianArea_value]
                                      unfold planeXY
                                      fun_prop }
    map_eq_zero_of_eq' := A.map_eq_zero_of_eq' }
theorem planeAreaForm_apply (w : SigmaFrame) : planeAreaForm w=cartesianArea (fun i=>planeXY (w i)) := rfl
def signedPlaneOrientation (r : ℝ) (hr : r≠0) : SmoothOrientation (n:=2) Plane where
  topForm := fun _=>r • planeAreaForm
  nonvanishing _ := by
    intro he
    have eq := congrArg (fun A : Plane [⋀^Fin 2]→L[ℝ] ℝ=>A (signedPlaneTest 1)) he
    simpa [ContinuousAlternatingMap.smul_apply,planeAreaForm_apply,signedPlaneTest_value] using (show False from by
      have hz : r*1=0 := by simpa [ContinuousAlternatingMap.smul_apply,smul_eq_mul,planeAreaForm_apply,signedPlaneTest_value] using (show (r • planeAreaForm) (signedPlaneTest 1)= (0:ℝ) from eq)
      exact hr (by simpa using hz))
  coefficients_smooth a := by
    have hm (z : Plane) : (mfderiv I2 I2 (⇑(extChartAt I2 a).symm) z : Plane →L[ℝ] Plane) = ContinuousLinearMap.id ℝ Plane := mfderiv_id
    have cc (z : Plane) : chartFrame a z=(fun i=>EuclideanSpace.basisFun (Fin 2) ℝ i) := by funext i; unfold chartFrame; rw [hm]; rfl
    refine (contDiffOn_const (c:=(r • planeAreaForm) (fun i=>EuclideanSpace.basisFun (Fin 2) ℝ i))).congr ?_
    intro z hz; rw [cc]; rfl
local notation "Y" => OriginalSigma x d G
variable (P : GP01Data x d G)
local notation "R" => actualSigmaRay x d G P
abbrev physInImage := GP031046.pieceImage (incomingDiskInDivisor_isOpenEmbedding x d G)
abbrev physOutImage := GP031046.pieceImage (pushedOutgoingToFull_isOpenEmbedding x d G)
abbrev physRetImage := GP031046.pieceImage (retainedInDivisor_open x d G)
section
theorem actualIncomingRealizedPatch (p₀ : physicalIncomingDisk)
    : letI := originalSigmaChartedSpace x d G
      ∀ (D : Diffeomorph I2 I2 physicalIncomingDisk (physInImage x d G) ∞)
    (_hD : ∀p,(D p).val=incomingDiskInDivisor x d G p),    ∃C : RealizedPatch Y R,incomingDiskInDivisor x d G p₀∈C.U := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  intro D hD
  apply patchFromActualBranch I2 (incomingDiskInDivisor_isOpenEmbedding x d G) D hD p₀ ⊤
    (Subtype.val : physicalIncomingDisk→Plane) contMDiff_subtype_val.contMDiffOn (by trivial)
    (signedPlaneOrientation 1 one_ne_zero) (fun p _=>(actualBranch_bijective x d G P).2.1 p |>.2)
  intro p _ w
  rw [show R (incomingDiskInDivisor x d G p) w ↔ inNativeRay x d G p w from
    actualSigmaRay_on_every_piece x d G P (.inl (.inr p)) w]
  unfold inNativeRay
  simp only [openModelInclusion_mfderiv_eq_id,signedPlaneOrientation,one_smul]
  rfl
theorem actualRetainedRealizedPatch (p₀ : originalSurfacePortion x d G)
    : letI := originalSigmaChartedSpace x d G
      letI := G.surfaceCharts
      ∀ (D : Diffeomorph I2 I2 (originalSurfacePortion x d G) (physRetImage x d G) ∞)
    (_hD : ∀p,(D p).val=retainedInDivisor x d G p),    ∃C : RealizedPatch Y R,retainedInDivisor x d G p₀∈C.U := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := G.surfaceCharts; let := G.surfaceManifold; let := G.surfaceT2
  intro D hD
  apply patchFromActualBranch I2 (retainedInDivisor_open x d G) D hD p₀ ⊤
    (Subtype.val : originalSurfacePortion x d G→Completion.Surface d.disk) contMDiff_subtype_val.contMDiffOn (by trivial)
    G.surfaceOrientation (fun p _=>(actualBranch_bijective x d G P).2.2 p |>.2)
  intro p _ w
  rw [show R (retainedInDivisor x d G p) w ↔ retNativeRay x d G p w from
    actualSigmaRay_on_every_piece x d G P (.inr p) w]
  unfold retNativeRay; simp only [openModelInclusion_mfderiv_eq_id]; rfl
theorem actualOutgoingRealizedPatch (p₀ : outgoingParameterOpen x d)
    : letI := originalSigmaChartedSpace x d G
      ∀ (D : Diffeomorph boundaryModel I2 (outgoingParameterOpen x d) (physOutImage x d G) ∞)
    (_hD : ∀p,(D p).val=pushedOutgoingToFull x d G p),    ∃C : RealizedPatch Y R,pushedOutgoingToFull x d G p₀∈C.U := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  intro D hD
  obtain ⟨e,he,hs⟩ := (sourceCapSurface x).core.orientation.covers p₀.val
  let U : TopologicalSpace.Opens (outgoingParameterOpen x d) :=
    ⟨Subtype.val ⁻¹' e.source,e.open_source.preimage continuous_subtype_val⟩
  let r := outgoingSign x d G P
  have hn : r≠0 := by rcases (outgoingSign_spec x d G P).1 with h|h <;> change r=_ at h <;> rw [h] <;> norm_num
  have gs : ContMDiffOn boundaryModel I2 ∞ (capNativeChart x d e) U := by
    intro p hp; exact ((OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hp).comp p
      (f:=(Subtype.val : outgoingParameterOpen x d→S)) (contMDiff_subtype_val (n:=∞) p)).contMDiffWithinAt
  apply patchFromActualBranch boundaryModel (pushedOutgoingToFull_isOpenEmbedding x d G) D hD p₀ U
    (capNativeChart x d e) gs hs (signedPlaneOrientation r hn) (fun p _=>(actualBranch_bijective x d G P).1 p |>.2)
  intro p hp w
  rw [show R (pushedOutgoingToFull x d G p) w ↔ outNativeRay x d G (correctedOutRay x d r) p w from
    actualSigmaRay_on_every_piece x d G P (.inl (.inl p)) w]
  unfold outNativeRay
  simp only [correctedOutRay_chart x d r e he p hp,signedPlaneOrientation]
  rfl
end
theorem actualSigmaSmoothOrientation (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ∃O : SmoothOrientation (n:=2) Y,∀q w,0<O.topForm q w ↔ actualSigmaRay x d G P q w := by
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  let := originalSigma_compact x d G; let := originalSigmaHausdorff x d G
  apply compactRealization _ (actualSigmaRay_nonempty x d G P)
  intro q
  obtain ⟨z,rfl⟩ := surfacePiecePoint_surjective x d G q
  rcases z with (z|z)|z
  · exact actualOutgoingRealizedPatch x d G P z (outSigmaBranchDiffeomorph x d G P) (fun _=>rfl)
  · exact actualIncomingRealizedPatch x d G P z (inSigmaBranchDiffeomorph x d G P) (fun _=>rfl)
  · let := G.surfaceCharts; let := G.surfaceManifold
    exact actualRetainedRealizedPatch x d G P z (retSigmaBranchDiffeomorph x d G P) (fun _=>rfl)
theorem imageFrameRecognition (j : Plane → Plane) (hj : Injective j) (rFrame : SigmaFrame → Prop) (w : SigmaFrame) :
    (∃ v : SigmaFrame, (∀ i, j (v i) = j (w i)) ∧ rFrame v) ↔ rFrame w := by
  constructor
  · rintro ⟨v,eq,h⟩; exact (funext fun i => hj (eq i)) ▸ h
  · exact fun h => ⟨w,fun _ => rfl,h⟩
theorem actualSigmaIncomingCalibration (P : GP01Data x d G) (z : physicalIncomingDisk) (v : SigmaFrame) :
    letI := originalSigmaChartedSpace x d G
    actualSigmaRay x d G P (incomingDiskInDivisor x d G z)
      (fun i => mfderiv I2 I2 (incomingDiskInDivisor x d G) z (v i)) ↔
      0 < cartesianArea (fun i => planeXY (v i)) := by
  let := originalSigmaChartedSpace x d G
  let j : Plane →L[ℝ] Plane := mfderiv I2 I2 (incomingDiskInDivisor x d G) z
  have eq := actualSigmaRay_on_every_piece x d G P (.inl (.inr z)) (fun i => j (v i))
  exact eq.trans (imageFrameRecognition j ((actualBranch_bijective x d G P).2.1 z).1 _ v)
theorem actualSigmaRetainedCalibration (P : GP01Data x d G) (z : originalSurfacePortion x d G) (v : SigmaFrame) :
    letI := originalSigmaChartedSpace x d G; let := G.surfaceCharts
    actualSigmaRay x d G P (retainedInDivisor x d G z)
      (fun i => mfderiv I2 I2 (retainedInDivisor x d G) z (v i)) ↔
      0 < G.surfaceOrientation.topForm z.val v := by
  let := originalSigmaChartedSpace x d G; let := G.surfaceCharts
  let j : Plane →L[ℝ] Plane := mfderiv I2 I2 (retainedInDivisor x d G) z
  have eq := actualSigmaRay_on_every_piece x d G P (.inr z) (fun i => j (v i))
  exact eq.trans (imageFrameRecognition j ((actualBranch_bijective x d G P).2.2 z).1 _ v)
theorem actualSigmaSeifertCalibration (P : GP01Data x d G) (z : outgoingParameterOpen x d) (v : SigmaFrame)
    (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts) (hs : z.val ∈ e.source) :
    letI := originalSigmaChartedSpace x d G
    actualSigmaRay x d G P (pushedOutgoingToFull x d G z)
      (fun i => mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z (v i)) ↔
      0 < outgoingSign x d G P * capNativeArea x d e z v := by
  let := originalSigmaChartedSpace x d G
  let j : Plane →L[ℝ] Plane := mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z
  have eq := actualSigmaRay_on_every_piece x d G P (.inl (.inl z)) (fun i => j (v i))
  exact (eq.trans (imageFrameRecognition j ((actualBranch_bijective x d G P).1 z).1 _ v)).trans
    (correctedOutRay_chart x d _ e he z hs v)

theorem actualThreePieceOrientation (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G; let := G.surfaceCharts
    ∃O : SmoothOrientation (n:=2) (OriginalSigma x d G),
    (∀ y w,0<O.topForm y w ↔ actualSigmaRay x d G P y w) ∧
    (∀ (z : physicalIncomingDisk) (w : SigmaFrame),
      0<O.topForm (incomingDiskInDivisor x d G z) (fun i=>mfderiv I2 I2 (incomingDiskInDivisor x d G) z (w i)) ↔
        0<cartesianArea (fun i=>planeXY (w i))) ∧
    (∀ (z : originalSurfacePortion x d G) (w : SigmaFrame),
      0<O.topForm (retainedInDivisor x d G z) (fun i=>mfderiv I2 I2 (retainedInDivisor x d G) z (w i)) ↔
        0<G.surfaceOrientation.topForm z.val w) ∧
    ∀ (z : outgoingParameterOpen x d) (w : SigmaFrame) (e : SC),e∈(sourceCapSurface x).core.orientation.charts → z.val∈e.source →
      (0<O.topForm (pushedOutgoingToFull x d G z) (fun i=>mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z (w i)) ↔
        0<outgoingSign x d G P*capNativeArea x d e z w) := by
  let := originalSigmaChartedSpace x d G; let := G.surfaceCharts
  obtain ⟨O,ho⟩ := actualSigmaSmoothOrientation x d G P
  exact ⟨O,ho,fun z w=>(ho _ _).trans (actualSigmaIncomingCalibration x d G P z w),
    fun z w=>(ho _ _).trans (actualSigmaRetainedCalibration x d G P z w),
    fun z w e he hz=>(ho _ _).trans (actualSigmaSeifertCalibration x d G P z w e he hz)⟩
#print axioms actualThreePieceOrientation

theorem actualSigmaSmoothOrientation_positive_clockAngle (P : GP01Data x d G) :
    letI := originalSigmaChartedSpace x d G
    ∃ O : SmoothOrientation (n:=2) Y,
      (∀ q w, 0 < O.topForm q w ↔ actualSigmaRay x d G P q w) ∧
      ∀ p : ℝ × capAttachmentTimeOpen x d,
        0 < O.topForm (actualPostedOutgoingAngle x d G p)
          (fun i => mfderiv SourceOriginalSurfaceCollarFrame.SurfaceAngleTimeModel I2 (actualPostedOutgoingAngle x d G) p (SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame i)) := by
  let := originalSigmaChartedSpace x d G
  obtain ⟨O,hO⟩ := actualSigmaSmoothOrientation x d G P
  refine ⟨O,hO,?_⟩
  intro p
  let w : SigmaFrame := fun i => mfderiv SourceOriginalSurfaceCollarFrame.SurfaceAngleTimeModel I2 (actualPostedOutgoingAngle x d G) p
    (SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame i)
  have h := (actualSigmaRay_on_every_piece x d G P
    (.inr (actualOutgoingRetainedAngle x d G p)) w).mpr (actualPostedOutgoingAngle_clock_first x d G P p)
  change actualSigmaRay x d G P (retainedInDivisor x d G (actualOutgoingRetainedAngle x d G p)) w at h
  rw [actualOutgoingRetainedAngle_post] at h
  exact (hO _ w).mpr h

universe u
theorem actual_original_positive_surface_orientation (n : ℕ) (R0 : ASDSetup.Raw.{u} d.disk n x.omega) :
    letI := originalSigmaChartedSpace x d R0.completion; let := R0.completion.surfaceCharts
    ∃O : SmoothOrientation (n:=2) (OriginalSigma x d R0.completion),
    (∀ y w,0<O.topForm y w ↔ actualSigmaRay x d R0.completion (actual_same_completion x d n R0) y w) ∧
    (∀ (z : physicalIncomingDisk) (w : SigmaFrame),
      0<O.topForm (incomingDiskInDivisor x d R0.completion z) (fun i=>mfderiv I2 I2 (incomingDiskInDivisor x d R0.completion) z (w i)) ↔
        0<cartesianArea (fun i=>planeXY (w i))) ∧
    (∀ (z : originalSurfacePortion x d R0.completion) (w : SigmaFrame),
      0<O.topForm (retainedInDivisor x d R0.completion z) (fun i=>mfderiv I2 I2 (retainedInDivisor x d R0.completion) z (w i)) ↔
        0<R0.completion.surfaceOrientation.topForm z.val w) ∧
    ∀ (z : outgoingParameterOpen x d) (w : SigmaFrame) (e : SC),e∈(sourceCapSurface x).core.orientation.charts → z.val∈e.source →
      (0<O.topForm (pushedOutgoingToFull x d R0.completion z) (fun i=>mfderiv boundaryModel I2 (pushedOutgoingToFull x d R0.completion) z (w i)) ↔
        0<outgoingSign x d R0.completion (actual_same_completion x d n R0)*capNativeArea x d e z w) :=
  actualThreePieceOrientation x d R0.completion (actual_same_completion x d n R0)
#print axioms actual_original_positive_surface_orientation

#print axioms actualSigmaSmoothOrientation_positive_clockAngle
#print axioms actualSigmaRay_nonempty
#print axioms actualOutgoingRealizedPatch
#print axioms actualIncomingRealizedPatch
#print axioms actualRetainedRealizedPatch
#print axioms actualSigmaSmoothOrientation
#print axioms actualSigmaIncomingCalibration
#print axioms actualSigmaRetainedCalibration
#print axioms actualSigmaSeifertCalibration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualGlobalSmoothOrientation
