import CT01ActualOutgoingNativeParity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOriginalSurfaceRay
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



open CT01ActualOutgoingNativeParity CT01ActualOutgoingCapPolarFrame
open CT01ActualOutgoingRetRay CT01ActualOutgoingNativeRetSign CT01ActualOutgoingPostedFrame
def outNativeRay (out : outgoingParameterOpen x d → SigmaFrame → Prop)
    (z : outgoingParameterOpen x d) (w : SigmaFrame) : Prop :=
  let := originalSigmaChartedSpace x d G
  ∃ v : SigmaFrame, (∀ i, mfderiv boundaryModel I2 (pushedOutgoingToFull x d G) z (v i) = w i) ∧ out z v
def originalBranchRay (out : outgoingParameterOpen x d → SigmaFrame → Prop) :
    SurfacePiece x d G → SigmaFrame → Prop
  | .inl (.inl z) => outNativeRay x d G out z
  | .inl (.inr z) => inNativeRay x d G z
  | .inr z => retNativeRay x d G z
theorem originalRayOnlyOutgoing (P : GP01Data x d G)
    (out : outgoingParameterOpen x d → SigmaFrame → Prop)
    (h : ∀ (u : outgoingMeetsRetained x d G) v,
      outNativeRay x d G out u.val v ↔ retNativeRay x d G (toRetainedOuter x d G u) v)
    (p : SurfacePiece x d G) (w : SigmaFrame) :
    sigmaRayFromPieces x d G (originalBranchRay x d G out) (surfacePiecePoint x d G p) w ↔
      originalBranchRay x d G out p w :=
  actualSurfaceRay_glues x d G (originalBranchRay x d G out) (nativeIncomingAgreement x d G P) h p w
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
    have hc : MDifferentiableAt J boundaryModel c p :=
      (literalOuterAngleCap_smooth x d G p).mdifferentiableAt (by simp)
    have hh : mfderiv J I2 (a ∘ c) p =
        (mfderiv boundaryModel I2 a (c p)).comp (mfderiv J boundaryModel c p) :=
      mfderiv_comp p (ha.mdifferentiableAt (by simp)) hc
    exact congrArg (fun L : (ℝ×ℝ) →L[ℝ] Plane => L v) hh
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
def outgoingSign (P : GP01Data x d G) : ℝ := (outgoingAngleUniformSign x d G P).choose
theorem outgoingSign_spec (P : GP01Data x d G) : (outgoingSign x d G P = 1 ∨ outgoingSign x d G P = -1) ∧ ∀ (p : ℝ × capAttachmentTimeOpen x d) (e : SC), e ∈ (sourceCapSurface x).core.orientation.charts → capAngleRaw x d G p ∈ e.source → 0 < outgoingSign x d G P * angleChartDensity x d G e p :=
  (outgoingAngleUniformSign x d G P).choose_spec
theorem nativeOutgoingAgreement (P : GP01Data x d G) (u : outgoingMeetsRetained x d G) (w : SigmaFrame) :
    outNativeRay x d G (correctedOutRay x d (outgoingSign x d G P)) u.val w ↔
    retNativeRay x d G (toRetainedOuter x d G u) w := by
  obtain ⟨⟨c,t⟩,rfl⟩ := physicalOutgoingOverlapParam_surj x d G u
  obtain ⟨a,rfl⟩ := Circle.exp_surjective c
  let p : ℝ × capAttachmentTimeOpen x d := (a,t)
  let q := (Circle.exp a,t)
  let := G.surfaceCharts; let := G.surfaceManifold
  let := originalSigmaChartedSpace x d G; let := originalSigmaIsManifold x d G P
  have hr : toRetainedOuter x d G (physicalOutgoingOverlapParam x d G q) = actualOutgoingRetainedAngle x d G p := by
    apply (retainedInDivisor_open x d G).injective
    exact (toRetainedOuter_eq x d G _).trans ((actualOutgoingRetainedAngle_post x d G p).symm)
  change _ ↔ retNativeRay x d G (toRetainedOuter x d G (physicalOutgoingOverlapParam x d G q)) w
  rw [hr]
  have eq := literalOuterSigma_chain x d G P p
  have so := (literalOuterAngleCap_bijective x d G P p).2
  have sr : Surjective (mfderiv J I2 (outgoingRetainedAngleParam x d) p) := by
    apply ontoOfPositivePlaneFrame (W:=V2) (by simp) _ SourceOriginalSurfaceCollarFrame.originalSurfaceTimeAngularFrame (G.surfaceOrientation.topForm _).toAlternatingMap
    exact outgoingRetainedAngle_positive x d G p
  have H := actualOuterAllFrame x d G (outgoingSign x d G P) p ((outgoingSign_spec x d G P).2 p)
  constructor
  · rintro ⟨v,hv,hpos⟩
    choose z hz using fun i => so (v i)
    refine ⟨fun i => mfderiv J I2 (actualOutgoingRetainedAngle x d G) p (z i),fun i => (eq (z i)).symm.trans (by rw [hz];exact hv i),?_⟩
    have hh : (fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p (z i)) = v :=
      funext fun i => hz i
    have hpos' : correctedOutRay x d (outgoingSign x d G P) (literalOuterAngleCap x d G p)
        (fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p (z i)) :=
      hh.symm ▸ hpos
    have hp := (H z).mp hpos'
    have hR : (fun i => mfderiv J I2 (actualOutgoingRetainedAngle x d G) p (z i)) =
        (fun i => mfderiv J I2 (outgoingRetainedAngleParam x d) p (z i)) :=
      funext fun i => actualOutgoingRetainedAngle_derivative x d G p (z i)
    exact hR.symm ▸ hp
  · rintro ⟨v,hv,hpos⟩
    choose z hz using fun i => sr (v i)
    have hv' (i : Fin 2) := (actualOutgoingRetainedAngle_derivative x d G p (z i)).trans (hz i)
    refine ⟨fun i => mfderiv J boundaryModel (literalOuterAngleCap x d G) p (z i),fun i => (eq (z i)).trans (by rw [hv'];exact hv i),?_⟩
    apply (H z).mpr
    have hR : (fun i => mfderiv J I2 (outgoingRetainedAngleParam x d) p (z i)) = v :=
      funext fun i => hz i
    exact hR.symm ▸ hpos
def actualSigmaRay (P : GP01Data x d G) (y : OriginalSigma x d G) (w : SigmaFrame) : Prop :=
  sigmaRayFromPieces x d G (originalBranchRay x d G (correctedOutRay x d (outgoingSign x d G P))) y w
theorem actualSigmaRay_on_every_piece (P : GP01Data x d G) (z : SurfacePiece x d G) (w : SigmaFrame) :
    actualSigmaRay x d G P (surfacePiecePoint x d G z) w ↔
      originalBranchRay x d G (correctedOutRay x d (outgoingSign x d G P)) z w :=
  originalRayOnlyOutgoing x d G P _ (nativeOutgoingAgreement x d G P) z w
def writtenTimeAngleFrame (v w : Plane) : Plane→L[ℝ]Plane :=
  (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 0).smulRight v + (PiLp.proj 2 (fun _ : Fin 2=>ℝ) 1).smulRight w
theorem planeFrameDet (w : SigmaFrame) :
    LinearMap.det (writtenTimeAngleFrame (w 0) (w 1)).toLinearMap = cartesianArea (fun i => planeXY (w i)) := by
  rw [det_eq_coordinate_formula,cartesianArea_value]
  simp [writtenTimeAngleFrame,PiLp.proj_apply,normalVector_apply_zero,normalVector_apply_one,tangentVector_apply_zero,tangentVector_apply_one,planeXY]
theorem pushWrittenFrame (L : Plane →L[ℝ] Plane) (w : SigmaFrame) :
    writtenTimeAngleFrame (L (w 0)) (L (w 1)) = L.comp (writtenTimeAngleFrame (w 0) (w 1)) := by
  ext1 v
  simp [writtenTimeAngleFrame]
theorem capNativeChart_factor (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ e.source) :
    mfderiv boundaryModel I2 (capNativeChart x d e) z =
      (seifertChartCol x e z.val).comp (mfderiv boundaryModel boundaryModel (Subtype.val : outgoingParameterOpen x d → S) z) := by
  exact mfderiv_comp z ((OpenPartialHomeomorph.contMDiffAt_extend ((sourceCapSurface x).core.orientation.smooth he) hz).mdifferentiableAt (by simp)) ((contMDiff_subtype_val (n:=∞) z).mdifferentiableAt (by simp))
theorem capNativeArea_change (e f : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (hf : f ∈ (sourceCapSurface x).core.orientation.charts) (z : outgoingParameterOpen x d)
    (hz : z.val ∈ e.source ∩ f.source) (w : SigmaFrame) :
    ∃ k > (0:ℝ), capNativeArea x d f z w = k * capNativeArea x d e z w := by
  let T := transitionDerivative e f ((e.extend boundaryModel) z.val)
  obtain ⟨pos,hh⟩ := trueChartChain x e f he hf z.val hz
  let E : SigmaFrame := fun i => mfderiv boundaryModel I2 (capNativeChart x d e) z (w i)
  let F : SigmaFrame := fun i => mfderiv boundaryModel I2 (capNativeChart x d f) z (w i)
  have hf' (i) : F i = T (E i) := by
    dsimp only [E,F]; rw [capNativeChart_factor x d e he z hz.1,capNativeChart_factor x d f hf z hz.2]; exact hh _
  refine ⟨LinearMap.det T.toLinearMap,pos,?_⟩
  change cartesianArea (fun i => planeXY (F i)) = _ * cartesianArea (fun i => planeXY (E i))
  rw [←planeFrameDet F,←planeFrameDet E,hf' 0,hf' 1,pushWrittenFrame T E]
  exact LinearMap.det_comp _ _
theorem correctedOutRay_chart (r : ℝ) (e : SC) (he : e ∈ (sourceCapSurface x).core.orientation.charts)
    (z : outgoingParameterOpen x d) (hz : z.val ∈ e.source) (w : SigmaFrame) :
    correctedOutRay x d r z w ↔ 0 < r * capNativeArea x d e z w := by
  refine ⟨?_,fun h => ⟨e,he,hz,h⟩⟩
  rintro ⟨f,hf,hs,hp⟩
  obtain ⟨k,hk,eq⟩ := capNativeArea_change x d f e hf he z ⟨hs,hz⟩ w
  rw [eq,mul_left_comm]; exact mul_pos hk hp

#print axioms originalRayOnlyOutgoing
#print axioms trueOuterArea_readback
#print axioms actualOuterAllFrame
#print axioms nativeOutgoingAgreement
#print axioms actualSigmaRay_on_every_piece
#print axioms correctedOutRay_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualOriginalSurfaceRay
