import KnotHolonomy.ProofExecution20261021.SourceNormalizedBHolonomyReadback
import KnotHolonomy.ProofExecution20261021.SourceNativeCollarGaugeTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.OriginalDeRhamEquivalence

/- Source-only P7: actual baseline, same P0, original closed/exact quotient.
   No Native/registration/intake has been performed for this new wrapper. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Topology Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Handoff20261011
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261021
open SourceNativeCollarGaugeTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

namespace KnotHolonomy.ProofExecution20261021.SourceActualBaselineCompactGaugeR2

local instance complementLPC (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:01:CASTS_NOT_PASS")
  Lean.logInfo "P7:01:CASTS_NOT_PASS"

abbrev sourceK (m : ℕ) : Representative := SourceMarkedFamilyAlignment.sourceRepresentative m

abbrev baselineSource (m : ℕ) (hm : 2 ≤ m) : ChernSimonsFunctional.SmoothForm (sourceK m) :=
  SourceNFScalarReadbackV2.sourceReferenceAF m hm (HonestLift.birthResidue m hm).val

abbrev baselineNormalized (m : ℕ) (hm : 2 ≤ m) : ChernSimonsFunctional.SmoothForm (sourceK m) :=
  SourceOriginalCollarGaugeNormalization.referenceB m hm (HonestLift.birthResidue m hm).val

private theorem sourceK_function :
    sourceK = SourceMarkedFamilyAlignment.sourceRepresentative := rfl

private theorem baselineSource_function :
    baselineSource = fun m hm =>
      SourceNFScalarReadbackV2.sourceReferenceAF m hm (HonestLift.birthResidue m hm).val := rfl

private theorem baselineNormalized_function :
    baselineNormalized = fun m hm =>
      SourceOriginalCollarGaugeNormalization.referenceB m hm (HonestLift.birthResidue m hm).val := rfl

theorem baselineSource_flat (m : ℕ) (hm : 2 ≤ m) :
    ∀ p, complementCurvature (sourceK m) (baselineSource m hm).form p = 0 := by
  rw [baselineSource, SourceNFScalarReadbackV2.sourceReferenceAF_eq_fixedReference m hm,
    SourceCanonicalHolonomyReadback.fixedReference_eq_framedPullback m hm]
  exact SourceNativePullbackNaturality.framedPullback_flat
    (SourceCanonicalHolonomyReadback.fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl
    (HonestLift.retainedReference m hm (HonestLift.birthResidue m hm))
    (SourceCanonicalHolonomyReadback.retainedReference_flat m hm (HonestLift.birthResidue m hm))

theorem baselineNormalized_flat (m : ℕ) (hm : 2 ≤ m) :
    ∀ p, complementCurvature (sourceK m) (baselineNormalized m hm).form p = 0 :=
  SourceNormalizedBHolonomyReadback.referenceB_flat m hm (HonestLift.birthResidue m hm)

theorem baselineRho_eq (m : ℕ) (hm : 2 ≤ m) :
    complementFlatHolonomy (sourceK m) (baselineNormalized m hm).form
      (baselineNormalized m hm).mem_su2 (baselineNormalized m hm).smooth
      (baselineNormalized_flat m hm) (SourceCanonicalHolonomyReadback.sourceBasepoint m) =
    complementFlatHolonomy (sourceK m) (baselineSource m hm).form
      (baselineSource m hm).mem_su2 (baselineSource m hm).smooth
      (baselineSource_flat m hm) (SourceCanonicalHolonomyReadback.sourceBasepoint m) := by
  have h := SourceNormalizedBHolonomyReadback.referenceB_based_holonomy m hm
    (HonestLift.birthResidue m hm)
  simpa only [baselineSource, baselineNormalized, sourceK,
    SourceCanonicalHolonomyReadback.nativeSourceRepresentation,
    SourceNFScalarReadbackV2.sourceReferenceAF, SourceNFScalarReadbackV2.targetReferenceSmooth,
    HonestLift.retainedReference, SourceCanonicalHolonomyReadback.fixedMap] using h

-- Equality transport is the only operation on the flat carrier here.
@[irreducible] private def castClosed {K : Representative} {b : Complement K}
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    {rho sigma : FundamentalGroup (Complement K) b →* SU2} (h : rho = sigma) :
    complementClosedOneForms K b p rho ≃ₗ[ℝ] complementClosedOneForms K b p sigma := by
  subst sigma
  exact LinearEquiv.refl ℝ _

private theorem castClosed_apply {K : Representative} {b : Complement K}
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    {rho sigma : FundamentalGroup (Complement K) b →* SU2} (h : rho = sigma)
    (a : complementClosedOneForms K b p rho) (x : Complement K)
    (v : TangentSpace (𝓡 3) x) :
    (show su2 from (castClosed p h a).val x v) = (show su2 from a.val x v) := by
  subst sigma
  unfold castClosed
  rfl

private theorem flat_class_cast_back {K : Representative} {b : Complement K}
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    {rhoB rhoA : FundamentalGroup (Complement K) b →* SU2} (h : rhoB = rhoA)
    (a : complementClosedOneForms K b p rhoA) :
    Eq.mp (congrArg (fun rho => (groupCohomology.H1 (adjointRep rho) : Type)) h)
      (complementDeRhamToGroupH1 K b p rhoB
        ((complementExactOneForms K b p rhoB).mkQ (castClosed p h.symm a))) =
    complementDeRhamToGroupH1 K b p rhoA ((complementExactOneForms K b p rhoA).mkQ a) := by
  subst rhoA
  unfold castClosed
  rfl

private theorem quotient_equiv_symm_mkQ {X Y : Type}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (S : Submodule ℝ X) (T : Submodule ℝ Y) (e : X ≃ₗ[ℝ] Y)
    (he : S.map e.toLinearMap = T) (y : Y) :
    (Submodule.Quotient.equiv S T e he).symm (T.mkQ y) = S.mkQ (e.symm y) := rfl

private theorem reconstructedH1_mk (K : Representative)
    (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ x, complementCurvature K A.form x = 0) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (a : complementClosedOneForms K b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hflat b)) :
    complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hflat b p
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ
        (complementClosedReconstruction K A.form A.mem_su2 A.smooth hflat b p a)) =
    complementDeRhamToGroupH1 K b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hflat b)
      ((complementExactOneForms K b p
        (complementFlatHolonomy K A.form A.mem_su2 A.smooth hflat b)).mkQ a) := by
  unfold complementOriginalDeRhamToGroupH1
  change complementDeRhamToGroupH1 K b p _
    ((complementNativeDeRhamReconstruction K A.form A.mem_su2 A.smooth hflat b p).symm
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ
        (complementClosedReconstruction K A.form A.mem_su2 A.smooth hflat b p a))) = _
  rw [complementNativeDeRhamReconstruction, quotient_equiv_symm_mkQ,
    LinearEquiv.symm_apply_apply]

private def frame (K : Representative) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ x, complementCurvature K A.form x = 0) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x) (x : Complement K) : SU2 :=
  complementFlatTransport K A.form A.mem_su2 A.smooth hflat
    (localFrameAt p ((complementSimplyConnectedOpenCover K).simplyConnected
      ((complementSimplyConnectedOpenCover K).indexAt x)) x)

private theorem reconstruction_value (K : Representative) (A : ChernSimonsFunctional.SmoothForm K)
    (hflat : ∀ x, complementCurvature K A.form x = 0) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (a : complementClosedOneForms K b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hflat b))
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (complementClosedReconstruction K A.form A.mem_su2 A.smooth hflat b p a).val x v =
      adjointLinear (frame K A hflat b p x) (a.val x v) := rfl

@[irreducible] private def closedTransportCore (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (rA rB : FundamentalGroup (Complement K) b →* SU2)
    (eA : complementClosedOneForms K b p rA ≃ₗ[ℝ]
      complementOriginalClosedOneForms K A.form A.mem_su2)
    (eB : complementClosedOneForms K b p rB ≃ₗ[ℝ]
      complementOriginalClosedOneForms K B.form B.mem_su2) (hr : rB = rA) :
    complementOriginalClosedOneForms K A.form A.mem_su2 →
      complementOriginalClosedOneForms K B.form B.mem_su2 :=
  fun BS => eB (castClosed p hr.symm (eA.symm BS))

set_option maxHeartbeats 150000 in
private theorem closedTransportCore_function (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (rA rB : FundamentalGroup (Complement K) b →* SU2)
    (eA : complementClosedOneForms K b p rA ≃ₗ[ℝ]
      complementOriginalClosedOneForms K A.form A.mem_su2)
    (eB : complementClosedOneForms K b p rB ≃ₗ[ℝ]
      complementOriginalClosedOneForms K B.form B.mem_su2) (hr : rB = rA) :
    closedTransportCore K A B b p rA rB eA eB hr =
      fun (BS : complementOriginalClosedOneForms K A.form A.mem_su2) =>
        eB (castClosed p hr.symm (eA.symm BS)) := by
  unfold closedTransportCore
  rfl

set_option maxHeartbeats 150000 in
private theorem closedTransportCore_apply (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (rA rB : FundamentalGroup (Complement K) b →* SU2)
    (eA : complementClosedOneForms K b p rA ≃ₗ[ℝ]
      complementOriginalClosedOneForms K A.form A.mem_su2)
    (eB : complementClosedOneForms K b p rB ≃ₗ[ℝ]
      complementOriginalClosedOneForms K B.form B.mem_su2) (hr : rB = rA)
    (tA tB g : Complement K → SU2)
    (hVA : ∀ a x v, (eA a).val x v = adjointLinear (tA x) (a.val x v))
    (hVB : ∀ a x v, (eB a).val x v = adjointLinear (tB x) (a.val x v))
    (hg : ∀ x, tB x = g x * tA x)
    (BS : complementOriginalClosedOneForms K A.form A.mem_su2)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (closedTransportCore K A B b p rA rB eA eB hr BS).val x v =
      adjointLinear (g x) (BS.val x v) := by
  let a := eA.symm BS
  have ha : eA a = BS := eA.apply_symm_apply BS
  have hav : (eA a).val x v = BS.val x v := congrArg (fun C => C.val x v) ha
  have hcv := castClosed_apply p hr.symm a x v
  unfold closedTransportCore
  calc
    _ = adjointLinear (tB x) ((castClosed p hr.symm a).val x v) := hVB _ x v
    _ = adjointLinear (tB x) (a.val x v) := congrArg (adjointLinear (tB x)) hcv
    _ = adjointLinear (g x) (adjointLinear (tA x) (a.val x v)) := by
      rw [hg x, adjointLinear_mul]
      rfl
    _ = adjointLinear (g x) ((eA a).val x v) := congrArg (adjointLinear (g x)) (hVA a x v).symm
    _ = adjointLinear (g x) (BS.val x v) := congrArg (adjointLinear (g x)) hav

set_option maxHeartbeats 150000 in
private theorem closedTransportCore_class (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (rA rB : FundamentalGroup (Complement K) b →* SU2)
    (eA : complementClosedOneForms K b p rA ≃ₗ[ℝ]
      complementOriginalClosedOneForms K A.form A.mem_su2)
    (eB : complementClosedOneForms K b p rB ≃ₗ[ℝ]
      complementOriginalClosedOneForms K B.form B.mem_su2) (hr : rB = rA)
    (fA : ComplementOriginalNativeDeRhamH1 K A.form A.mem_su2 A.smooth →
      groupCohomology.H1 (adjointRep rA))
    (fB : ComplementOriginalNativeDeRhamH1 K B.form B.mem_su2 B.smooth →
      groupCohomology.H1 (adjointRep rB))
    (hFA : ∀ a, fA ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ (eA a)) =
      complementDeRhamToGroupH1 K b p rA ((complementExactOneForms K b p rA).mkQ a))
    (hFB : ∀ a, fB ((complementOriginalExactOneForms K B.form B.mem_su2 B.smooth).mkQ (eB a)) =
      complementDeRhamToGroupH1 K b p rB ((complementExactOneForms K b p rB).mkQ a))
    (BS : complementOriginalClosedOneForms K A.form A.mem_su2) :
    Eq.mp (congrArg (fun r => (groupCohomology.H1 (adjointRep r) : Type)) hr)
      (fB ((complementOriginalExactOneForms K B.form B.mem_su2 B.smooth).mkQ
        (closedTransportCore K A B b p rA rB eA eB hr BS))) =
    fA ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS) := by
  let a := eA.symm BS
  have ha : eA a = BS := eA.apply_symm_apply BS
  unfold closedTransportCore
  calc
    _ = Eq.mp (congrArg (fun r => (groupCohomology.H1 (adjointRep r) : Type)) hr)
        (complementDeRhamToGroupH1 K b p rB
          ((complementExactOneForms K b p rB).mkQ (castClosed p hr.symm a))) :=
      congrArg (Eq.mp (congrArg (fun r => (groupCohomology.H1 (adjointRep r) : Type)) hr)) (hFB _)
    _ = complementDeRhamToGroupH1 K b p rA ((complementExactOneForms K b p rA).mkQ a) :=
      flat_class_cast_back p hr a
    _ = fA ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS) :=
      (hFA a).symm.trans (congrArg (fun C =>
        fA ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ C)) ha)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:02:ACTUAL_TRANSPORT_NOT_PASS")
  Lean.logInfo "P7:02:ACTUAL_TRANSPORT_NOT_PASS"

set_option maxHeartbeats 150000 in
-- Specialize the reconstruction equations while K/A/B are still generic.
-- Actual SOURCE proofs then substitute only K/A/B/hflat, avoiding repeated
-- actual LinearEquiv argument type checking at each source expression.
set_option maxHeartbeats 150000 in
private theorem reconstructionCore_function (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (hA : ∀ x, complementCurvature K A.form x = 0)
    (hB : ∀ x, complementCurvature K B.form x = 0)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (hr : complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b =
      complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b) :
    closedTransportCore K A B b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b)
      (complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b)
      (complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p)
      (complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p) hr =
      fun (BS : complementOriginalClosedOneForms K A.form A.mem_su2) =>
        complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p
          (castClosed p hr.symm
            ((complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p).symm BS)) := by
  exact closedTransportCore_function K A B b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b)
      (complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b)
      (complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p)
      (complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p) hr

set_option maxHeartbeats 150000 in
private theorem reconstructionCore_apply (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (hA : ∀ x, complementCurvature K A.form x = 0)
    (hB : ∀ x, complementCurvature K B.form x = 0)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (hr : complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b =
      complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b)
    (g : Complement K → SU2)
    (hg : ∀ x, frame K B hB b p x = g x * frame K A hA b p x)
    (BS : complementOriginalClosedOneForms K A.form A.mem_su2)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (closedTransportCore K A B b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b)
      (complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b)
      (complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p)
      (complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p) hr BS).val x v =
      adjointLinear (g x) (BS.val x v) := by
  exact closedTransportCore_apply K A B b p
      (complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b)
      (complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b)
      (complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p)
      (complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p) hr
    (frame K A hA b p) (frame K B hB b p) g
    (reconstruction_value K A hA b p) (reconstruction_value K B hB b p)
    hg BS x v

set_option maxHeartbeats 150000 in
private theorem reconstructionComposition_apply (K : Representative) (A B : ChernSimonsFunctional.SmoothForm K)
    (hA : ∀ x, complementCurvature K A.form x = 0)
    (hB : ∀ x, complementCurvature K B.form x = 0)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (hr : complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b =
      complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b)
    (g : Complement K → SU2)
    (hg : ∀ x, frame K B hB b p x = g x * frame K A hA b p x)
    (BS : complementOriginalClosedOneForms K A.form A.mem_su2)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    (complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p
      (castClosed p hr.symm
        ((complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p).symm BS))).val x v =
      adjointLinear (g x) (BS.val x v) := by
  have he := congrFun (reconstructionCore_function K A B hA hB b p hr) BS
  have hv := congrArg
    (fun C : complementOriginalClosedOneForms K B.form B.mem_su2 => C.val x v) he
  exact hv.symm.trans (reconstructionCore_apply K A B hA hB b p hr g hg BS x v)



private theorem frame_gauge (K : Representative)
    (A B : ChernSimonsFunctional.SmoothForm K)
    (hA : ∀ x, complementCurvature K A.form x = 0)
    (hB : ∀ x, complementCurvature K B.form x = 0)
    (b : Complement K) (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (G : Gauge K) (hAB : manifoldGaugeTransform (𝓡 3) A.form G.val = B.form)
    (hb : G.val b = 1) (x : Complement K) :
    frame K B hB b p x = G.val x * frame K A hA b p x := by
  have ht := parallelFrameTransport_gauge (E := ComplementCoordinates)
    (complementParallelCover K A.form A.mem_su2 A.smooth hA) A.form
    (complementParallelFrame K A.form A.mem_su2 A.smooth hA)
    (complementParallelFrame_mdifferentiableAt K A.form A.mem_su2 A.smooth hA)
    (complementParallelFrame_mvfderiv K A.form A.mem_su2 A.smooth hA)
    (complementParallelCover K B.form B.mem_su2 B.smooth hB) B.form
    (complementParallelFrame K B.form B.mem_su2 B.smooth hB)
    (complementParallelFrame_mdifferentiableAt K B.form B.mem_su2 B.smooth hB)
    (complementParallelFrame_mvfderiv K B.form B.mem_su2 B.smooth hB)
    G.val (G.property.mdifferentiable (by simp)) hAB
    (localFrameAt p ((complementSimplyConnectedOpenCover K).simplyConnected
      ((complementSimplyConnectedOpenCover K).indexAt x)) x)
  simpa only [frame, complementFlatTransport, hb, inv_one, mul_one] using ht

set_option maxHeartbeats 150000 in
private theorem baseline_frame_gauge (m : ℕ) (hm : 2 ≤ m)
    (x : Complement (sourceK m)) :
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let p := actualComplementReferencePaths (sourceK m) b
    frame (sourceK m) (baselineNormalized m hm) (baselineNormalized_flat m hm) b p x =
      (referenceGauge m hm (HonestLift.birthResidue m hm).val).val x *
        frame (sourceK m) (baselineSource m hm) (baselineSource_flat m hm) b p x := by
  dsimp only
  let K := sourceK m
  let A := baselineSource m hm
  let B := baselineNormalized m hm
  let G := referenceGauge m hm (HonestLift.birthResidue m hm).val
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let p := actualComplementReferencePaths K b
  have hAB : manifoldGaugeTransform (𝓡 3) A.form G.val = B.form :=
    congrArg ChernSimonsFunctional.SmoothForm.form
      (referenceGauge_form m hm (HonestLift.birthResidue m hm).val)
  have hb : G.val b = 1 := by
    rw [referenceGauge_function]
    exact SourceOriginalCollarGaugeNormalization.gauge_based m hm
      (HonestLift.birthResidue m hm).val _
  exact frame_gauge K A B (baselineSource_flat m hm) (baselineNormalized_flat m hm)
    b p G hAB hb x

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:02A:FRAME_GAUGE_END_NOT_PASS")
  Lean.logInfo "P7:02A:FRAME_GAUGE_END_NOT_PASS"

def baselineGaugeClosed (m : ℕ) (hm : 2 ≤ m)
    (BS : complementOriginalClosedOneForms (sourceK m)
      (baselineSource m hm).form (baselineSource m hm).mem_su2) :
    complementOriginalClosedOneForms (sourceK m)
      (baselineNormalized m hm).form (baselineNormalized m hm).mem_su2 :=
  (closedTransportCore (sourceK m) (baselineSource m hm) (baselineNormalized m hm)
        (SourceCanonicalHolonomyReadback.sourceBasepoint m)
        (actualComplementReferencePaths (sourceK m) (SourceCanonicalHolonomyReadback.sourceBasepoint m))
        (complementFlatHolonomy (sourceK m) (baselineSource m hm).form
          (baselineSource m hm).mem_su2 (baselineSource m hm).smooth
          (baselineSource_flat m hm) (SourceCanonicalHolonomyReadback.sourceBasepoint m))
        (complementFlatHolonomy (sourceK m) (baselineNormalized m hm).form
          (baselineNormalized m hm).mem_su2 (baselineNormalized m hm).smooth
          (baselineNormalized_flat m hm) (SourceCanonicalHolonomyReadback.sourceBasepoint m))
        (complementClosedReconstruction (sourceK m) (baselineSource m hm).form
          (baselineSource m hm).mem_su2 (baselineSource m hm).smooth
          (baselineSource_flat m hm) (SourceCanonicalHolonomyReadback.sourceBasepoint m)
          (actualComplementReferencePaths (sourceK m) (SourceCanonicalHolonomyReadback.sourceBasepoint m)))
        (complementClosedReconstruction (sourceK m) (baselineNormalized m hm).form
          (baselineNormalized m hm).mem_su2 (baselineNormalized m hm).smooth
          (baselineNormalized_flat m hm) (SourceCanonicalHolonomyReadback.sourceBasepoint m)
          (actualComplementReferencePaths (sourceK m) (SourceCanonicalHolonomyReadback.sourceBasepoint m)))
        (baselineRho_eq m hm)) BS

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:02B:DATA_DEFINED_NOT_PASS")
  Lean.logInfo "P7:02B:DATA_DEFINED_NOT_PASS"

set_option maxHeartbeats 150000 in
private theorem baselineGaugeClosed_function :
    ∀ (m : ℕ) (hm : 2 ≤ m),
    baselineGaugeClosed m hm =
      fun (BS : complementOriginalClosedOneForms (sourceK m)
        (baselineSource m hm).form (baselineSource m hm).mem_su2) =>
        let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
        let p := actualComplementReferencePaths (sourceK m) b
        complementClosedReconstruction (sourceK m) (baselineNormalized m hm).form
          (baselineNormalized m hm).mem_su2 (baselineNormalized m hm).smooth
          (baselineNormalized_flat m hm) b p
          (castClosed p (baselineRho_eq m hm).symm
            ((complementClosedReconstruction (sourceK m) (baselineSource m hm).form
              (baselineSource m hm).mem_su2 (baselineSource m hm).smooth
              (baselineSource_flat m hm) b p).symm BS)) := by
  intro m hm
  funext BS
  exact congrFun (reconstructionCore_function (sourceK m) (baselineSource m hm) (baselineNormalized m hm)
    (baselineSource_flat m hm) (baselineNormalized_flat m hm)
    (SourceCanonicalHolonomyReadback.sourceBasepoint m)
    (actualComplementReferencePaths (sourceK m) (SourceCanonicalHolonomyReadback.sourceBasepoint m))
    (baselineRho_eq m hm)) BS

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:02C:DATA_FUNCTION_RFL_END_NOT_PASS")
  Lean.logInfo "P7:02C:DATA_FUNCTION_RFL_END_NOT_PASS"

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 150000 in
private theorem baselineGaugeClosed_apply (m : ℕ) (hm : 2 ≤ m)
    (BS : complementOriginalClosedOneForms (sourceK m)
      (baselineSource m hm).form (baselineSource m hm).mem_su2)
    (x : Complement (sourceK m)) (v : TangentSpace (𝓡 3) x) :
    (baselineGaugeClosed m hm BS).val x v =
      adjointLinear ((referenceGauge m hm (HonestLift.birthResidue m hm).val).val x)
        (BS.val x v) := by
  have he := congrFun (baselineGaugeClosed_function m hm) BS
  have hv := congrArg
    (fun C : complementOriginalClosedOneForms (sourceK m)
      (baselineNormalized m hm).form (baselineNormalized m hm).mem_su2 => C.val x v) he
  have h := reconstructionComposition_apply (sourceK m) (baselineSource m hm) (baselineNormalized m hm)
    (baselineSource_flat m hm) (baselineNormalized_flat m hm)
    (SourceCanonicalHolonomyReadback.sourceBasepoint m)
    (actualComplementReferencePaths (sourceK m) (SourceCanonicalHolonomyReadback.sourceBasepoint m))
    (baselineRho_eq m hm)
    (referenceGauge m hm (HonestLift.birthResidue m hm).val).val
    (baseline_frame_gauge m hm) BS x v
  exact hv.trans h

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:02D:POINTWISE_END_NOT_PASS")
  Lean.logInfo "P7:02D:POINTWISE_END_NOT_PASS"

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 150000 in
private theorem baselineGaugeClosed_class (m : ℕ) (hm : 2 ≤ m)
    (BS : complementOriginalClosedOneForms (sourceK m)
      (baselineSource m hm).form (baselineSource m hm).mem_su2) :
    let K := sourceK m
    let A := baselineSource m hm
    let B := baselineNormalized m hm
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let p := actualComplementReferencePaths K b
    Eq.mp (congrArg (fun rho => (groupCohomology.H1 (adjointRep rho) : Type)) (baselineRho_eq m hm))
      (complementOriginalDeRhamToGroupH1 K B.form B.mem_su2 B.smooth
        (baselineNormalized_flat m hm) b p
        ((complementOriginalExactOneForms K B.form B.mem_su2 B.smooth).mkQ
          (baselineGaugeClosed m hm BS))) =
    complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth
      (baselineSource_flat m hm) b p
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS) := by
  dsimp only
  let K := sourceK m
  let A := baselineSource m hm
  let B := baselineNormalized m hm
  let hA := baselineSource_flat m hm
  let hB := baselineNormalized_flat m hm
  let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
  let p := actualComplementReferencePaths K b
  let rA := complementFlatHolonomy K A.form A.mem_su2 A.smooth hA b
  let rB := complementFlatHolonomy K B.form B.mem_su2 B.smooth hB b
  let eA := complementClosedReconstruction K A.form A.mem_su2 A.smooth hA b p
  let eB := complementClosedReconstruction K B.form B.mem_su2 B.smooth hB b p
  have h := closedTransportCore_class K A B b p rA rB eA eB (baselineRho_eq m hm)
    (complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth hA b p)
    (complementOriginalDeRhamToGroupH1 K B.form B.mem_su2 B.smooth hB b p)
    (reconstructedH1_mk K A hA b p) (reconstructedH1_mk K B hB b p) BS
  exact h

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "P7:03:ORIGINAL_CLASS_NOT_PASS")
  Lean.logInfo "P7:03:ORIGINAL_CLASS_NOT_PASS"

theorem actual_baseline_compact_gauge :
    ∀ (m : ℕ) (hm : 2 ≤ m)
    (BS : complementOriginalClosedOneForms (sourceK m)
      (baselineSource m hm).form (baselineSource m hm).mem_su2),
    HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from BS.val x)) →
    let K := sourceK m
    let A := baselineSource m hm
    let B := baselineNormalized m hm
    let b := SourceCanonicalHolonomyReadback.sourceBasepoint m
    let p := actualComplementReferencePaths K b
    let BB := baselineGaugeClosed m hm BS
    (∀ x v, BB.val x v =
      adjointLinear ((referenceGauge m hm (HonestLift.birthResidue m hm).val).val x)
        (BS.val x v)) ∧
    HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from BB.val x)) ∧
    Eq.mp (congrArg (fun rho => (groupCohomology.H1 (adjointRep rho) : Type)) (baselineRho_eq m hm))
      (complementOriginalDeRhamToGroupH1 K B.form B.mem_su2 B.smooth
        (baselineNormalized_flat m hm) b p
        ((complementOriginalExactOneForms K B.form B.mem_su2 B.smooth).mkQ BB)) =
    complementOriginalDeRhamToGroupH1 K A.form A.mem_su2 A.smooth
      (baselineSource_flat m hm) b p
      ((complementOriginalExactOneForms K A.form A.mem_su2 A.smooth).mkQ BS) := by
  intro m hm BS hcompact
  dsimp only
  refine ⟨baselineGaugeClosed_apply m hm BS, ?_, baselineGaugeClosed_class m hm BS⟩
  apply hcompact.mono
  intro x hx
  change (show ComplementCoordinates →L[ℝ] su2 from BS.val x) ≠ 0
  intro hz
  apply hx
  apply ContinuousLinearMap.ext
  intro v
  rw [baselineGaugeClosed_apply]
  have hv : BS.val x v = 0 := congrArg (fun L : ComplementCoordinates →L[ℝ] su2 => L v) hz
  rw [hv, map_zero]
  rfl

#check (sourceK : ℕ → Representative)
#check (baselineSource : ∀ m : ℕ, 2 ≤ m → ChernSimonsFunctional.SmoothForm (sourceK m))
#check (baselineNormalized : ∀ m : ℕ, 2 ≤ m → ChernSimonsFunctional.SmoothForm (sourceK m))
#check (baselineGaugeClosed : ∀ (m : ℕ) (hm : 2 ≤ m),
  complementOriginalClosedOneForms (sourceK m) (baselineSource m hm).form
    (baselineSource m hm).mem_su2 →
  complementOriginalClosedOneForms (sourceK m) (baselineNormalized m hm).form
    (baselineNormalized m hm).mem_su2)

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceActualBaselineCompactGauge.LAST.txt" "SOURCE_EOF")
  Lean.logInfo "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261021.SourceActualBaselineCompactGaugeR2
