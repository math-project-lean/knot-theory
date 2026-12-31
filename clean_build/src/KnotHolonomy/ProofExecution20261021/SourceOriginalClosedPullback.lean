import KnotHolonomy.ProofExecution20261021.SourceAdjointH1Transport
import KnotHolonomy.ProofExecution20261021.SourcePhysicalDifferentialTransport
import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveClassIndependence
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrincipalReconstruction
import Mathlib.Tactic

/-! Actual original closed-one-form pullback at the unchanged fixed F/W.
Two coefficient Data isolate the literal pointwise condition. The independent
producer is copied from the original first conclusion, with no flatness premise,
primitive-cover input, H1 conclusion, or harmonic/core transport claim.
Native awaits Root model/whole-contract gate and official registration. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open Set Function Filter Topology Manifold Bundle FiberBundle unitInterval
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open ManifoldConnections GaugeGeometry RepresentationDeformation FlatCorrespondence
open SphereIntegration SingularAnalysis SingularAnalysis.FixedCone
open SingularAnalysis.SU2HilbertTrace SingularAnalysis.SU2OneForm
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
open KnotHolonomy.ProofExecution20261021
open SourceNativePullbackNaturality SourceCanonicalHolonomyReadback SourceAdjointH1Transport
open SourceSmoothCoreTransport SourcePhysicalDifferentialTransport

namespace KnotHolonomy.ProofExecution20261021.SourceOriginalClosedPullback
attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
local instance originalDeRhamAdjointModule : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_START_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_START_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private def sourceValue (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (BS : complementOriginalClosedOneForms (sourceRep m)
      (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
      (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2) :
    (x : Complement (sourceRep m)) → TangentSpace (𝓡 3) x → su2 :=
  fun x v => BS.val x v

set_option maxHeartbeats 200000 in
set_option Elab.async false in
#check (sourceValue : ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
      (x : Complement (sourceRep m)) → TangentSpace (𝓡 3) x → su2)

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem sourceValue_function :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
      sourceValue m hm A BS =
        (fun (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x) => BS.val x v) := by
  intro m hm A BS
  rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_SOURCE_VALUE_COMMAND_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_SOURCE_VALUE_COMMAND_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private def targetValue (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2) :
    (x : Complement (sourceRep m)) → TangentSpace (𝓡 3) x → su2 :=
  fun x v => adjointLinear SourceExistingFamilyTransport.sourceWeyl
    (BT.val (fixedMap m hm x) (mfderiv (𝓡 3) (𝓡 3) (fixedMap m hm) x v))

set_option maxHeartbeats 200000 in
set_option Elab.async false in
#check (targetValue : ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
      (x : Complement (sourceRep m)) → TangentSpace (𝓡 3) x → su2)

set_option maxHeartbeats 200000 in
set_option Elab.async false in
private theorem targetValue_function :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
      targetValue m hm A BT =
        (fun (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x) =>
          adjointLinear SourceExistingFamilyTransport.sourceWeyl
            (BT.val (fixedMap m hm x) (mfderiv (𝓡 3) (𝓡 3) (fixedMap m hm) x v))) := by
  intro m hm A BT
  rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_TARGET_VALUE_COMMAND_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_TARGET_VALUE_COMMAND_NOT_PASS"

set_option maxHeartbeats 200000 in
set_option Elab.async false in
theorem actual_hPB_condition_readback :
    ∀ (m : ℕ) (hm : 2 ≤ m)
      (A : ChernSimonsFunctional.SmoothForm (targetRep m))
      (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2)
      (BS : complementOriginalClosedOneForms (sourceRep m)
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).form
        (framedPullback (fixedMap m hm) SourceExistingFamilyTransport.sourceWeyl A).mem_su2),
      (∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
        sourceValue m hm A BS x v = targetValue m hm A BT x v) ↔
      (∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
        BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
          (BT.val (fixedMap m hm x) (mfderiv (𝓡 3) (𝓡 3) (fixedMap m hm) x v))) := by
  intro m hm A BT BS
  rfl

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_HPB_CONDITION_COMMAND_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_HPB_CONDITION_COMMAND_NOT_PASS"

/-- Return the actual Hom(TM,su2) section from the faithful Hilbert realization. -/
private def originalOfHilbertOne {K : Representative}
    (a : ConeSmoothOneForm K HilbertSU2) : ComplementOriginalSmoothOneForms K := by
  refine ⟨fun p => toActual.toContinuousLinearMap.comp (a p), ?_⟩
  apply tangentForm_section_contMDiff_of_evaluation (𝓡 3)
  have ha : ContMDiff (𝓡 3).tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => a z.proj z.2) := by
    intro z
    exact (Bundle.contMDiffAt_totalSpace.mp
      (nativeSmoothOneForm_evaluation_contMDiff a z)).2
  exact toActual.contDiff.comp_contMDiff ha

private theorem originalOfHilbertOne_apply {K : Representative}
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    originalOfHilbertOne a p v = toActual (a p v) := rfl

/-- The actual original-to-physical producer is the inverse on the one-form row. -/
private theorem originalPhysicalExtended_originalOfHilbertOne {K : Representative}
    (a : ConeSmoothOneForm K HilbertSU2) :
    (originalPhysicalExtended K (originalOfHilbertOne a)).2 = a := by
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  apply toActual.injective
  rw [(originalPhysicalExtended_apply K (originalOfHilbertOne a) p v).2]
  rfl


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_HILBERT_ROUNDTRIP_COMMAND_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_HILBERT_ROUNDTRIP_COMMAND_NOT_PASS"

/-- The literal fixed-W original smooth covector pullback. -/
private def pullOriginalOne {K L : Representative}
    (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (B : ComplementOriginalSmoothOneForms L) : ComplementOriginalSmoothOneForms K :=
  originalOfHilbertOne (pullOne F (originalPhysicalExtended L B).2)

private theorem pullOriginalOne_apply {K L : Representative}
    (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (B : ComplementOriginalSmoothOneForms L) (p : Complement K)
    (v : TangentSpace (𝓡 3) p) :
    pullOriginalOne F B p v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
      (B (F p) (mfderiv (𝓡 3) (𝓡 3) F p v)) := by
  change toActual (pullOne F (originalPhysicalExtended L B).2 p v) = _
  rw [pullOne_apply, weylColor_toActual,
    (originalPhysicalExtended_apply L B (F p) (mfderiv (𝓡 3) (𝓡 3) F p v)).2]

/-- Original closedness is supplied from actual physical D1 covariance and the
faithful original/physical D1 identity; flatness is not a new premise here. -/
private def pullOriginalClosed {K L : Representative}
    (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (A : ChernSimonsFunctional.SmoothForm L)
    (B : complementOriginalClosedOneForms L A.form A.mem_su2) :
    complementOriginalClosedOneForms K
      (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).form
      (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).mem_su2 := by
  refine ⟨pullOriginalOne F B.val, ?_⟩
  have htarget : nativeD1 A (originalPhysicalExtended L B.val).2 = 0 :=
    KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness.originalPhysicalExtended_closed L A.form A.mem_su2 B
  have hsource (p : Complement K) (v w : TangentSpace (𝓡 3) p) :
      nativeSmoothD1
        (hilbertNativeAdjointConnection (𝓡 3)
          (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).form
          (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
        (pullOne F (originalPhysicalExtended L B.val).2) p v w = 0 := by
    have h := nativeD1_pullback F A (originalPhysicalExtended L B.val).2 p v w
    rw [htarget] at h
    simp only [Pi.zero_apply, zero_apply, map_zero] at h
    simpa only [nativeD1, nativeConnection, framedForm, framedPullback] using h
  have hround : (originalPhysicalExtended K (pullOriginalOne F B.val)).2 =
      pullOne F (originalPhysicalExtended L B.val).2 :=
    originalPhysicalExtended_originalOfHilbertOne _
  change nativeSmoothD1
    (nativeAdjointConnection (𝓡 3)
      (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).form
      (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
    (pullOriginalOne F B.val) = 0
  funext p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have hd := KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness.originalPhysicalExtended_D1 K
    (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).mem_su2
    (pullOriginalOne F B.val) p v w
  rw [hround, hsource p v w] at hd
  apply toActual.symm.injective
  simp only [Pi.zero_apply, zero_apply, map_zero]
  exact hd.symm

private theorem pullOriginalClosed_apply {K L : Representative}
    (F : Complement K ≃ₘ⟮𝓡 3, 𝓡 3⟯ Complement L)
    (A : ChernSimonsFunctional.SmoothForm L)
    (B : complementOriginalClosedOneForms L A.form A.mem_su2)
    (p : Complement K) (v : TangentSpace (𝓡 3) p) :
    (pullOriginalClosed F A B).val p v =
      adjointLinear SourceExistingFamilyTransport.sourceWeyl
        (B.val (F p) (mfderiv (𝓡 3) (𝓡 3) F p v)) :=
  pullOriginalOne_apply F B.val p v


#check (originalOfHilbertOne : ∀ {K : Representative},
  ConeSmoothOneForm K HilbertSU2 → ComplementOriginalSmoothOneForms K)
#check (pullOriginalOne : ∀ {K L : Representative},
  (Complement K ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement L) →
  ComplementOriginalSmoothOneForms L → ComplementOriginalSmoothOneForms K)
#check (pullOriginalClosed : ∀ {K L : Representative}
  (F : Complement K ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement L)
  (A : ChernSimonsFunctional.SmoothForm L),
  complementOriginalClosedOneForms L A.form A.mem_su2 →
  complementOriginalClosedOneForms K
    (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).form
    (framedPullback F SourceExistingFamilyTransport.sourceWeyl A).mem_su2)
private theorem pullOriginalClosed_full_readback :
    ∀ {K L : Representative}
      (F : Complement K ≃ₘ⟮𝓡 3,𝓡 3⟯ Complement L)
      (A : ChernSimonsFunctional.SmoothForm L)
      (B : complementOriginalClosedOneForms L A.form A.mem_su2),
      (fun (x : Complement K) (v : TangentSpace (𝓡 3) x) =>
        (pullOriginalClosed F A B).val x v) =
      (fun (x : Complement K) (v : TangentSpace (𝓡 3) x) =>
        adjointLinear SourceExistingFamilyTransport.sourceWeyl
          (B.val (F x) (mfderiv (𝓡 3) (𝓡 3) F x v))) := by
  intro K L F A B
  funext x v
  exact pullOriginalClosed_apply F A B x v


run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_GENERIC_SUPPLIER_COMMAND_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_GENERIC_SUPPLIER_COMMAND_NOT_PASS"

theorem actual_original_pullback_closed_exists :
  ∀ (m : ℕ) (hm : 2 ≤ m)
    (A : ChernSimonsFunctional.SmoothForm (targetRep m))
    (BT : complementOriginalClosedOneForms (targetRep m) A.form A.mem_su2),
  let F := fixedMap m hm
  let AS := framedPullback F SourceExistingFamilyTransport.sourceWeyl A
  ∃ BS : complementOriginalClosedOneForms (sourceRep m) AS.form AS.mem_su2,
    ∀ (x : Complement (sourceRep m)) (v : TangentSpace (𝓡 3) x),
      BS.val x v = adjointLinear SourceExistingFamilyTransport.sourceWeyl
        (BT.val (F x) (mfderiv (𝓡 3) (𝓡 3) F x v)) := by
  intro m hm A BT
  dsimp only
  refine ⟨pullOriginalClosed (fixedMap m hm) A BT, ?_⟩
  intro x v
  exact pullOriginalClosed_apply (fixedMap m hm) A BT x v

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_ACTUAL_EXISTS_COMMAND_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_ACTUAL_EXISTS_COMMAND_NOT_PASS"

end KnotHolonomy.ProofExecution20261021.SourceOriginalClosedPullback

attribute [local instance] BoundaryTransport.boundaryMatrixAddCommGroup
  BoundaryTransport.boundaryMatrixModule BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance]
  KnotHolonomy.ProofExecution20261021.SourceOriginalClosedPullback.originalDeRhamAdjointModule
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

run_cmd do
  liftM (IO.FS.writeFile "temp/SourceOriginalClosedPullback.LAST.txt" "ORIGINAL_CLOSED_PULLBACK_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "ORIGINAL_CLOSED_PULLBACK_SOURCE_EOF_NOT_PASS"
