import KnotHolonomy.Handoff20261011.ActualTargetBirthCompactRepresentative
import KnotHolonomy.Handoff20261011.ActualTargetBirthFullCohomology
import KnotHolonomy.Handoff20261011.ActualTargetBirthAbelianChamber
import KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
import KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph

/-! Actual compact same-class representatives in the unchanged native model.
This source draft awaits its registered strict validation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
open KnotHolonomy.Handoff20261011.BirthMeridionalCohomology
open KnotHolonomy.Handoff20261011.BirthOriginalCompactPhysicalCore
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph

private abbrev kphi_compactRep_MatrixAddCommGroup :
    AddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  Matrix.normedAddCommGroup.toAddCommGroup
attribute [local instance] kphi_compactRep_MatrixAddCommGroup

private abbrev kphi_compactRep_MatrixModule :
    Module ℝ KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedSpace (R := ℝ)).toModule
attribute [local instance] kphi_compactRep_MatrixModule

private abbrev kphi_compactRep_MatrixTopology :
    TopologicalSpace KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  (Matrix.normedAddCommGroup :
    NormedAddCommGroup KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
  ).toUniformSpace.toTopologicalSpace
attribute [local instance] kphi_compactRep_MatrixTopology

private abbrev kphi_compactRep_MatrixChartedSpace :
    ChartedSpace
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
      KnotHolonomy.Analysis.SU2AngularConnection.Matrix2 :=
  _root_.chartedSpaceSelf KnotHolonomy.Analysis.SU2AngularConnection.Matrix2
attribute [local instance] kphi_compactRep_MatrixChartedSpace

attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

namespace KnotHolonomy.ProofExecution20261021.Task0608OriginalCompactL2Representatives

private theorem compact_baseline_original_representative :
∀ (m : ℕ) (hm : 2 ≤ m),
  let K := targetRepresentative m
  let b := targetBasepoint m
  let paths := targetReferencePaths m
  let mu := targetBasedMeridian m
  let rhoB := complementFlatHolonomy K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth) ((targetBaseline m hm).flat) b
  ∀ c : meridionalH1Image rhoB mu,
    ∃ B_orig : complementOriginalClosedOneForms K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2),
      HasCompactSupport (fun x =>
        (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      (complementOriginalExactOneForms K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth)).mkQ B_orig =
        ((originalNativeMeridionalDeRhamEquiv K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth) ((targetBaseline m hm).flat) b paths mu).symm c).1 := by
  intro m hm
  dsimp only
  intro c
  let K := targetRepresentative m
  let A := (targetBaseline m hm).form
  let hA := (targetBaseline m hm).mem_su2
  let hreg := (targetBaseline m hm).smooth
  let hflat := (targetBaseline m hm).flat
  let E := complementOriginalExactOneForms K A hA hreg
  let e := originalNativeMeridionalDeRhamEquiv K A hA hreg hflat
    (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)
  obtain ⟨B, hB⟩ := E.mkQ_surjective (e.symm c).1
  have hmem : E.mkQ B ∈ originalNativeMeridionalDeRham K A hA hreg hflat
      (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m) := by
    rw [hB]
    exact (e.symm c).property
  obtain ⟨B_orig, hcompact, hsame⟩ :=
    target_baseline_original_compactRepresentative_of_class_mem m hm B hmem
  exact ⟨B_orig, hcompact, hsame.trans hB⟩

private theorem zero_full_reference_original_representatives :
∀ (m : ℕ) (hm : 2 ≤ m),
  let K := targetRepresentative m
  let b := targetBasepoint m
  let paths := targetReferencePaths m
  let mu := targetBasedMeridian m
  ∀ lambda : birthTargetResidueInterval m,
    birthTargetLowerResidue m < lambda.val →
    let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda) (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x) b
    let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val) (targetReferenceForm_flat m hm lambda.val) b
    (∀ c : meridionalH1Image rhoF mu,
    ∃ B_orig : complementOriginalClosedOneForms K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda),
      HasCompactSupport (fun x =>
        (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      (complementOriginalExactOneForms K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda)).mkQ B_orig =
        ((originalNativeMeridionalDeRhamEquiv K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda) (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x) b paths mu).symm c).1) ∧
    (∀ c : meridionalH1Image rhoR mu,
    ∃ B_orig : complementOriginalClosedOneForms K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val),
      HasCompactSupport (fun x =>
        (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      (complementOriginalExactOneForms K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val)).mkQ B_orig =
        ((originalNativeMeridionalDeRhamEquiv K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val) (targetReferenceForm_flat m hm lambda.val) b paths mu).symm c).1) := by
  intro m hm
  dsimp only
  intro lambda hlambda
  let K := targetRepresentative m
  have hFullRho :
      complementFlatHolonomy K
        (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
        (targetBasepoint m) = targetFullResidueRepresentation m hm lambda := by
    simpa only [targetFullResidueForm, targetFullResidueRepresentation,
      targetFullResidueParameter] using
        (targetFullNativeForm_holonomy m hm (targetFullResidueParameter m hm lambda))
  have hbotF : meridionalH1Image
      (complementFlatHolonomy K
        (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
        (targetBasepoint m)) (targetBasedMeridian m) = ⊥ := by
    rw [hFullRho]
    exact (target_full_residue_native_cohomology m hm lambda hlambda).2.2.1
  have hbotR : meridionalH1Image
      (complementFlatHolonomy K
        (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val)
        (targetBasepoint m)) (targetBasedMeridian m) = ⊥ :=
    target_reference_chamber_meridionalH1Image_eq_bot
      m hm lambda.val hlambda lambda.property.2
  constructor
  · intro c
    have hc : c = 0 := by
      apply Subtype.ext
      change c.val = 0
      have hmem : c.val ∈ (⊥ : Submodule ℝ _) :=
        Eq.mp (congrArg (fun V : Submodule ℝ _ => c.val ∈ V) hbotF) c.property
      simpa only [Submodule.mem_bot] using hmem
    subst c
    refine ⟨0, ?_, ?_⟩
    · change HasCompactSupport
        (0 : Complement K → (ComplementCoordinates →L[ℝ] su2))
      exact HasCompactSupport.zero
    · let E := complementOriginalExactOneForms K
        (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
      let e := originalNativeMeridionalDeRhamEquiv K
        (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)
      change E.mkQ 0 = (e.symm 0).val
      have he0 : e.symm 0 = 0 := e.symm.map_zero
      have he0v : (e.symm 0).val = 0 := congrArg Subtype.val he0
      exact (E.mkQ.map_zero).trans he0v.symm
  · intro c
    have hc : c = 0 := by
      apply Subtype.ext
      change c.val = 0
      have hmem : c.val ∈ (⊥ : Submodule ℝ _) :=
        Eq.mp (congrArg (fun V : Submodule ℝ _ => c.val ∈ V) hbotR) c.property
      simpa only [Submodule.mem_bot] using hmem
    subst c
    refine ⟨0, ?_, ?_⟩
    · change HasCompactSupport
        (0 : Complement K → (ComplementCoordinates →L[ℝ] su2))
      exact HasCompactSupport.zero
    · let E := complementOriginalExactOneForms K
        (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
      let e := originalNativeMeridionalDeRhamEquiv K
        (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val)
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)
      change E.mkQ 0 = (e.symm 0).val
      have he0 : e.symm 0 = 0 := e.symm.map_zero
      have he0v : (e.symm 0).val = 0 := congrArg Subtype.val he0
      exact (E.mkQ.map_zero).trans he0v.symm

private theorem compact_original_native_input_package :
∀ (K : Representative) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (B_orig : complementOriginalClosedOneForms K A hA)
    (hcompact : HasCompactSupport (fun x =>
      (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x))),
  let N : SmoothExtended K :=
    originalPhysicalExtended K (B_orig : ComplementOriginalSmoothOneForms K)
  let B_native : ConeSmoothOneForm K HilbertSU2 := N.2
  (∀ x : Complement K,
        N.1 x = 0 ∧
        (show ComplementCoordinates →L[ℝ] HilbertSU2 from B_native x) =
          toActual.symm.toContinuousLinearMap.comp
            (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) B_native = 0 ∧
      HasCompactSupport
        (fieldCoordinates K (nu : ℝ) z0 (smoothNativeField K N)) ∧
      NativeMemL2 K (nu : ℝ) z0
        (kphi_scalar_native_oneform K (fun x => B_native x)) := by
  intro K nu hnu z0 A hA B_orig hcompact
  dsimp only
  let N : SmoothExtended K :=
    originalPhysicalExtended K (B_orig : ComplementOriginalSmoothOneForms K)
  let B_native : ConeSmoothOneForm K HilbertSU2 := N.2
  have hpoint (x : Complement K) : N.1 x = 0 ∧
      (show ComplementCoordinates →L[ℝ] HilbertSU2 from B_native x) =
        toActual.symm.toContinuousLinearMap.comp
          (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x) := by
    refine ⟨(originalPhysicalExtended_apply K B_orig.val x
      (0 : TangentSpace (𝓡 3) x)).1, ?_⟩
    ext v
    change ((originalPhysicalExtended K B_orig.val).2 x) v =
      toActual.symm ((B_orig.val x) v)
    exact (toActual.eq_symm_apply).mpr
      (originalPhysicalExtended_apply K B_orig.val x v).2
  have hclosed : nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA)
      B_native = 0 :=
    KnotHolonomy.Handoff20261011.BirthOriginalPhysicalClosedness.originalPhysicalExtended_closed
      K A hA B_orig
  have hsupport : HasCompactSupport
      (fieldCoordinates K (nu : ℝ) z0 (smoothNativeField K N)) :=
    originalPhysicalExtended_hasCompactSupport K (nu : ℝ) z0 B_orig.val hcompact
  have hN : NativeMemL2 K (nu : ℝ) z0 (smoothNativeField K N) :=
    smoothNativeField_memL2 K hnu z0 N hsupport
  have hfield : smoothNativeField K N =
      kphi_scalar_native_oneform K (fun x => B_native x) := by
    funext x
    apply Prod.ext
    · exact (hpoint x).1
    · rfl
  have hL2 : NativeMemL2 K (nu : ℝ) z0
      (kphi_scalar_native_oneform K (fun x => B_native x)) := by
    rw [← hfield]
    exact hN
  exact ⟨hpoint, hclosed, hsupport, hL2⟩

private theorem compact_class_native_representative :
∀ (K : Representative) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ x v, A x v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (q : KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1
      K A hA hreg),
  (∃ B_orig : complementOriginalClosedOneForms K A hA,
    HasCompactSupport (fun x =>
      (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
    (complementOriginalExactOneForms K A hA hreg).mkQ B_orig = q) →
  ∃ B_orig : complementOriginalClosedOneForms K A hA,
    let N : SmoothExtended K :=
      originalPhysicalExtended K (B_orig : ComplementOriginalSmoothOneForms K)
    let B_native : ConeSmoothOneForm K HilbertSU2 := N.2
    HasCompactSupport (fun x =>
      (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
    (∀ x : Complement K,
      N.1 x = 0 ∧
      (show ComplementCoordinates →L[ℝ] HilbertSU2 from B_native x) =
        toActual.symm.toContinuousLinearMap.comp
          (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
    nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) A hA) B_native = 0 ∧
    HasCompactSupport
      (fieldCoordinates K (nu : ℝ) z0 (smoothNativeField K N)) ∧
    NativeMemL2 K (nu : ℝ) z0
      (kphi_scalar_native_oneform K (fun x => B_native x)) ∧
    (complementOriginalExactOneForms K A hA hreg).mkQ B_orig = q := by
  intro K nu hnu z0 A hA hreg q hwitness
  obtain ⟨B_orig, hcompact, hclass⟩ := hwitness
  have hp := compact_original_native_input_package K nu hnu z0 A hA B_orig hcompact
  refine ⟨B_orig, ?_⟩
  refine And.intro hcompact ?_
  refine And.intro hp.1 ?_
  refine And.intro hp.2.1 ?_
  refine And.intro hp.2.2.1 ?_
  exact And.intro hp.2.2.2 hclass

/-- Same original quotient classes with their actual compact native L2 fields. -/
theorem kphi_original_compact_L2_representatives :
∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z0 : Circle),
  let K := targetRepresentative m
  let b := targetBasepoint m
  let paths := targetReferencePaths m
  let mu := targetBasedMeridian m
  let rhoB := complementFlatHolonomy K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth) ((targetBaseline m hm).flat) b
  (∀ c : meridionalH1Image rhoB mu,
    ∃ B_orig : complementOriginalClosedOneForms K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2),
      let N : SmoothExtended K :=
        originalPhysicalExtended K (B_orig : ComplementOriginalSmoothOneForms K)
      let B_native : ConeSmoothOneForm K HilbertSU2 := N.2
      HasCompactSupport (fun x =>
        (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      (∀ x : Complement K,
        N.1 x = 0 ∧
        (show ComplementCoordinates →L[ℝ] HilbertSU2 from B_native x) =
          toActual.symm.toContinuousLinearMap.comp
            (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2)) B_native = 0 ∧
      HasCompactSupport
        (fieldCoordinates K (nu : ℝ) z0 (smoothNativeField K N)) ∧
      NativeMemL2 K (nu : ℝ) z0
        (kphi_scalar_native_oneform K (fun x => B_native x)) ∧
      (complementOriginalExactOneForms K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth)).mkQ B_orig =
        ((originalNativeMeridionalDeRhamEquiv K ((targetBaseline m hm).form) ((targetBaseline m hm).mem_su2) ((targetBaseline m hm).smooth) ((targetBaseline m hm).flat) b paths mu).symm c).1) ∧
  ∀ lambda : birthTargetResidueInterval m,
    birthTargetLowerResidue m < lambda.val →
    let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda) (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x) b
    let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val) (targetReferenceForm_flat m hm lambda.val) b
    (∀ c : meridionalH1Image rhoF mu,
    ∃ B_orig : complementOriginalClosedOneForms K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda),
      let N : SmoothExtended K :=
        originalPhysicalExtended K (B_orig : ComplementOriginalSmoothOneForms K)
      let B_native : ConeSmoothOneForm K HilbertSU2 := N.2
      HasCompactSupport (fun x =>
        (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      (∀ x : Complement K,
        N.1 x = 0 ∧
        (show ComplementCoordinates →L[ℝ] HilbertSU2 from B_native x) =
          toActual.symm.toContinuousLinearMap.comp
            (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda)) B_native = 0 ∧
      HasCompactSupport
        (fieldCoordinates K (nu : ℝ) z0 (smoothNativeField K N)) ∧
      NativeMemL2 K (nu : ℝ) z0
        (kphi_scalar_native_oneform K (fun x => B_native x)) ∧
      (complementOriginalExactOneForms K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda)).mkQ B_orig =
        ((originalNativeMeridionalDeRhamEquiv K (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda) (targetFullResidueForm_contMDiff m hm lambda) (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x) b paths mu).symm c).1) ∧
    (∀ c : meridionalH1Image rhoR mu,
    ∃ B_orig : complementOriginalClosedOneForms K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val),
      let N : SmoothExtended K :=
        originalPhysicalExtended K (B_orig : ComplementOriginalSmoothOneForms K)
      let B_native : ConeSmoothOneForm K HilbertSU2 := N.2
      HasCompactSupport (fun x =>
        (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      (∀ x : Complement K,
        N.1 x = 0 ∧
        (show ComplementCoordinates →L[ℝ] HilbertSU2 from B_native x) =
          toActual.symm.toContinuousLinearMap.comp
            (show ComplementCoordinates →L[ℝ] su2 from B_orig.val x)) ∧
      nativeSmoothD1 (hilbertNativeAdjointConnection (𝓡 3) (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)) B_native = 0 ∧
      HasCompactSupport
        (fieldCoordinates K (nu : ℝ) z0 (smoothNativeField K N)) ∧
      NativeMemL2 K (nu : ℝ) z0
        (kphi_scalar_native_oneform K (fun x => B_native x)) ∧
      (complementOriginalExactOneForms K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val)).mkQ B_orig =
        ((originalNativeMeridionalDeRhamEquiv K (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val) (targetReferenceForm_flat m hm lambda.val) b paths mu).symm c).1) := by
  intro m hm nu hnu z0
  constructor
  · intro c
    exact compact_class_native_representative (targetRepresentative m) nu hnu z0
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2
      (targetBaseline m hm).smooth
      (((originalNativeMeridionalDeRhamEquiv (targetRepresentative m)
        (targetBaseline m hm).form (targetBaseline m hm).mem_su2
        (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)).symm c).1)
      (compact_baseline_original_representative m hm c)
  · intro lambda hlambda
    obtain ⟨hF, hR⟩ := zero_full_reference_original_representatives m hm lambda hlambda
    constructor
    · intro c
      exact compact_class_native_representative (targetRepresentative m) nu hnu z0
        (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (((originalNativeMeridionalDeRhamEquiv (targetRepresentative m)
          (targetFullResidueForm m hm lambda)
          (targetFullResidueForm_mem_su2 m hm lambda)
          (targetFullResidueForm_contMDiff m hm lambda)
          (fun x => targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda) x)
          (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)).symm c).1)
        (hF c)
    · intro c
      exact compact_class_native_representative (targetRepresentative m) nu hnu z0
        (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (((originalNativeMeridionalDeRhamEquiv (targetRepresentative m)
          (targetReferenceForm m hm lambda.val)
          (targetReferenceForm_mem_su2 m hm lambda.val)
          (targetReferenceForm_contMDiff m hm lambda.val)
          (targetReferenceForm_flat m hm lambda.val)
          (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)).symm c).1)
        (hR c)

end KnotHolonomy.ProofExecution20261021.Task0608OriginalCompactL2Representatives
