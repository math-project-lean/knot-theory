import KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedSmoothPhysicalConnectionHasItsExactCompletedRankOneJets
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators Classical
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces (sameNativeWeakCurvature)
open private admit_smooth_family from
  KnotHolonomy.ProofExecution20261113.OriginalTheTranslatedSmoothPhysicalConnectionHasItsExactCompletedRankOneJets
open private actual_affine_curvature_representation from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private actual_smooth_step_is_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private curvature_unique from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAdmittedSmoothCorrectionIsTheSameWeakCartanCurvature

universe u

theorem one_admitted_smooth_correction_is_the_same_weak_cartan_curvature :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let _Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ∀ α : H, CovariantSobolev.SmoothTensor ad α → (∀ j, MemLp (W α j) 2 μ) →
    ∃ x : S.Configuration, Phys x α ∧
      (∀ j : Fin (k+1), ⇑(x.val j) =ᵐ[μ] W α j) ∧
      ∃ U : ASDConfiguration.SmoothSU2Connection E, ∃ F : ASDClosedGraph.TwoForm E,
        U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α ∧
        ASDClosedGraph.CurvatureRepresents E U.val.val F ∧
        sameNativeWeakCurvature S x F ∧
        ∀ Z : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E U.val.val Z → Z = F := by
  classical
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ k H Phys ad g W _Emap hν hS hM α hα hMem
  obtain ⟨x, hPhys, hslots⟩ := admit_smooth_family S hν hS hM α hα hMem
  refine ⟨x, hPhys, hslots, ?_⟩
  let D := S.nativeAdjoint
  obtain ⟨Fref, hFref, _, hrefCartan⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  obtain ⟨U, _, _, hU, _, _, _, _⟩ :=
    OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature.the_same_smooth_adjoint_correction_has_its_actual_native_curvature S α hα
  obtain ⟨F, hF, hPoint⟩ :=
    actual_affine_curvature_representation.{u,0} E J g S.reference D Fref α hα (hrefCartan α hα)
  have hCartan : ASDClosedGraph.CurvatureRepresents E U.val.val F := hU.symm ▸ hF
  suffices hNative : sameNativeWeakCurvature S x F from
    ⟨U, F, hU, hCartan, hNative, fun Z hZ => curvature_unique E U.val.val Z F hZ hCartan⟩
  let β := AdjointFirstCovariantTensor.firstTensor E J g D.val α hα
  have hWeakD :
      CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis α β := actual_smooth_step_is_weak S α hα
  have hβ (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      β q v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val α 1 q v :=
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val α hα q) v
  refine ⟨α, β, Fref, hPhys, hWeakD, hFref, ?_⟩
  exact Filter.Eventually.of_forall fun q v w s => by
    have hh := hPoint q v w s
    dsimp only at hh
    rw [← hβ q ![v,w], ← hβ q ![w,v]] at hh
    exact hh

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.ambientSecondCountable
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let k := S.order - 1
    let H := ASDAdjoint.CovariantTensor E 1
    let Phys := fun (z : S.Configuration) (A : H) =>
      ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 k (fun _ => 1) z A
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let W := fun (T : H) (j : Fin (k+1)) =>
      CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
        (fun _ => 1) T j.val
    let _Emap := fun e => ASDGeometry.openEndMap (d := disk) e
    0 < ν → S.GeometryConditions → Measured S →
    ∀ α : H, CovariantSobolev.SmoothTensor ad α → (∀ j, MemLp (W α j) 2 μ) →
    ∃ x : S.Configuration, Phys x α ∧
      (∀ j : Fin (k+1), ⇑(x.val j) =ᵐ[μ] W α j) ∧
      ∃ U : ASDConfiguration.SmoothSU2Connection E, ∃ F : ASDClosedGraph.TwoForm E,
        U.val.val = ASDAdjoint.addToConnection E S.reference.val.val α ∧
        ASDClosedGraph.CurvatureRepresents E U.val.val F ∧
        sameNativeWeakCurvature S x F ∧
        ∀ Z : ASDClosedGraph.TwoForm E,
          ASDClosedGraph.CurvatureRepresents E U.val.val Z → Z = F := one_admitted_smooth_correction_is_the_same_weak_cartan_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneAdmittedSmoothCorrectionIsTheSameWeakCartanCurvature
