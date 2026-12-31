import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open Module
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open private smooth_test_through original_reference_has_its_curvature from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth smoothOriginalSection_surjective_at from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_smul_fun from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private correctedSmoothSU2 from KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointCorrectionHasItsActualNativeCurvature
open private fiberEndCommuting from KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
open private pointwise_original_signed_split from KnotHolonomy.ProofExecution20261113.OriginalPerturbedBodyHasItsSignedFiniteEnergy
open private smooth_kappa_agrees from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
open private actual_reference_curvature_is_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private curvatureAgreesOnZeroGerm from KnotHolonomy.ProofExecution20261113.OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature
open private originalMetricVolume_hasFinitePositiveNeighborhoods from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
namespace KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity
universe u

private theorem cutoffStep :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (J : ASDAdjoint.CovariantTensor E 0),
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = z • w) →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ v : ASDAdjoint.CovariantTensor E 1, CovariantSobolev.SmoothTensor ad v → (∀ q, Comm v q) →
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ →
    let Vχ : ASDAdjoint.CovariantTensor E 1 := fun q => χ q • v q
    ∀ (C₀ C₁ Cχ : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.CurvatureRepresents E U.val.val C₀ →
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val v) C₁ →
      ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val Vχ) Cχ →
      ∀ (q : P) (X Z : Tan q),
        Cχ q ![X,Z] - C₀ q ![X,Z] =
          χ q • (C₁ q ![X,Z] - C₀ q ![X,Z]) +
          (mvfderiv (𝓡 4) χ q X • v q ![Z] - mvfderiv (𝓡 4) χ q Z • v q ![X]) := by
  intro K disk ν omega S G P μ E g ad Tan U jAxis hJ Comm v hv hc χ hχ Vχ C₀ C₁ Cχ hC₀ hC₁ hCχ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := originalFiberSmooth E
  let J := S.adjoint
  let V := ASDAdjoint.Fiber E
  have hbr (q : P) (X Z : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (v q ![X])
          (ASDAdjoint.AdjointFiber.toEnd _ (v q ![Z]) s) =
      ASDAdjoint.AdjointFiber.toEnd _ (v q ![Z])
          (ASDAdjoint.AdjointFiber.toEnd _ (v q ![X]) s) := by
    let toE := fun u : V q => (ASDAdjoint.AdjointFiber.toEnd _ u).toLinearMap
    have he := fiberEndCommuting (hJ q).1 (toE (jAxis q 0)) (toE (v q ![X]))
      (toE (v q ![Z])) (hJ q).2 (LinearMap.ext (hc q X)) (LinearMap.ext (hc q Z))
    exact DFunLike.congr_fun he s
  have hvχ : CovariantSobolev.SmoothTensor ad Vχ := smooth_smul_fun E J χ hχ v hv
  have hstep (X Z : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E)
      (hX : ASDConfiguration.SmoothVectorField X) (hZ : ASDConfiguration.SmoothVectorField Z)
      (hs : ASDAdjoint.SmoothOriginalSection E s) (q : P) :
      let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
      R (Cχ q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
        χ q • (R (C₁ q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q)) +
        (mvfderiv (𝓡 4) χ q (X q) • R (v q ![Z q]) (s q) -
          mvfderiv (𝓡 4) χ q (Z q) • R (v q ![X q]) (s q)) := by
    intro R
    let VF := ASDConfiguration.VectorField (G := G)
    let C := ASDAdjoint.CovariantTensor E 1
    let w (T : C) (D : VF) : ASDAdjoint.OriginalSection E :=
      fun p => ASDAdjoint.AdjointFiber.toEnd _ (T p (fun _ => D p)) (s p)
    let H (A : ASDConfiguration.SmoothSU2Connection E) (D : VF) : ASDAdjoint.OriginalSection E :=
      fun p => A.val.val s p (D p)
    have smoothW (V' : C) (hv' : CovariantSobolev.SmoothTensor ad V')
        (D : VF) (hD : ASDConfiguration.SmoothVectorField D) :
        ASDAdjoint.SmoothOriginalSection E (w V' D) := by
      have hf := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J V' hv' univ isOpen_univ
        (fun _ => D) (fun _ => hD.contMDiffOn)
      rw [contMDiffOn_univ] at hf
      have hT : ASDAdjoint.SmoothSection E J (fun p => V' p (fun _ => D p)) := fun p => hf p
      have h := J.inclusion_smooth.comp hT
      intro p
      exact (h p).clm_bundle_apply (hs p)
    have hH (A : ASDConfiguration.SmoothSU2Connection E) (D : VF)
        (hD : ASDConfiguration.SmoothVectorField D) : ASDAdjoint.SmoothOriginalSection E (H A D) := by
      have h := A.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
      intro p
      exact ((h p (mem_univ p)).contMDiffAt Filter.univ_mem).clm_bundle_apply (hD p)
    let last := _root_.VectorField.mlieBracket (𝓡 4) X Z q
    let row (T : C) (D Q : VF) :=
      U.val.val (w T D) q (Q q) + R (T q (fun _ => Q q)) (H U D q)
    have he (l : Tan q) : (![l] : Fin 1 → Tan q) = fun _ => l := by
      funext k; fin_cases k; rfl
    have calcRow (V' : C) (hv' : CovariantSobolev.SmoothTensor ad V')
        (F : ASDClosedGraph.TwoForm E)
        (hF : ASDClosedGraph.CurvatureRepresents E (ASDAdjoint.addToConnection E U.val.val V') F)
        (comm : R (V' q ![X q]) (R (V' q ![Z q]) (s q)) =
          R (V' q ![Z q]) (R (V' q ![X q]) (s q))) :
        R (F q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
        row V' Z X - row V' X Z - R (V' q (fun _ => last)) (s q) := by
      let W := w V'
      have hW := smoothW V' hv'
      let T' (D : VF) := V' q (fun _ => D q)
      let inc (A : ASDConfiguration.SmoothSU2Connection E) (D Q : VF) :=
        A.val.val (W D) q (Q q) + R (T' Q) (H A D q) + R (T' Q) (W D q)
      have hOuter (A : ASDConfiguration.SmoothSU2Connection E) (D Q : VF)
          (hD : ASDConfiguration.SmoothVectorField D) :
          ASDAdjoint.addToConnection E A.val.val V'
            (fun p => ASDAdjoint.addToConnection E A.val.val V' s p (D p)) q (Q q) =
          A.val.val (H A D) q (Q q) + inc A D Q := by
        have hIn : (fun p => ASDAdjoint.addToConnection E A.val.val V' s p (D p)) =
            H A D + W D := funext fun p => ASDAdjoint.addToConnection_apply E A.val.val V' s p (D p)
        rw [hIn,ASDAdjoint.addToConnection_apply,
          A.val.val.isCovariantDerivativeOnUniv.add (((hH A D hD) q).mdifferentiableAt (by simp))
            (((hW D hD) q).mdifferentiableAt (by simp)) (mem_univ q)]
        change A.val.val (H A D) q (Q q) + A.val.val (W D) q (Q q) +
          R (T' Q) (H A D q + W D q) = _
        unfold inc
        rw [map_add]
        abel
      have hInc (A : ASDConfiguration.SmoothSU2Connection E) :
          ASDClosedGraph.nativeCurvatureAction E (ASDAdjoint.addToConnection E A.val.val V') X Z s q -
            ASDClosedGraph.nativeCurvatureAction E A.val.val X Z s q =
          inc A Z X - inc A X Z - R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q) := by
        unfold ASDClosedGraph.nativeCurvatureAction
        rw [hOuter A Z X hZ,hOuter A X Z hX,ASDAdjoint.addToConnection_apply]
        change (A.val.val (H A Z) q (X q) + inc A Z X) -
          (A.val.val (H A X) q (Z q) + inc A X Z) -
          (A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Z q) +
            R (V' q (fun _ => _root_.VectorField.mlieBracket (𝓡 4) X Z q)) (s q)) -
          (A.val.val (H A Z) q (X q) - A.val.val (H A X) q (Z q) -
            A.val.val s q (_root_.VectorField.mlieBracket (𝓡 4) X Z q)) = _
        abel
      have hi := hInc U
      rw [hF X Z s hX hZ hs,hC₀ X Z s hX hZ hs] at hi
      rw [he, he] at comm
      change R (F q ![X q,Z q]) (s q) - R (C₀ q ![X q,Z q]) (s q) =
        (row V' Z X + R (T' X) (R (T' Z) (s q))) -
          (row V' X Z + R (T' Z) (R (T' X) (s q))) - R (V' q (fun _ => last)) (s q) at hi
      change R (T' X) (R (T' Z) (s q)) = R (T' Z) (R (T' X) (s q)) at comm
      rw [hi,comm]
      abel
    have h0 := calcRow v hv C₁ hC₁ (hbr q _ _ _)
    have h1 := calcRow Vχ hvχ Cχ hCχ (by
      change R (χ q • v q ![X q]) (R (χ q • v q ![Z q]) (s q)) =
        R (χ q • v q ![Z q]) (R (χ q • v q ![X q]) (s q))
      simp only [map_smul,ContinuousLinearMap.smul_apply]
      exact congrArg (fun z : E.Fiber q => χ q • χ q • z) (hbr q (X q) (Z q) (s q)))
    have prod (D Q : VF) (hD : ASDConfiguration.SmoothVectorField D) :
        row Vχ D Q = χ q • row v D Q +
          mvfderiv (𝓡 4) χ q (Q q) • R (v q ![D q]) (s q) := by
      have heq : w Vχ D = fun p => χ p • w v D p := by
        funext p
        let L := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber p)
        change L (χ p • v p (fun _ => D p)) (s p) = χ p • L (v p (fun _ => D p)) (s p)
        rw [map_smul,ContinuousLinearMap.smul_apply]
      have hder := U.val.val.isCovariantDerivativeOnUniv.leibniz
        (((smoothW v hv D hD) q).mdifferentiableAt (by simp)) ((hχ q).mdifferentiableAt (by simp))
      change U.val.val (fun p => χ p • w v D p) q =
        χ q • U.val.val (w v D) q + (mvfderiv (𝓡 4) χ q).smulRight (w v D q) at hder
      unfold row
      rw [heq,hder, he (D q)]
      change _ + R (χ q • v q (fun _ => Q q)) (H U D q) = _
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
        map_smul,ContinuousLinearMap.smul_apply,smul_add]
      exact add_right_comm _ _ _
    rw [h1,h0,prod Z X hZ,prod X Z hX]
    change _ - R (χ q • v q (fun _ => last)) (s q) = _
    rw [map_smul,ContinuousLinearMap.smul_apply,smul_sub,smul_sub]
    abel
  intro q x z
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro s
  obtain ⟨X,hX,hXq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q x
  obtain ⟨Z,hZ,hZq⟩ := smooth_test_through (F := Model 4) (E := TangentSpace (𝓡 4)) q z
  obtain ⟨σ,hσ,hσq⟩ := smoothOriginalSection_surjective_at E q s
  have hh := hstep X Z σ hX hZ hσ q
  dsimp only at hh
  rw [hXq,hZq,hσq] at hh
  let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
  change R (Cχ q ![x,z] - C₀ q ![x,z]) s =
    R (χ q • (C₁ q ![x,z] - C₀ q ![x,z]) +
      (mvfderiv (𝓡 4) χ q x • v q ![z] - mvfderiv (𝓡 4) χ q z • v q ![x])) s
  simp only [map_sub,map_add,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  exact hh

theorem the_actual_compact_cartan_correction_has_its_exact_symmetric_stokes_identity :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (J : ASDAdjoint.CovariantTensor E 0),
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ w : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = z • w) →
    let Comm := fun (T : ASDAdjoint.CovariantTensor E 1) (q : P) =>
      ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (T q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)
    ∀ v : ASDAdjoint.CovariantTensor E 1, CovariantSobolev.SmoothTensor ad v → (∀ q, Comm v q) →
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    let Vχ : ASDAdjoint.CovariantTensor E 1 := fun q => χ q • v q
    let plus := ASDClosedGraph.selfDualPart E g
    let read := readOriginalFullCurvature S
    ∃ (Ap Am : ASDConfiguration.SmoothSU2Connection E) (C₀ Cp Cm : ASDClosedGraph.TwoForm E),
      Ap.val.val = ASDAdjoint.addToConnection E U.val.val Vχ ∧
      Am.val.val = ASDAdjoint.addToConnection E U.val.val (-Vχ) ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val C₀ ∧
      ASDClosedGraph.CurvatureRepresents E Ap.val.val Cp ∧
      ASDClosedGraph.CurvatureRepresents E Am.val.val Cm ∧
      let D := Cp - C₀
      let Eχ := plus D
      Cm = C₀ - D ∧
      nativeConnectionsAgreeOutside S Ap U (tsupport χ) ∧
      nativeConnectionsAgreeOutside S Am U (tsupport χ) ∧
      (∀ q, ‖read D q‖ ^ 2 =
        4 * Real.pi ^ 2 * (nativeSignedCurvatureDifference S Ap U q +
          nativeSignedCurvatureDifference S Am U q) + 2 * ‖read Eχ q‖ ^ 2) ∧
      Integrable (fun q => ‖read D q‖ ^ 2) μ ∧
      Integrable (fun q => ‖read Eχ q‖ ^ 2) μ ∧
      (∫ q, ‖read D q‖ ^ 2 ∂μ) = 2 * ∫ q, ‖read Eχ q‖ ^ 2 ∂μ := by
  intro K disk ν omega S hν hGeom G P μ E g ad Tan U jAxis hJ Comm v hv hc χ hχ hK Vχ plus read
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI := originalFiberSmooth E
  let J := S.adjoint
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩
  letI : IsLocallyFiniteMeasure μ := (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).1
  let V := ASDAdjoint.Fiber E
  let Two := ASDClosedGraph.TwoForm E
  let b := ASDDomains.coefficientBasis
  have hp : CovariantSobolev.SmoothTensor ad Vχ := smooth_smul_fun E J χ hχ v hv
  have hm : CovariantSobolev.SmoothTensor ad (-Vχ) := by
    have he : -Vχ = fun q => (-1:ℝ) • Vχ q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro w
      change -(Vχ q w) = (-1 : ℝ) • Vχ q w
      exact (neg_one_smul ℝ (Vχ q w)).symm
    rw [he]
    exact smooth_smul_fun E J (fun _ => -1) contMDiff_const Vχ hp
  obtain ⟨Ap,hAp⟩ := correctedSmoothSU2 E J U Vχ hp
  obtain ⟨Am,hAm⟩ := correctedSmoothSU2 E J U (-Vχ) hm
  obtain ⟨C₀,hC₀⟩ := original_reference_has_its_curvature E U
  obtain ⟨Cp,hCp⟩ := original_reference_has_its_curvature E Ap
  obtain ⟨Cm,hCm⟩ := original_reference_has_its_curvature E Am
  refine ⟨Ap,Am,C₀,Cp,Cm,hAp,hAm,hC₀,hCp,hCm,?_⟩
  intro D Eχ
  have hcomm (q : P) : Comm Vχ q := by
    intro X s
    let R := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change R (jAxis q 0) (R (χ q • v q ![X]) s) = R (χ q • v q ![X]) (R (jAxis q 0) s)
    simp only [map_smul,ContinuousLinearMap.smul_apply]
    exact congrArg (fun z : E.Fiber q => χ q • z) (hc q X s)
  have hsym : Cm = C₀ - D := by
    have hp' := hCp
    have hm' := hCm
    rw [hAp] at hp'
    rw [hAm] at hm'
    have he : -Vχ = fun q => (-1:ℝ) • Vχ q := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro w
      change -(Vχ q w) = (-1 : ℝ) • Vχ q w
      exact (neg_one_smul ℝ (Vχ q w)).symm
    rw [he] at hm'
    funext q
    apply ContinuousAlternatingMap.ext
    intro w
    have h := cutoffStep S U jAxis hJ Vχ hp hcomm (fun _ => -1)
      contMDiff_const C₀ Cp Cm hC₀ hp' hm' q (w 0) (w 1)
    have hw : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
    rw [hw,mvfderiv_const,ContinuousLinearMap.zero_apply,ContinuousLinearMap.zero_apply,
      zero_smul,zero_smul,sub_zero,add_zero,neg_one_smul] at h
    change Cm q w = C₀ q w - (Cp q w - C₀ q w)
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have hz {q : P} (hq : q ∉ tsupport χ) : Vχ q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro w
    change χ q • v q w = 0
    rw [image_eq_zero_of_notMem_tsupport hq,zero_smul]
  have hagree (A : ASDConfiguration.SmoothSU2Connection E) (T : ASDAdjoint.CovariantTensor E 1)
      (ha : A.val.val = ASDAdjoint.addToConnection E U.val.val T)
      (hoff : ∀ q, q ∉ tsupport χ → T q = 0) :
      nativeConnectionsAgreeOutside S A U (tsupport χ) := by
    intro q hq s _
    apply ContinuousLinearMap.ext
    intro y
    rw [ha,ASDAdjoint.addToConnection_apply,hoff q hq]
    change _ + ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) (0 : V q) (s q) = _
    rw [map_zero,ContinuousLinearMap.zero_apply,add_zero]
  have hap := hagree Ap Vχ hAp (fun _ hq => hz hq)
  have ham := hagree Am (-Vχ) hAm (by intro q hq; rw [Pi.neg_apply,hz hq,neg_zero])
  have hplus := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hGeom Ap U Cp C₀ hCp hC₀).2 (tsupport χ) hK hap
  have hminus := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hGeom Am U Cm C₀ hCm hC₀).2 (tsupport χ) hK ham
  let κ := fun q => nativeSignedCurvatureDifference S Ap U q +
    nativeSignedCurvatureDifference S Am U q
  have hk : Integrable κ μ := hplus.2.1.add hminus.2.1
  have hk0 : (∫ q, κ q ∂μ) = 0 := by
    unfold κ
    rw [integral_add hplus.2.1 hminus.2.1,hplus.2.2,hminus.2.2,add_zero]
  let R := fun q : P => CFCMetricReadout.originalTensorReadout (V := V) (p := 2) ad g q b
  have hread (F : Two) (q : P) :
      read F q = R q (F q).toContinuousMultilinearMap :=
    coefficient_readout E J g (fun p => (F p).toContinuousMultilinearMap) q
  have hcont (A : ASDConfiguration.SmoothSU2Connection E) (F : Two)
      (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
      Continuous (fun q : P => ‖read F q‖) := by
    let M := ad
    let T := fun q => (F q).toContinuousMultilinearMap
    have hT := actual_reference_curvature_is_smooth E J A F hF
    have hRead := hread F
    rw [continuous_iff_continuousAt]
    intro a
    let c := extChartAt (𝓡 4) a
    let e := trivializationAt M V a
    let bF := stdOrthonormalBasis ℝ M
    have hsource : a ∈ c.source := mem_extChartAt_source a
    have hbase : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt M V a
    have hOpen : IsOpen (AdjointTensorChartReadout.chartDomain E J a) := by
      change IsOpen (c.target ∩ c.symm ⁻¹' e.baseSet)
      exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_target (I := 𝓡 4) a) e.open_baseSet
    have hDomain {q : P} (hq : q ∈ c.source) (he : q ∈ e.baseSet) :
        c q ∈ AdjointTensorChartReadout.chartDomain E J a := by
      refine ⟨c.map_source hq, ?_⟩
      change c.symm (c q) ∈ e.baseSet
      rwa [c.left_inv hq]
    have hAt := hDomain hsource hbase
    have hs := AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT
    have hlocal := ((hs.continuousOn (c a) hAt).continuousAt (hOpen.mem_nhds hAt)).norm
    apply (hlocal.comp (continuousAt_extChartAt (I := 𝓡 4) a)).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hsource, e.open_baseSet.mem_nhds hbase]
      with q hq he
    have h := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b T (c q) (hDomain hq he)
    rw [c.left_inv hq] at h
    exact (congrArg norm (hRead q)).trans h.symm
  have hadd (q : P) (A B : Two) : read (A+B) q = read A q + read B q := by
    rw [hread,hread,hread]
    exact map_add (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsub (q : P) (A B : Two) : read (A-B) q = read A q - read B q := by
    rw [hread,hread,hread]
    exact map_sub (R q) (A q).toContinuousMultilinearMap (B q).toContinuousMultilinearMap
  have hsd (A B : Two) : plus (A+B) = plus A + plus B := by
    funext q
    have hh : ASDGeometry.hodgeAt G g q (A q + B q) =
        ASDGeometry.hodgeAt G g q (A q) + ASDGeometry.hodgeAt G g q (B q) := by
      apply ContinuousAlternatingMap.ext
      intro w
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply, ContinuousAlternatingMap.add_apply, smul_add,
        Finset.sum_add_distrib]
    change (1/2 : ℝ) • ((A q + B q) + ASDGeometry.hodgeAt G g q (A q + B q)) = _
    rw [hh,add_add_add_comm,smul_add] <;> rfl
  have hps : Cp = C₀ + D := by unfold D; abel
  have hrs (q : P) : ‖read Cp q‖ ^ 2 + ‖read Cm q‖ ^ 2 =
      2 * (‖read C₀ q‖ ^ 2 + ‖read D q‖ ^ 2) := by
    rw [hps,hsym,hadd q C₀ D,hsub q C₀ D]
    exact parallelogram_law_with_norm ℝ _ _
  have hes (q : P) : ‖read (plus Cp) q‖ ^ 2 + ‖read (plus Cm) q‖ ^ 2 =
      2 * (‖read (plus C₀) q‖ ^ 2 + ‖read Eχ q‖ ^ 2) := by
    have hsm : plus Cm = plus C₀ - plus D := by
      apply eq_sub_iff_add_eq.mpr
      rw [← hsd,hsym,sub_add_cancel]
    rw [hsm,hps,hsd,hadd,hsub]
    exact parallelogram_law_with_norm ℝ _ _
  have hpoint (q : P) : ‖read D q‖ ^ 2 = 4 * Real.pi ^ 2 * κ q + 2 * ‖read Eχ q‖ ^ 2 := by
    have k (A : ASDConfiguration.SmoothSU2Connection E) (F : Two)
        (hF : ASDClosedGraph.CurvatureRepresents E A.val.val F) :
        ASDConfiguration.kappaDensity E g A q =
        (‖read F q‖ ^ 2 - 2 * ‖read (plus F) q‖ ^ 2) / (8 * Real.pi ^ 2) :=
      (smooth_kappa_agrees E g A F hF q).symm.trans (pointwise_original_signed_split S hν hGeom F q)
    unfold κ nativeSignedCurvatureDifference
    rw [k Ap Cp hCp,k Am Cm hCm,k U C₀ hC₀]
    have hn := Real.pi_pos.ne'
    field_simp
    <;> nlinarith only [hrs q,hes q]
  have hd : Integrable (fun q => ‖read D q‖ ^ 2) μ := by
    have hco : Continuous (fun q => ‖read D q‖ ^ 2) := by
      apply ((((hcont Ap Cp hCp).pow 2).add ((hcont Am Cm hCm).pow 2)).div_const 2 |>.sub
        ((hcont U C₀ hC₀).pow 2)).congr
      intro q
      change (‖read Cp q‖ ^ 2 + ‖read Cm q‖ ^ 2) / 2 - ‖read C₀ q‖ ^ 2 = ‖read D q‖ ^ 2
      rw [hrs q]
      ring
    have hct : HasCompactSupport (fun q => ‖read D q‖ ^ 2) := by
      apply IsCompact.of_isClosed_subset (show IsCompact (tsupport χ) from hK) (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport χ)
      intro q hq
      by_contra hn
      have ho : ∀ᶠ p in 𝓝 q, Vχ p = 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hn] with p hp
        exact hz hp
      have he := curvatureAgreesOnZeroGerm E U Ap Vχ C₀ Cp hAp hC₀ hCp q ho
      change ‖read D q‖ ^ 2 ≠ 0 at hq
      rw [show D = Cp - C₀ from rfl,hsub,hread,hread,he,sub_self,norm_zero] at hq
      exact hq (by norm_num)
    exact hco.integrable_of_hasCompactSupport hct
  have he : Integrable (fun q => ‖read Eχ q‖ ^ 2) μ := by
    apply ((hd.sub (hk.const_mul (4 * Real.pi ^ 2))).div_const 2).congr
    exact Eventually.of_forall (fun q => by
      change (‖read D q‖ ^ 2 - 4 * Real.pi ^ 2 * κ q) / 2 = ‖read Eχ q‖ ^ 2
      linarith only [hpoint q])
  refine ⟨hsym,hap,ham,hpoint,hd,he,?_⟩
  rw [show (fun q => ‖read D q‖ ^ 2) = fun q => 4 * Real.pi ^ 2 * κ q + 2 * ‖read Eχ q‖ ^ 2
    from funext hpoint]
  rw [integral_add (hk.const_mul _) (he.const_mul _),integral_const_mul,integral_const_mul,hk0,
    mul_zero,zero_add]

end KnotHolonomy.ProofExecution20261113.OriginalCompactCartanCorrectionHasItsActualStokesIdentity
