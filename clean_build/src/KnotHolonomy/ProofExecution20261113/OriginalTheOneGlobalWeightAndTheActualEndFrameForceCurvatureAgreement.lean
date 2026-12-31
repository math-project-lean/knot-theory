import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeightControlsTheSameAngleInBothPhysicalEndFrames
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactBadAngleSetSufficesForAllThreePhysicalChargeTests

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
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.Dots.Development
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open Pro002Resume.OriginalEndJointNativeDirections
open OriginalTheActualWeightControlsTheSameAngleInBothPhysicalEndFrames
open OriginalOneCompactBadAngleSetSufficesForAllThreePhysicalChargeTests

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOneGlobalWeightAndTheActualEndFrameForceCurvatureAgreement

universe u

theorem the_one_global_weight_and_the_actual_end_frame_force_curvature_agreement :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c ∧
      ∃ θ : NativeP S → ℝ × EndBase K e,
        ∀ x, θ (c x).val = endTimeProduct K e x) →
    S.EndWeightConditions (fun _ => True) →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖a q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) →
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
    (∀ q : P, c₀ q.val = ⟪n q 0, j q 0⟫_ℝ) →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
    ∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    plus F = 0 → plus Z = 0 →
    Integrable (fun q => ‖read F q‖ ^ 2) μ →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    (∫ q, ‖read F q‖ ^ 2 ∂μ) = (∫ q, ‖read Z q‖ ^ 2 ∂μ) →
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let φ := S.weight
    Integrable (fun q => φ q ^ 2) μ →
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖) ∧
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖ := by
  intro K disk ν omega S hν hG hcut hW W P μ E g ad Tan Two read plus par dw
    A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ hrow c₀ hc₀ haxis hval G c l hl hdl
    hplusF hplusZ hFin hZin henergy TanMap fixedTan hmeas φ hφint
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  obtain ⟨_, _, htail, hbad⟩ :=
    @the_actual_weight_controls_the_same_angle_in_both_physical_end_frames
      K disk ν omega S hν hG hcut hW A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ
      hrow c₀ hc₀ haxis hval
  refine ⟨htail, ?_⟩
  have hpos (q : P) : 0 < φ q := (hW.1.2.1 q).1
  have hbounded (K₀ : Set (Completion.Ambient disk)) (_hK : IsCompact K₀) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C :=
    ⟨1, zero_le_one, fun q _ => (hW.1.2.1 q).2⟩
  exact @one_compact_bad_angle_set_suffices_for_all_three_physical_charge_tests
    K disk ν omega S hν hG A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ hbad l hl hdl
    hplusF hplusZ hFin hZin henergy hmeas hpos hW.1.1 hφint hbounded hrow

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c ∧
      ∃ θ : NativeP S → ℝ × EndBase K e,
        ∀ x, θ (c x).val = endTimeProduct K e x) →
    S.EndWeightConditions (fun _ => True) →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two) (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E B.val.val a →
      CovariantSobolev.SmoothTensor ad a → CovariantSobolev.SmoothTensor ad n →
      CovariantSobolev.SmoothTensor ad j → par n A → par j B →
      (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E B.val.val Z →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (q : P) (i : Fin 4),
      ‖a q ![CovariantSobolev.metricFrame g q i]‖ ≤ C * S.weight q) →
    ∀ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ →
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) →
    (∀ q : P, c₀ q.val = ⟪n q 0, j q 0⟫_ℝ) →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
    ∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    plus F = 0 → plus Z = 0 →
    Integrable (fun q => ‖read F q‖ ^ 2) μ →
    Integrable (fun q => ‖read Z q‖ ^ 2) μ →
    (∫ q, ‖read F q‖ ^ 2 ∂μ) = (∫ q, ‖read Z q‖ ^ 2 ∂μ) →
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    let φ := S.weight
    Integrable (fun q => φ q ^ 2) μ →
    (∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖) ∧
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖ := the_one_global_weight_and_the_actual_end_frame_force_curvature_agreement.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOneGlobalWeightAndTheActualEndFrameForceCurvatureAgreement
