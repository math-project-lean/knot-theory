import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheZeroSectorLeavesOneFixedOuterDirectionForBothActualSolutions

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
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive
open KnotHolonomy.ProofExecution20261113.OriginalOneActualReducibleRepresentativeHasTheSameOrientedEnergyAsTheDiagonalOne
open KnotHolonomy.ProofExecution20261113.OriginalTheWholeOuterFrameSuppliesTheActualFirstColumnOfTheSplit
open KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature
open KnotHolonomy.ProofExecution20261113.OriginalTheZeroSectorLeavesOneFixedOuterDirectionForBothActualSolutions

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualReducibleSolutionsHaveTheSameEnergyOnEveryRegion

universe u

theorem the_two_actual_reducible_solutions_have_the_same_energy_on_every_region :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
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
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let g := S.metricData.metric
    let m := S.order
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    (
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      let Z := Model 4
      let T := TangentSpace (𝓡 4) (M := P)
      let F := ASDAdjoint.AdjointModel
      let V := ASDAdjoint.Fiber S.bundle
      let L := Z →L[ℝ] Z
      let M := F →L[ℝ] F
      (∀ a : P,
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T a).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T q).symmL ℝ q))) ∧
      (letI := S.endGeometry.fiberBundle
       letI := S.endGeometry.vectorBundle
       let X := ASDWeightedGauge.EndModel
       let Y := ASDWeightedGauge.EndFiber S.bundle
       ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
         (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
           ((trivializationAt X Y a).symmL ℝ q)))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E),
    E.outer.baseSet = Set.univ →
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (∃ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
        (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      ∀ q w, e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      p₀ q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ASDClosedGraph.OriginalPDEAgreementGoal E S.adjoint S.atlas g μ Aref Dref m (fun _ => 1) →
    ∀ aa : ASDAdjoint.CovariantTensor E 1,
    let SmoothRep := fun (x : S.Configuration) (t : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 (m-1) (fun _ => 1) x t ∧ CovariantSobolev.SmoothTensor ad t
    ∀ x : S.Solution, SmoothRep x.val aa → S.Reducible x.val →
    0 < omega → omega < 1 / 2 →
    let ready := fun a : ASDAdjoint.CovariantTensor E 1 =>
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • a q
      let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 k,
          ⇑(z.val 0) =ᵐ[μ] row 0
    ready aa → ready b →
    let diff : ASDAdjoint.CovariantTensor E 1 := fun q => aa q - b q
    0 < ν → ActualFlatNormalConvention S →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c) →
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    ∃ (A : ASDConfiguration.SmoothSU2Connection E) (F Z : Two),
      A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa ∧
      ASDClosedGraph.CurvatureRepresents E A.val.val F ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
      plus F = 0 ∧ plus Z = 0 ∧
      sameNativeWeakCurvature S x.val F ∧ sameNativeWeakCurvature S a.val Z ∧
    ∃ N J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) ∧
      (∀ (q : P) (w : E.Fiber q),
        (E.outer (⟨q.val, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w⟩ :
          TotalSpace SU2Model E.AmbientFiber)).2 =
          Complex.I • ((2 : ℂ) •
            (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
              EuclideanSpace.basisFun (Fin 2) ℂ 0) -
            (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2)) ∧
      CovariantSobolev.SmoothTensor ad N ∧ CovariantSobolev.SmoothTensor ad J ∧
      par N A ∧ par J U ∧
      (∀ q, ‖N q 0‖ = 1 ∧ ‖J q 0‖ = 1) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (N q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (N q 0) v) = -v) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) ∧
    (∀ q : P, c₀ q.val = ε * ⟪N q 0, J q 0⟫_ℝ) ∧
    let n' : ASDAdjoint.CovariantTensor E 0 := fun q => ε • N q
    let projF : Two := fun q =>
      ((innerSL ℝ (n' q 0)).smulRight (J q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n' q 0, J q 0⟫_ℝ
    let Z₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let Read := fun q : P =>
      CFCMetricReadout.originalTensorReadout (p := 0) (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
    ∃ y : Lp Z₀ 2 μ, (∀ᵐ q ∂μ, y q = S.weight q • Read q (J q)) ∧
    ((∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖diff q ![v]‖) ∧
    plus projF = 0 ∧ (∫ q, ‖read projF q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read projF =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, projF q = Z q ∧ ‖read F q‖ = ‖read Z q‖) ∧
    ∀ Q : Set P, (∫ q in Q, ‖read F q‖ ^ 2 ∂μ) = (∫ q in Q, ‖read Z q‖ ^ 2 ∂μ) := by
  intro K disk ν omega S hG G P μ E g m Dref Aref ad Tan hM hAb hWeight
    a U houter p₀ hsplit hN hpar b hrep hU par hPDE aa SmoothRep x hx hred
    hpos hsmall ready ha hb diff hν hNormal hcut Two read plus
  let _ := G.ambientCharts
  let _ := G.ambientManifold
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
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  have hSmooth : CovariantSobolev.SmoothTensor ad b := by
    let W : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • b q
    have hW : CovariantSobolev.SmoothTensor ad W := hb.1
    have hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.weight := hWeight.1.1
    have hProd : CovariantSobolev.SmoothTensor ad (fun q => S.weight q • W q) := by
      apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E S.adjoint _).mpr
      intro V hV Y hY q hq
      have hAt :=
        (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E S.adjoint W).mp
          hW V hV Y hY q hq
      exact ((hφ q).smul_section (hAt.contMDiffAt (hV.mem_nhds hq))).contMDiffWithinAt
    have hEq : (fun q => S.weight q • W q : ASDAdjoint.CovariantTensor E 1) = b :=
      funext fun q => smul_inv_smul₀ (ne_of_gt (hWeight.1.2.1 q).1) _
    rw [hEq] at hProd
    exact hProd
  obtain ⟨A, F, hA, hF, hxF, hFp, _⟩ :=
    one_smooth_realization_of_an_actual_solution_has_pointwise_anti_self_dual_curvature
      S hG hPDE x aa hx.1 hx.2
  obtain ⟨U', Z, hU', hZ', haZ, hZp, _⟩ :=
    one_smooth_realization_of_an_actual_solution_has_pointwise_anti_self_dual_curvature
      S hG hPDE a b hrep hSmooth
  have he : U'.val.val = U.val.val := hU'.trans hU.symm
  have hZ : ASDClosedGraph.CurvatureRepresents E U.val.val Z := he ▸ hZ'
  refine ⟨A, F, Z, hA, hF, hZ, hFp, hZp, hxF, haZ, ?_⟩
  exact the_zero_sector_leaves_one_fixed_outer_direction_for_both_actual_solutions
    S hG hM hAb hWeight a U houter hsplit hN hpar b hrep hU
    A aa hA x.val hx hred hpos hsmall ha hb hν hNormal hcut F Z hF hZ hFp hZp hxF haZ

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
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
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let g := S.metricData.metric
    let m := S.order
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let Tan := TangentSpace (𝓡 4) (M := P)
    (
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      let Z := Model 4
      let T := TangentSpace (𝓡 4) (M := P)
      let F := ASDAdjoint.AdjointModel
      let V := ASDAdjoint.Fiber S.bundle
      let L := Z →L[ℝ] Z
      let M := F →L[ℝ] F
      (∀ a : P,
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V a).symmL ℝ q)) ∧
        @Measurable P M (borel P) (borel M)
          (fun q => ((trivializationAt F V a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt F V q).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T a).symmL ℝ q)) ∧
        @Measurable P L (borel P) (borel L)
          (fun q => ((trivializationAt Z T a).continuousLinearMapAt ℝ q).comp
            ((trivializationAt Z T q).symmL ℝ q))) ∧
      (letI := S.endGeometry.fiberBundle
       letI := S.endGeometry.vectorBundle
       let X := ASDWeightedGauge.EndModel
       let Y := ASDWeightedGauge.EndFiber S.bundle
       ∀ a : P, @Measurable P (X →L[ℝ] X) (borel P) (borel (X →L[ℝ] X))
         (fun q => ((trivializationAt X Y q).continuousLinearMapAt ℝ q).comp
           ((trivializationAt X Y a).symmL ℝ q)))) →
    (∀ side : Bool,
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) ∧
      ∀ p v, ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E),
    E.outer.baseSet = Set.univ →
    let p₀ := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    (∃ (L : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
        (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
      ∀ q w, e.val q (((e.val q).symm w).1, 0) = p₀ q w) →
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      p₀ q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (U.val.val s q v)) →
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let par := fun (r : ASDAdjoint.CovariantTensor E 0)
        (B : ASDConfiguration.SmoothSU2Connection E) =>
      let R := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
        ASDAdjoint.AdjointFiber.toEnd _ (r p 0) (s p)
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (R s) ∧
        ∀ (q : P) (d : Tan q),
          B.val.val (R s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (r q 0) (B.val.val s q d)
    ASDClosedGraph.OriginalPDEAgreementGoal E S.adjoint S.atlas g μ Aref Dref m (fun _ => 1) →
    ∀ aa : ASDAdjoint.CovariantTensor E 1,
    let SmoothRep := fun (x : S.Configuration) (t : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 (m-1) (fun _ => 1) x t ∧ CovariantSobolev.SmoothTensor ad t
    ∀ x : S.Solution, SmoothRep x.val aa → S.Reducible x.val →
    0 < omega → omega < 1 / 2 →
    let ready := fun a : ASDAdjoint.CovariantTensor E 1 =>
      let Z : ASDAdjoint.CovariantTensor E 1 := fun q => (S.weight q)⁻¹ • a q
      let row := fun (j : ℕ) (q : P) => CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) Z j q
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel Z ∧
        ∃ k : ℕ, 4 ≤ k ∧ ∃ z : ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 k,
          ⇑(z.val 0) =ᵐ[μ] row 0
    ready aa → ready b →
    let diff : ASDAdjoint.CovariantTensor E 1 := fun q => aa q - b q
    0 < ν → ActualFlatNormalConvention S →
    (∀ e : Bool, ∃ c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e),
      ActualUncutEndRead S e c) →
    let Two := ASDClosedGraph.TwoForm E
    let read := readOriginalFullCurvature S
    let plus := ASDClosedGraph.selfDualPart E g
    ∃ (A : ASDConfiguration.SmoothSU2Connection E) (F Z : Two),
      A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa ∧
      ASDClosedGraph.CurvatureRepresents E A.val.val F ∧
      ASDClosedGraph.CurvatureRepresents E U.val.val Z ∧
      plus F = 0 ∧ plus Z = 0 ∧
      sameNativeWeakCurvature S x.val F ∧ sameNativeWeakCurvature S a.val Z ∧
    ∃ N J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from p₀ q.val w) - w)) ∧
      (∀ (q : P) (w : E.Fiber q),
        (E.outer (⟨q.val, ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w⟩ :
          TotalSpace SU2Model E.AmbientFiber)).2 =
          Complex.I • ((2 : ℂ) •
            (((E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
              EuclideanSpace.basisFun (Fin 2) ℂ 0) -
            (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2)) ∧
      CovariantSobolev.SmoothTensor ad N ∧ CovariantSobolev.SmoothTensor ad J ∧
      par N A ∧ par J U ∧
      (∀ q, ‖N q 0‖ = 1 ∧ ‖J q 0‖ = 1) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (N q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (N q 0) v) = -v) ∧
      (∀ (q : P) (v : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
        (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) v) = -v) ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) ∧
    (∀ q : P, c₀ q.val = ε * ⟪N q 0, J q 0⟫_ℝ) ∧
    let n' : ASDAdjoint.CovariantTensor E 0 := fun q => ε • N q
    let projF : Two := fun q =>
      ((innerSL ℝ (n' q 0)).smulRight (J q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n' q 0, J q 0⟫_ℝ
    let Z₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let Read := fun q : P =>
      CFCMetricReadout.originalTensorReadout (p := 0) (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
    ∃ y : Lp Z₀ 2 μ, (∀ᵐ q ∂μ, y q = S.weight q • Read q (J q)) ∧
    ((∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖diff q ![v]‖) ∧
    plus projF = 0 ∧ (∫ q, ‖read projF q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read projF =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, projF q = Z q ∧ ‖read F q‖ = ‖read Z q‖) ∧
    ∀ Q : Set P, (∫ q in Q, ‖read F q‖ ^ 2 ∂μ) = (∫ q in Q, ‖read Z q‖ ^ 2 ∂μ) := the_two_actual_reducible_solutions_have_the_same_energy_on_every_region.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualReducibleSolutionsHaveTheSameEnergyOnEveryRegion
