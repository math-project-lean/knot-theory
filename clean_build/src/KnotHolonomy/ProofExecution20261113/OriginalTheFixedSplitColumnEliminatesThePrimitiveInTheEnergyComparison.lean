import KnotHolonomy.ProofExecution20261113.OriginalOneGlobalEigenvectorReadsTheActualScalarPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalOneActualReducibleRepresentativeHasTheSameOrientedEnergyAsTheDiagonalOne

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFixedSplitColumnEliminatesThePrimitiveInTheEnergyComparison

universe u

theorem the_fixed_split_column_eliminates_the_primitive_in_the_energy_comparison :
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
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    (∃ (s : ASDAdjoint.OriginalSection E) (D : ∀ q : P, E.Fiber q →L[ℂ] ℂ),
      ASDAdjoint.SmoothOriginalSection E s ∧
      (∀ t : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E t →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => D p (t p))) ∧
      (∀ q, D q (s q) = 1) ∧
      ∀ (q : P) (w : E.Fiber q), (show E.Fiber q from pr q.val w) = D q w • s q) →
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
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1),
    A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    let SmoothRep := fun (x : S.Configuration) (t : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 (m-1) (fun _ => 1) x t ∧ CovariantSobolev.SmoothTensor ad t
    ∀ x : S.Configuration, SmoothRep x aa → S.Reducible x →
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
    ∀ F Z : Two,
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E U.val.val Z →
      plus F = 0 → plus Z = 0 →
      sameNativeWeakCurvature S x F → sameNativeWeakCurvature S a.val Z →
    ∃ N J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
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
    a U n L e pr hN hpar hcolumn b hrep hU par A aa hA SmoothRep x hx hred
    hpos hsmall ready ha hb diff hν hNormal hcut Two read plus F Z
    hF hZ hFp hZp hxF haZ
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
  obtain ⟨s, D, hs, hD, hone, hproj⟩ := hcolumn
  obtain ⟨N, J, hJ, hNs, hJs, hNA, hJU, hunit, hN2, hJ2,
      ε, hε, c₀, hc, hsurface, hangle, y, hy, hcompare⟩ :=
    one_actual_reducible_representative_has_the_same_oriented_energy_as_the_diagonal_one
      S hG hM hAb hWeight a U n L e hN hpar b hrep hU A aa hA
        x hx hred hpos hsmall ha hb hν hNormal hcut F Z hF hZ hFp hZp hxF haZ
  have hact (q : P) (w : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (D q w • s q) - w) :=
    (hJ q w).trans (congrArg
      (fun v : E.Fiber q => Complex.I • ((2 : ℂ) • v - w)) (hproj q w))
  have heig (q : P) :
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (s q) = Complex.I • s q := by
    rw [hact q, hone q, one_smul, two_smul, add_sub_cancel_right]
  have hspan (q : P) (w : E.Fiber q)
      (hw : ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w = Complex.I • w) :
      w = D q w • s q := by
    rw [hact q] at hw
    have he := smul_right_injective (E.Fiber q) Complex.I_ne_zero hw
    have htwo : (2 : ℂ) • (D q w • s q) = (2 : ℂ) • w := by
      rw [sub_eq_iff_eq_add.mp he, two_smul ℂ w]
    exact (smul_right_injective (E.Fiber q) (by norm_num : (2 : ℂ) ≠ 0) htwo).symm
  obtain ⟨l, hl, hdl⟩ :=
    one_global_eigenvector_reads_the_actual_scalar_primitive
      S U J Z hJU (fun q => (hunit q).2) hZ s D hs hD hone heig hspan
  exact ⟨N, J, hJ, hNs, hJs, hNA, hJU, hunit, hN2, hJ2,
    ε, hε, c₀, hc, hsurface, hangle, y, hy, hcompare l hl hdl⟩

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
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E)
      (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
      pr q.val w = S.normalReduction.projection q w) →
    (∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ∀ (q : P) (v : Tan q),
        U.val.val (fun p => pr p.val (s p)) q v = pr q.val (U.val.val s q v)) →
    (∃ (s : ASDAdjoint.OriginalSection E) (D : ∀ q : P, E.Fiber q →L[ℂ] ℂ),
      ASDAdjoint.SmoothOriginalSection E s ∧
      (∀ t : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E t →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ (fun p => D p (t p))) ∧
      (∀ q, D q (s q) = 1) ∧
      ∀ (q : P) (w : E.Fiber q), (show E.Fiber q from pr q.val w) = D q w • s q) →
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
    ∀ (A : ASDConfiguration.SmoothSU2Connection E) (aa : ASDAdjoint.CovariantTensor E 1),
    A.val.val = ASDAdjoint.addToConnection E Aref.val.val aa →
    let SmoothRep := fun (x : S.Configuration) (t : ASDAdjoint.CovariantTensor E 1) =>
      ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref
        1 (m-1) (fun _ => 1) x t ∧ CovariantSobolev.SmoothTensor ad t
    ∀ x : S.Configuration, SmoothRep x aa → S.Reducible x →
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
    ∀ F Z : Two,
      ASDClosedGraph.CurvatureRepresents E A.val.val F →
      ASDClosedGraph.CurvatureRepresents E U.val.val Z →
      plus F = 0 → plus Z = 0 →
      sameNativeWeakCurvature S x F → sameNativeWeakCurvature S a.val Z →
    ∃ N J : ASDAdjoint.CovariantTensor E 0,
      (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) ∧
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
    ∀ Q : Set P, (∫ q in Q, ‖read F q‖ ^ 2 ∂μ) = (∫ q in Q, ‖read Z q‖ ^ 2 ∂μ) := the_fixed_split_column_eliminates_the_primitive_in_the_energy_comparison.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheFixedSplitColumnEliminatesThePrimitiveInTheEnergyComparison
