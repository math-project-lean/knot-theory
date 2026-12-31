import KnotHolonomy.ProofExecution20261113.OriginalAllAxisLimitsChooseOneSignOnTheWholeCompletedSurface
import KnotHolonomy.ProofExecution20261113.OriginalTheActualDualAndTheTwoOriginalCurvaturesGiveOneEnergyDensity
import KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget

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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalTheActualDualAndTheTwoOriginalCurvaturesGiveOneEnergyDensity
open OriginalAllAxisLimitsChooseOneSignOnTheWholeCompletedSurface
open OriginalTheAngleBetweenTheActualParallelDirectionsHasItsOwnPhysicalDifferential
open private smooth_smul from KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private weightedSectorJet from KnotHolonomy.ProofExecution20261113.OriginalCartanAxisHasItsActualScalarTarget

namespace KnotHolonomy.ProofExecution20261113.OriginalOneWeightedAxisAndOnePointwiseBoundGiveAllTheEnergyComparisons

universe u

theorem one_weighted_axis_and_one_pointwise_bound_give_all_the_energy_comparisons :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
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
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, q.val ∉ originalCompletionCompactBody disk 3 →
      ∀ v : Tan q, S.nativeAdjoint.val (fun p => j p 0) q v = 0) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := W) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪n p 0, j p 0⟫_ℝ) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) ∧
    (∀ q : P, c₀ q.val = ε * ⟪n q 0, j q 0⟫_ℝ) ∧
    let n' : ASDAdjoint.CovariantTensor E 0 := fun q => ε • n q
    let G : Two := fun q =>
      ((innerSL ℝ (n' q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n' q 0, j q 0⟫_ℝ
    let Z₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let Read := fun q : P =>
      CFCMetricReadout.originalTensorReadout (p := 0) (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
    ∃ y : Lp Z₀ 2 μ, (∀ᵐ q ∂μ, y q = S.weight q • Read q (j q)) ∧
    ∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    plus F = 0 → plus Z = 0 →
    ∀ x x' : S.Configuration,
    sameNativeWeakCurvature S x F → sameNativeWeakCurvature S x' Z →
    ((∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖) ∧
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖) ∧
    ∀ Q : Set P, (∫ q in Q, ‖read F q‖ ^ 2 ∂μ) = (∫ q in Q, ‖read Z q‖ ^ 2 ∂μ) := by
  intro K disk ν omega S hν hG hM hN hFlat hFrames hclock hW W P μ E g ad Tan Two
    read plus par dw A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ hbound horb hend hlocal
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
  let c := fun q : P => ⟪n q 0, j q 0⟫_ℝ
  have hc : Continuous c := by
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ :=
      @the_angle_between_the_actual_parallel_directions_has_its_own_physical_differential
        K disk ν omega S A B n j F Z a hAB ha hn hj hAn hBj hunit hF hZ
    exact hs.continuous
  obtain ⟨g₀, hg₀, hreg, ⟨ε, hε, haxis⟩, _⟩ :=
    all_axis_limits_choose_one_sign_on_the_whole_completed_surface S hG hν c hc hlocal
  let c₀ := fun p => ε * g₀ p
  have hc₀ : Continuous c₀ := continuous_const.mul hg₀
  have haxis₀ (s : Completion.Surface disk) : c₀ (Completion.surfaceMap disk s) = 1 := by
    change ε * g₀ _ = 1
    rw [haxis]
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hreg₀ (q : P) : c₀ q.val = ε * ⟪n q 0, j q 0⟫_ℝ :=
    congrArg (fun r => ε * r) (hreg q)
  refine ⟨ε, hε, c₀, hc₀, haxis₀, hreg₀, ?_⟩
  intro n' G c' Z₀ Read
  have hn' : CovariantSobolev.SmoothTensor ad n' :=
    smooth_smul E S.adjoint n hn ε
  have hunit' (q : P) : ‖n' q 0‖ = 1 ∧ ‖j q 0‖ = 1 := by
    refine ⟨?_, (hunit q).2⟩
    change ‖ε • n q 0‖ = 1
    rw [norm_smul, (hunit q).1, mul_one]
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hval (q : P) : c₀ q.val = ⟪n' q 0, j q 0⟫_ℝ := by
    change c₀ q.val = ⟪ε • n q 0, j q 0⟫_ℝ
    rw [real_inner_smul_left]
    exact hreg₀ q
  -- Scalar multiplication in the actual adjoint fiber is read by the
  -- real-linear inclusion, even though the original fibers are complex.
  have hact (q : P) (v : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (n' q 0) v =
        ε • ASDAdjoint.AdjointFiber.toEnd _ (n q 0) v := by
    let I := ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q)
    change I (ε • n q 0) v = ε • I (n q 0) v
    rw [map_smul, smul_apply]
  have hAn' : par n' A := by
    let R' := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
      ASDAdjoint.AdjointFiber.toEnd _ (n' p 0) (s p)
    change ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
      ASDAdjoint.SmoothOriginalSection E (R' s) ∧
      ∀ (q : P) (d : Tan q), A.val.val (R' s) q d =
        ASDAdjoint.AdjointFiber.toEnd _ (n' q 0) (A.val.val s q d)
    intro s hs
    let r : ASDAdjoint.OriginalSection E :=
      fun p => ASDAdjoint.AdjointFiber.toEnd _ (n p 0) (s p)
    have hr : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p, r p⟩ : TotalSpace SU2Model E.Fiber)) := (hAn s hs).1
    have hR : R' s = ε • r := funext fun p => hact p (s p)
    rw [hR]
    refine ⟨?_, ?_⟩
    · exact hr.const_smul_section (a := ε)
    · intro q d
      have hlin := A.val.val.isCovariantDerivativeOnUniv.smul_const ε
        ((hr q).mdifferentiableAt (by simp))
      have hpar : A.val.val r q d =
          ASDAdjoint.AdjointFiber.toEnd _ (n q 0) (A.val.val s q d) := (hAn s hs).2 q d
      rw [hlin, smul_apply, hpar, hact]
  obtain ⟨cJ, hJc⟩ := weightedSectorJet S hG (fun p => (hFrames p).2.2.2)
    (fun p => (hFrames p).1) hW j hj horb (fun q => (hunit q).2) hend
  let b := ASDDomains.coefficientBasis
  let Adj := ASDAdjoint.Fiber E
  let Dref := S.nativeAdjoint
  let m := S.order
  let y : Lp Z₀ 2 μ :=
    (ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val Dref 0 (m-1) cJ).ofLp 0
  have hy : ∀ᵐ q ∂μ, y q = S.weight q • Read q (j q) := by
    have h0 : ∀ᵐ q ∂μ, y q =
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) cJ.val.val 0 q := by
      exact (cJ.val.property.2 (0 : Fin (m-1+1))).coeFn_toLp
    filter_upwards [h0] with q hq
    rw [hq, ← map_smul]
    have hq0 : cJ.val.val q = S.weight q • j q := congrFun hJc q
    rw [← hq0]
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
       (CovariantSobolev.jetAt ad g Dref.val cJ.val.val 0 q
         (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
       CovariantSobolev.metricFiberCoefficient ad b q
         (cJ.val.val q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change cJ.val.val q _ = cJ.val.val q _
    exact congrArg (cJ.val.val q) (Subsingleton.elim _ _)
  refine ⟨y, hy, ?_⟩
  intro l hl hdl hplusF hplusZ x x' hx hx'
  exact @the_actual_dual_and_the_two_original_curvatures_give_one_energy_density
    K disk ν omega S hν hG hM hN hFlat hFrames hclock hW
    A B n' j F Z a hAB ha hn' hj hAn' hBj hunit' hF hZ hbound
    c₀ hc₀ haxis₀ hval l hl hdl hplusF hplusZ x x' hx hx' y hy

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
    Measured S → ActualFlatNormalConvention S → S.BoundaryIsFlat →
    ActualSourceFrameReads S →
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
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, q.val ∉ originalCompletionCompactBody disk 3 →
      ∀ v : Tan q, S.nativeAdjoint.val (fun p => j p 0) q v = 0) →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := W) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪n p 0, j p 0⟫_ℝ) →
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∃ c₀ : Completion.Ambient disk → ℝ, Continuous c₀ ∧
    (∀ s, c₀ (Completion.surfaceMap disk s) = 1) ∧
    (∀ q : P, c₀ q.val = ε * ⟪n q 0, j q 0⟫_ℝ) ∧
    let n' : ASDAdjoint.CovariantTensor E 0 := fun q => ε • n q
    let G : Two := fun q =>
      ((innerSL ℝ (n' q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    let c := fun q : P => ⟪n' q 0, j q 0⟫_ℝ
    let Z₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let Read := fun q : P =>
      CFCMetricReadout.originalTensorReadout (p := 0) (V := ASDAdjoint.Fiber E)
        ad g q ASDDomains.coefficientBasis
    ∃ y : Lp Z₀ 2 μ, (∀ᵐ q ∂μ, y q = S.weight q • Read q (j q)) ∧
    ∀ l : ∀ p : P, Tan p →L[ℝ] ℝ,
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => l p (X p))) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    plus F = 0 → plus Z = 0 →
    ∀ x x' : S.Configuration,
    sameNativeWeakCurvature S x F → sameNativeWeakCurvature S x' Z →
    ((∃ T : ℝ, 1 ≤ T ∧ ∀ p, T ≤ actualCompletedHeight disk p → 1 / 2 < c₀ p) ∧
    (∀ (q : P) (v : Tan q), |mvfderiv (𝓡 4) c q v| ≤ 2 * ‖a q ![v]‖) ∧
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖) ∧
    ∀ Q : Set P, (∫ q in Q, ‖read F q‖ ^ 2 ∂μ) = (∫ q in Q, ‖read Z q‖ ^ 2 ∂μ) := one_weighted_axis_and_one_pointwise_bound_give_all_the_energy_comparisons.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneWeightedAxisAndOnePointwiseBoundGiveAllTheEnergyComparisons
