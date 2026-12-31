import KnotHolonomy.ProofExecution20261113.OriginalAnySmoothConnectionAndItsParallelDirectionDifferentiateTheScalarPerturbation
import KnotHolonomy.ProofExecution20261113.OriginalTheSameOddChargeTestsTheUncutVariationAndItsTwoActualCutoffSlots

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
open KnotHolonomy.ProofExecution20261113.OriginalAnySmoothConnectionAndItsParallelDirectionDifferentiateTheScalarPerturbation
open KnotHolonomy.ProofExecution20261113.OriginalTheSameOddChargeTestsTheUncutVariationAndItsTwoActualCutoffSlots

namespace KnotHolonomy.ProofExecution20261113.OriginalTheScalarPerturbationSuppliesBothChargeTestsOnTheSameParallelDirection

universe u

theorem the_scalar_perturbation_supplies_both_charge_tests_on_the_same_parallel_direction :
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
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (j : ASDAdjoint.CovariantTensor E 0),
    let S₀ := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
      ASDAdjoint.AdjointFiber.toEnd _ (j p 0) (s p)
    let par := fun (A : ASDConfiguration.SmoothSU2Connection E) =>
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (S₀ s) ∧
        ∀ (q : P) (d : Tan q),
          A.val.val (S₀ s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (A.val.val s q d)
    par U →
    ∀ (w : ∀ p : P, Tan p →L[ℝ] ℝ) (v : ASDAdjoint.CovariantTensor E 1),
    (∀ (q : P) (X : Tan q), v q ![X] = w q X • j q 0) →
    CovariantSobolev.SmoothTensor ad v →
    (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
    ∀ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E U.val.val F →
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (j q 0) a = z • a) →
    ∃ (U₁ : ASDConfiguration.SmoothSU2Connection E) (F₁ : ASDClosedGraph.TwoForm E),
      U₁.val.val = ASDAdjoint.addToConnection E U.val.val v ∧
      par U₁ ∧ ASDClosedGraph.CurvatureRepresents E U₁.val.val F₁ ∧
      (∀ X Y : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (F₁ - F) q ![X q,Y q] =
          (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
           mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
           w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • j q 0) ∧
      let plus := ASDClosedGraph.selfDualPart E g
      let read := readOriginalFullCurvature S
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ∃ Dχ : ASDClosedGraph.TwoForm E,
        (∀ X Y : ASDConfiguration.VectorField (G := G),
          ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
          ∀ q : P, Dχ q ![X q,Y q] =
            (χ q * (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
              mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
              w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) +
              (mvfderiv (𝓡 4) χ q (X q) * w q (Y q) -
               mvfderiv (𝓡 4) χ q (Y q) * w q (X q))) • j q 0) ∧
        (let b := fun q => ⟪read F q, read Dχ q⟫_ℝ -
          2 * ⟪read (plus F) q, read (plus Dχ) q⟫_ℝ
         Integrable b μ ∧ (∫ q, b q ∂μ) = 0) ∧
        (plus F = 0 →
          Integrable (fun q => ⟪read F q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read F q, read Dχ q⟫_ℝ ∂μ) = 0) := by
  intro K disk ν omega S hν hGeom G P μ E g ad Tan U j S₀ par hpar w v hvw hv hw F hF hj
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
  obtain ⟨hc, U₁, F₁, hU₁, hpar₁, hF₁, hdw⟩ :=
    @any_smooth_connection_and_its_parallel_direction_differentiate_the_scalar_perturbation
      K disk ν omega S U j hpar w v hvw hv hw F hF
  refine ⟨U₁, F₁, hU₁, hpar₁, hF₁, hdw, ?_⟩
  intro plus read χ hχ hK
  have hnew : ASDClosedGraph.CurvatureRepresents E
      (ASDAdjoint.addToConnection E U.val.val v) F₁ := by
    rw [← hU₁]
    exact hF₁
  obtain ⟨Dχ, hcut, hodd, hasd⟩ :=
    @the_same_odd_charge_tests_the_uncut_variation_and_its_two_actual_cutoff_slots
      K disk ν omega S hν hGeom U j hj v hv hc F F₁ hF hnew χ hχ hK
  refine ⟨Dχ, ?_, hodd, hasd⟩
  intro X Y hX hY q
  rw [hcut q (X q) (Y q), hdw X Y hX hY q, hvw q (Y q), hvw q (X q)]
  simp only [add_smul, sub_smul, mul_smul]
  rfl

private theorem checkedExpected :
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
    ∀ (U : ASDConfiguration.SmoothSU2Connection E) (j : ASDAdjoint.CovariantTensor E 0),
    let S₀ := fun (s : ASDAdjoint.OriginalSection E) (p : P) =>
      ASDAdjoint.AdjointFiber.toEnd _ (j p 0) (s p)
    let par := fun (A : ASDConfiguration.SmoothSU2Connection E) =>
      ∀ s : ASDAdjoint.OriginalSection E, ASDAdjoint.SmoothOriginalSection E s →
        ASDAdjoint.SmoothOriginalSection E (S₀ s) ∧
        ∀ (q : P) (d : Tan q),
          A.val.val (S₀ s) q d =
            ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (A.val.val s q d)
    par U →
    ∀ (w : ∀ p : P, Tan p →L[ℝ] ℝ) (v : ASDAdjoint.CovariantTensor E 1),
    (∀ (q : P) (X : Tan q), v q ![X] = w q X • j q 0) →
    CovariantSobolev.SmoothTensor ad v →
    (∀ X : ASDConfiguration.VectorField (G := G), ASDConfiguration.SmoothVectorField X →
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p))) →
    ∀ F : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E U.val.val F →
    (∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
       ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (j q 0) a = z • a) →
    ∃ (U₁ : ASDConfiguration.SmoothSU2Connection E) (F₁ : ASDClosedGraph.TwoForm E),
      U₁.val.val = ASDAdjoint.addToConnection E U.val.val v ∧
      par U₁ ∧ ASDClosedGraph.CurvatureRepresents E U₁.val.val F₁ ∧
      (∀ X Y : ASDConfiguration.VectorField (G := G),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (F₁ - F) q ![X q,Y q] =
          (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
           mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
           w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) • j q 0) ∧
      let plus := ASDClosedGraph.selfDualPart E g
      let read := readOriginalFullCurvature S
      ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      ∃ Dχ : ASDClosedGraph.TwoForm E,
        (∀ X Y : ASDConfiguration.VectorField (G := G),
          ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
          ∀ q : P, Dχ q ![X q,Y q] =
            (χ q * (mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
              mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
              w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)) +
              (mvfderiv (𝓡 4) χ q (X q) * w q (Y q) -
               mvfderiv (𝓡 4) χ q (Y q) * w q (X q))) • j q 0) ∧
        (let b := fun q => ⟪read F q, read Dχ q⟫_ℝ -
          2 * ⟪read (plus F) q, read (plus Dχ) q⟫_ℝ
         Integrable b μ ∧ (∫ q, b q ∂μ) = 0) ∧
        (plus F = 0 →
          Integrable (fun q => ⟪read F q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read F q, read Dχ q⟫_ℝ ∂μ) = 0) := the_scalar_perturbation_supplies_both_charge_tests_on_the_same_parallel_direction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheScalarPerturbationSuppliesBothChargeTestsOnTheSameParallelDirection
