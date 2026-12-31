import KnotHolonomy.ProofExecution20261113.OriginalTheThirdChargePairingIsIntegrableWithoutAnyFurtherCurvatureBound
import KnotHolonomy.ProofExecution20261113.OriginalTheActualParallelCorrectionReducesCurvatureEqualityToOnlyTheThirdFlux
import KnotHolonomy.ProofExecution20261113.OriginalTheExistingPhysicalCutoffErasesTheEntireThirdChargeFlux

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
open KnotHolonomy.ProofExecution20261113.OriginalTheThirdChargePairingIsIntegrableWithoutAnyFurtherCurvatureBound
open KnotHolonomy.ProofExecution20261113.OriginalTheActualParallelCorrectionReducesCurvatureEqualityToOnlyTheThirdFlux
open KnotHolonomy.ProofExecution20261113.OriginalTheExistingPhysicalCutoffErasesTheEntireThirdChargeFlux

namespace KnotHolonomy.ProofExecution20261113.OriginalAllThreePhysicalChargeTestsForceTheSameCurvatureOnTheParallelAxis

universe u

theorem all_three_physical_charge_tests_force_the_same_curvature_on_the_parallel_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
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
    let nonscalar := fun (r : ASDAdjoint.CovariantTensor E 0) =>
      ∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
        ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r q 0) a = z • a
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let good := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (r : ASDAdjoint.CovariantTensor E 0) (v : ASDAdjoint.CovariantTensor E 1) =>
      (∀ (q : P) (X : Tan q), v q ![X] = w q X • r q 0) ∧
      CovariantSobolev.SmoothTensor ad v ∧
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p)))
    ∀ (A Astar : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two)
      (l τ : ∀ p : P, Tan p →L[ℝ] ℝ) (v₁ v₂ vτ : ASDAdjoint.CovariantTensor E 1)
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    par n A → par j Astar → nonscalar n → nonscalar j →
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ASDClosedGraph.CurvatureRepresents E Astar.val.val Z →
    good l n v₁ → good l j v₂ → good τ j vτ →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    (∀ q (v : Fin 2 → Tan q), ∃ a : ℝ, F q v = a • n q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    (∀ q : P, (χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0) →
      ∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0) →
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
    let e := CovariantSobolev.metricFrame g
    (∀ q : P, 0 < φ q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    Integrable (fun q => φ q ^ 2) μ →
    (∀ K₀ : Set (Completion.Ambient disk), IsCompact K₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (q : P) (i : Fin 4), |τ q (e q i)| ≤ B * φ q) →
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖ := by
  intro K disk ν omega S hν hGeom W P μ E g ad Tan Two read plus par nonscalar dw good
    A Astar n j F Z l τ v₁ v₂ vτ χ hχ hK hn hj hnNS hjNS hunit hF hZ hnGood hjGood hτ
    G hline hBackground hout hplusF hplusZ hFin hZin henergy
    TanMap fixedTan hmeas φ e hpos hsmooth hφint hbounded hrow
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
  obtain ⟨A₀, C, _, _, _, hdiff, htests, hfinish⟩ :=
    @the_actual_parallel_correction_reduces_curvature_equality_to_only_the_third_flux
      K disk ν omega S hν hGeom A Astar n j F Z l τ v₁ v₂ vτ χ hχ hK
      hn hj hnNS hjNS hunit hF hZ hnGood hjGood hτ hline hBackground hout
      hplusF hplusZ hFin hZin henergy
  have hInt := @the_third_charge_pairing_is_integrable_without_any_further_curvature_bound
    K disk ν omega S F Z C n j τ χ hχ hK hunit hline hplusF hplusZ hFin hZin hout hdiff
    (by
      intro ψ hψ hc
      obtain ⟨D, hD, hI, _⟩ := htests ψ hψ hc
      exact ⟨D, hD, hI⟩)
  obtain ⟨B, hB, hτB⟩ := hrow
  apply hfinish hInt
  exact @the_existing_physical_cutoff_erases_the_entire_third_charge_flux
    K disk ν omega S hGeom hmeas Z (C-Z) j τ (fun q => (hunit q).2) hdiff
    B hB hpos hτB hsmooth hφint hbounded hZin hInt htests

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), 0 < ν → S.GeometryConditions →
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
    let nonscalar := fun (r : ASDAdjoint.CovariantTensor E 0) =>
      ∀ q : P, Module.finrank ℂ (E.Fiber q) = 2 ∧
        ¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r q 0) a = z • a
    let dw := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
      mvfderiv (𝓡 4) (fun p => w p (Y p)) q (X q) -
      mvfderiv (𝓡 4) (fun p => w p (X p)) q (Y q) -
      w q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let good := fun (w : ∀ p : P, Tan p →L[ℝ] ℝ)
        (r : ASDAdjoint.CovariantTensor E 0) (v : ASDAdjoint.CovariantTensor E 1) =>
      (∀ (q : P) (X : Tan q), v q ![X] = w q X • r q 0) ∧
      CovariantSobolev.SmoothTensor ad v ∧
      (∀ X : ASDConfiguration.VectorField (G := W), ASDConfiguration.SmoothVectorField X →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => w p (X p)))
    ∀ (A Astar : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F Z : Two)
      (l τ : ∀ p : P, Tan p →L[ℝ] ℝ) (v₁ v₂ vτ : ASDAdjoint.CovariantTensor E 1)
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    par n A → par j Astar → nonscalar n → nonscalar j →
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ASDClosedGraph.CurvatureRepresents E Astar.val.val Z →
    good l n v₁ → good l j v₂ → good τ j vτ →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    (∀ q (v : Fin 2 → Tan q), ∃ a : ℝ, F q v = a • n q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    (∀ q : P, (χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0) →
      ∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        G q ![X q,Y q] = Z q ![X q,Y q] + dw τ X Y q • j q 0) →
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
    let e := CovariantSobolev.metricFrame g
    (∀ q : P, 0 < φ q) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    Integrable (fun q => φ q ^ 2) μ →
    (∀ K₀ : Set (Completion.Ambient disk), IsCompact K₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C) →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ (q : P) (i : Fin 4), |τ q (e q i)| ≤ B * φ q) →
    plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖ := all_three_physical_charge_tests_force_the_same_curvature_on_the_parallel_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllThreePhysicalChargeTestsForceTheSameCurvatureOnTheParallelAxis
