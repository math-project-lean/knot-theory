import KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings
import KnotHolonomy.ProofExecution20261113.OriginalTheScalarPerturbationSuppliesBothChargeTestsOnTheSameParallelDirection
import KnotHolonomy.ProofExecution20261113.OriginalTheThirdTestAndEqualChargeForceEqualityOnOneActualAxis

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
open KnotHolonomy.ProofExecution20261113.OriginalTheScalarPerturbationSuppliesBothChargeTestsOnTheSameParallelDirection
open KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings
open KnotHolonomy.ProofExecution20261113.OriginalTheThirdTestAndEqualChargeForceEqualityOnOneActualAxis
open private smooth_pair_for_slot from KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualParallelCorrectionReducesCurvatureEqualityToOnlyTheThirdFlux

universe u

theorem the_actual_parallel_correction_reduces_curvature_equality_to_only_the_third_flux :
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
    ∃ (A₀ : ASDConfiguration.SmoothSU2Connection E) (C : Two),
      A₀.val.val = ASDAdjoint.addToConnection E Astar.val.val vτ ∧
      par j A₀ ∧ ASDClosedGraph.CurvatureRepresents E A₀.val.val C ∧
      (∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (C - Z) q ![X q,Y q] = dw τ X Y q • j q 0) ∧
      (∀ χ' : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ' → HasCompactSupport χ' →
        ∃ Dχ : Two,
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ' q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ' q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ' q (Y q) * τ q (X q))) • j q 0) ∧
          Integrable (fun q => ⟪read Z q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read Z q, read Dχ q⟫_ℝ ∂μ) = 0) ∧
      (Integrable (fun q => ⟪read (C - Z) q, read Z q⟫_ℝ) μ →
       (∫ q, ⟪read (C - Z) q, read Z q⟫_ℝ ∂μ) = 0 →
       plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖) := by
  intro K disk ν omega S hν hGeom W P μ E g ad Tan Two read plus par nonscalar dw good
    A Astar n j F Z l τ v₁ v₂ vτ χ hχ hK hn hj hnNS hjNS hunit hF hZ hnGood hjGood hτ
    G hline hLambda hout hplusF hplusZ hFin hZin henergy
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
  obtain ⟨A₀, C, hA₀, hj₀, hC, hdiff, htest⟩ :=
    @the_scalar_perturbation_supplies_both_charge_tests_on_the_same_parallel_direction
      K disk ν omega S hν hGeom Astar j hj τ vτ hτ.1 hτ.2.1 hτ.2.2 Z hZ hjNS
  refine ⟨A₀, C, hA₀, hj₀, hC, hdiff, ?_, ?_⟩
  · intro χ' hχ' hK'
    obtain ⟨Dχ, hD, _, hzero⟩ := htest χ' hχ' hK'
    exact ⟨Dχ, hD, hzero hplusZ⟩
  · intro hflux hzero
    have hsupport : ∀ q, C q ≠ G q → χ q = 1 ∧ mvfderiv (𝓡 4) χ q = 0 := by
      intro q hne
      have hbad : (χ q ≠ 1 ∨ mvfderiv (𝓡 4) χ q ≠ 0) → False := by
        intro hjet
        apply hne
        apply ContinuousAlternatingMap.ext
        intro v
        obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
        rw [← hv, hout q hjet X Y hX hY]
        have hd : C q ![X q,Y q] - Z q ![X q,Y q] = dw τ X Y q • j q 0 :=
          hdiff X Y hX hY q
        rw [← hd, add_comm, sub_add_cancel]
      constructor
      · exact Classical.byContradiction (fun h => hbad (Or.inl h))
      · exact Classical.byContradiction (fun h => hbad (Or.inr h))
    obtain ⟨D, T, hslots, hcover, hb⟩ :=
      @the_same_compact_scalar_test_supplies_both_genuine_curvature_pairings
        K disk ν omega S hν hGeom A A₀ n j F C Z l v₁ v₂ χ hχ hK hn hj₀ hnNS hjNS
        hunit hF hC hnGood hjGood hline hLambda hsupport
    exact @the_third_test_and_equal_charge_force_equality_on_one_actual_axis
      K disk ν omega S F G C Z D T n j hunit hplusF hplusZ hslots hcover
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (C - Z) (by rw [add_comm, sub_add_cancel])
      hflux hzero hFin hZin henergy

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
    ∃ (A₀ : ASDConfiguration.SmoothSU2Connection E) (C : Two),
      A₀.val.val = ASDAdjoint.addToConnection E Astar.val.val vτ ∧
      par j A₀ ∧ ASDClosedGraph.CurvatureRepresents E A₀.val.val C ∧
      (∀ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
        ∀ q : P, (C - Z) q ![X q,Y q] = dw τ X Y q • j q 0) ∧
      (∀ χ' : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ' → HasCompactSupport χ' →
        ∃ Dχ : Two,
          (∀ X Y : ASDConfiguration.VectorField (G := W),
            ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
            ∀ q : P, Dχ q ![X q,Y q] =
              (χ' q * dw τ X Y q +
                (mvfderiv (𝓡 4) χ' q (X q) * τ q (Y q) -
                 mvfderiv (𝓡 4) χ' q (Y q) * τ q (X q))) • j q 0) ∧
          Integrable (fun q => ⟪read Z q, read Dχ q⟫_ℝ) μ ∧
          (∫ q, ⟪read Z q, read Dχ q⟫_ℝ ∂μ) = 0) ∧
      (Integrable (fun q => ⟪read (C - Z) q, read Z q⟫_ℝ) μ →
       (∫ q, ⟪read (C - Z) q, read Z q⟫_ℝ ∂μ) = 0 →
       plus G = 0 ∧ (∫ q, ‖read G q - read Z q‖ ^ 2 ∂μ) = 0 ∧
       read G =ᵐ[μ] read Z ∧ ∀ᵐ q ∂μ, G q = Z q ∧ ‖read F q‖ = ‖read Z q‖) := the_actual_parallel_correction_reduces_curvature_equality_to_only_the_third_flux.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualParallelCorrectionReducesCurvatureEqualityToOnlyTheThirdFlux
