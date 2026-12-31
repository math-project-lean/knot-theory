import KnotHolonomy.ProofExecution20261113.OriginalTheScalarPerturbationSuppliesBothChargeTestsOnTheSameParallelDirection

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
open private smooth_test_through from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings

universe u

/-- The two tests are chosen together, before comparing the two scalar slots. -/
private theorem smooth_pair_for_slot
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    ∀ (q : P) (v : Fin 2 → TangentSpace (𝓡 4) q),
      ∃ X Y : ASDConfiguration.VectorField (G := W),
        ASDConfiguration.SmoothVectorField X ∧ ASDConfiguration.SmoothVectorField Y ∧
        ![X q,Y q] = v := by
  intro P q v
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  obtain ⟨X, hX, hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  refine ⟨X, Y, hX, hY, ?_⟩
  rw [hXq, hYq]
  funext i
  fin_cases i <;> rfl

/-- Projecting onto a unit axis and replacing that axis preserves the scalar. -/
private theorem transfer_slot
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n j x : V) (a : ℝ) (hn : ‖n‖ = 1) (hx : x = a • n) :
    ((innerSL ℝ n).smulRight j) x = a • j := by
  change ⟪n, x⟫_ℝ • j = a • j
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

/-- Common scalar coefficient in the two cutoff formulas at an arbitrary slot. -/
private theorem same_cutoff_slot
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk)
    (E : FramedSU2Bundle.{u} disk W) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (n j : ASDAdjoint.CovariantTensor E 0)
      (D T : ASDClosedGraph.TwoForm E)
      (c : ASDConfiguration.VectorField (G := W) →
        ASDConfiguration.VectorField (G := W) → P → ℝ),
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, D q ![X q,Y q] = c X Y q • n q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, T q ![X q,Y q] = c X Y q • j q 0) →
    ∀ (q : P) (v : Fin 2 → Tan q), ∃ b : ℝ,
      D q v = b • n q 0 ∧ T q v = b • j q 0 := by
  intro P Tan n j D T c hD hT q v
  obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
  refine ⟨c X Y q, ?_, ?_⟩
  · rw [← hv]
    exact hD X Y hX hY q
  · rw [← hv]
    exact hT X Y hX hY q

/-- At a point with constant first jet, the product rule recovers the original form. -/
private theorem cutoff_recovers_background
    {K : Representative} {disk : ImmersedDisk K} (W : Completion.Geometry disk)
    (E : FramedSU2Bundle.{u} disk W) :
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    let Tan := TangentSpace (𝓡 4) (M := P)
    ∀ (j : ASDAdjoint.CovariantTensor E 0)
      (T Z : ASDClosedGraph.TwoForm E)
      (l : ∀ p : P, Tan p →L[ℝ] ℝ) (χ : P → ℝ)
      (d : ASDConfiguration.VectorField (G := W) →
        ASDConfiguration.VectorField (G := W) → P → ℝ),
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, T q ![X q,Y q] =
        (χ q * d X Y q +
          (mvfderiv (𝓡 4) χ q (X q) * l q (Y q) -
           mvfderiv (𝓡 4) χ q (Y q) * l q (X q))) • j q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = d X Y q • j q 0) →
    ∀ q : P, χ q = 1 → mvfderiv (𝓡 4) χ q = 0 → T q = Z q := by
  intro P Tan j T Z l χ d hT hZ q hOne hZero
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨X, Y, hX, hY, hv⟩ := smooth_pair_for_slot W q v
  rw [← hv, hT X Y hX hY q, hZ X Y hX hY q]
  rw [hOne, hZero]
  simp

theorem the_same_compact_scalar_test_supplies_both_genuine_curvature_pairings :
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
    ∀ (A A₀ : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F C Z : Two)
      (l : ∀ p : P, Tan p →L[ℝ] ℝ) (v₁ v₂ : ASDAdjoint.CovariantTensor E 1)
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    par n A → par j A₀ → nonscalar n → nonscalar j →
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ASDClosedGraph.CurvatureRepresents E A₀.val.val C →
    good l n v₁ → good l j v₂ →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    (∀ q (v : Fin 2 → Tan q), ∃ a : ℝ, F q v = a • n q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    (∀ q, C q ≠ G q → χ q = 1 ∧ mvfderiv (𝓡 4) χ q = 0) →
    ∃ D T : Two,
      (∀ q (v : Fin 2 → Tan q), ∃ a b : ℝ,
        F q v = a • n q 0 ∧ G q v = a • j q 0 ∧
        D q v = b • n q 0 ∧ T q v = b • j q 0) ∧
      (∀ q, C q = G q ∨ T q = Z q) ∧
      let b := fun (A B : Two) (q : P) =>
        ⟪read A q, read B q⟫_ℝ - 2 * ⟪read (plus A) q, read (plus B) q⟫_ℝ
      Integrable (b F D) μ ∧ (∫ q, b F D q ∂μ) = 0 ∧
      Integrable (b C T) μ ∧ (∫ q, b C T q ∂μ) = 0 := by
  intro K disk ν omega S hν hGeom W P μ E g ad Tan Two read plus par nonscalar dw good
    A A₀ n j F C Z l v₁ v₂ χ hχ hK hn hj hnNS hjNS hunit hF hC hnGood hjGood G hline hZ hsupport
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
  -- Obtain the two signed integral identities on the very same compact test.
  obtain ⟨_, _, _, _, _, _, testN⟩ :=
    @the_scalar_perturbation_supplies_both_charge_tests_on_the_same_parallel_direction
      K disk ν omega S hν hGeom A n hn l v₁ hnGood.1 hnGood.2.1 hnGood.2.2 F hF hnNS
  obtain ⟨D, hD, hbD, _⟩ := testN χ hχ hK
  obtain ⟨_, _, _, _, _, _, testJ⟩ :=
    @the_scalar_perturbation_supplies_both_charge_tests_on_the_same_parallel_direction
      K disk ν omega S hν hGeom A₀ j hj l v₂ hjGood.1 hjGood.2.1 hjGood.2.2 C hC hjNS
  obtain ⟨T, hT, hbT, _⟩ := testJ χ hχ hK
  let c := fun (X Y : ASDConfiguration.VectorField (G := W)) (q : P) =>
    χ q * dw l X Y q +
      (mvfderiv (𝓡 4) χ q (X q) * l q (Y q) -
       mvfderiv (𝓡 4) χ q (Y q) * l q (X q))
  have hcommon := same_cutoff_slot W E n j D T c hD hT
  have hbackground := cutoff_recovers_background W E j T Z l χ (dw l) hT hZ
  refine ⟨D, T, ?_, ?_, ?_⟩
  · intro q v
    obtain ⟨a, ha⟩ := hline q v
    obtain ⟨b, hb, hb'⟩ := hcommon q v
    refine ⟨a, b, ha, ?_, hb, hb'⟩
    exact transfer_slot (n q 0) (j q 0) (F q v) a (hunit q).1 ha
  · intro q
    by_cases heq : C q = G q
    · exact Or.inl heq
    · obtain ⟨hOne, hZero⟩ := hsupport q heq
      exact Or.inr (hbackground q hOne hZero)
  · intro b
    exact ⟨hbD.1, hbD.2, hbT.1, hbT.2⟩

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
    ∀ (A A₀ : ASDConfiguration.SmoothSU2Connection E)
      (n j : ASDAdjoint.CovariantTensor E 0) (F C Z : Two)
      (l : ∀ p : P, Tan p →L[ℝ] ℝ) (v₁ v₂ : ASDAdjoint.CovariantTensor E 1)
      (χ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    par n A → par j A₀ → nonscalar n → nonscalar j →
    (∀ q, ‖n q 0‖ = 1 ∧ ‖j q 0‖ = 1) →
    ASDClosedGraph.CurvatureRepresents E A.val.val F →
    ASDClosedGraph.CurvatureRepresents E A₀.val.val C →
    good l n v₁ → good l j v₂ →
    let G : Two := fun q =>
      ((innerSL ℝ (n q 0)).smulRight (j q 0)).compContinuousAlternatingMap (F q)
    (∀ q (v : Fin 2 → Tan q), ∃ a : ℝ, F q v = a • n q 0) →
    (∀ X Y : ASDConfiguration.VectorField (G := W),
      ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
      ∀ q : P, Z q ![X q,Y q] = dw l X Y q • j q 0) →
    (∀ q, C q ≠ G q → χ q = 1 ∧ mvfderiv (𝓡 4) χ q = 0) →
    ∃ D T : Two,
      (∀ q (v : Fin 2 → Tan q), ∃ a b : ℝ,
        F q v = a • n q 0 ∧ G q v = a • j q 0 ∧
        D q v = b • n q 0 ∧ T q v = b • j q 0) ∧
      (∀ q, C q = G q ∨ T q = Z q) ∧
      let b := fun (A B : Two) (q : P) =>
        ⟪read A q, read B q⟫_ℝ - 2 * ⟪read (plus A) q, read (plus B) q⟫_ℝ
      Integrable (b F D) μ ∧ (∫ q, b F D q ∂μ) = 0 ∧
      Integrable (b C T) μ ∧ (∫ q, b C T q ∂μ) = 0 := the_same_compact_scalar_test_supplies_both_genuine_curvature_pairings.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCompactScalarTestSuppliesBothGenuineCurvaturePairings
