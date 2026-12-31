import KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesBothSlotsOfTheActualFirstVariation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric.PhysicalTangent
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesBothSlotsOfTheActualFirstVariation

namespace KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesTheTwoUnprojectedRowsBeforeHodge

universe u

theorem one_parallel_gauge_carries_the_two_unprojected_rows_before_hodge :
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
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E),
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    ∀ u : S.Gauge, inter u a.val a.val →
    let γ := u.val.1.map
    ∀ v t : ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m,
    (∀ (q : P) (d : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
        γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s)) →
    let V := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ
    ∀ (r r' : ASDAdjoint.CovariantTensor E 0) (F F' : ASDClosedGraph.TwoForm E),
    (ASDLinearization.ExteriorDerivativeRepresents E S.adjoint g μ Aref Dref b (V v) F ∧
      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (r q (fun i => Fin.elim0 i)) s =
          ASDLinearization.negativeCodifferentialAction E S.adjoint g Aref Dref b (V v) q s)) →
    (ASDLinearization.ExteriorDerivativeRepresents E S.adjoint g μ Aref Dref b (V t) F' ∧
      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (r' q (fun i => Fin.elim0 i)) s =
          ASDLinearization.negativeCodifferentialAction E S.adjoint g Aref Dref b (V t) q s)) →
    ∀ᵐ q ∂μ,
      (∀ s : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r' q 0) (γ q s) =
        γ q (ASDAdjoint.AdjointFiber.toEnd _ (r q 0) s)) ∧
      ∀ (X Y : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (F' q ![X,Y]) (γ q s) =
          γ q (ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref Tan hWeight a U b hrep hA inter
    u hu γ v t hγ V r r' F F' hv ht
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
  have carry (q : P) (X Y : Tan q) (s : E.Fiber q) :
      ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V t) q X Y (γ q s) =
        γ q (ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V v) q X Y s) :=
    one_parallel_gauge_carries_both_slots_of_the_actual_first_variation
      S hGeom hWeight a U b hrep hA u hu v t hγ q X Y s
  obtain ⟨hF, hr⟩ := hv
  obtain ⟨hF', hr'⟩ := ht
  unfold ASDLinearization.ExteriorDerivativeRepresents at hF hF'
  filter_upwards [hr,hr',hF,hF'] with q h₀ h₀' h₂ h₂'
  constructor
  · intro s
    rw [show (0 : Fin 0 → Tan q) = (fun i => Fin.elim0 i) from Subsingleton.elim _ _]
    refine (h₀' (γ q s)).trans ?_
    refine Eq.trans ?_ (congrArg (γ q) (h₀ s).symm)
    let e : E.Fiber q →L[ℝ] E.Fiber q := (γ q).toContinuousLinearMap.restrictScalars ℝ
    let d := CovariantSobolev.tangentFrame (n := 4) q
    let c := (CovariantSobolev.metricGram g q)⁻¹
    change (∑ i : Fin 4, ∑ j : Fin 4, c i j •
      ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V t) q (d i) (d j) (γ q s)) =
        e (∑ i : Fin 4, ∑ j : Fin 4, c i j •
          ASDLinearization.covariantAction E S.adjoint g Aref Dref b (V v) q (d i) (d j) s)
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (fun x : E.Fiber q => c i j • x) (carry q (d i) (d j) s)
  · intro X Y s
    refine (h₂' X Y (γ q s)).trans ?_
    refine Eq.trans ?_ (congrArg (γ q) (h₂ X Y s).symm)
    rw [carry q X Y s, carry q Y X s, map_sub]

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
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (a : S.Solution) (U : ASDConfiguration.SmoothSU2Connection E),
    ∀ b : ASDAdjoint.CovariantTensor E 1,
    ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m a.val b →
    U.val.val = ASDAdjoint.addToConnection E Aref.val.val b →
    let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ m S.adjoint Aref Dref S.nativeEnd (fun _ => 1)
    ∀ u : S.Gauge, inter u a.val a.val →
    let γ := u.val.1.map
    ∀ v t : ASDLinearization.InputCore E S.adjoint S.atlas g μ Aref Dref m,
    (∀ (q : P) (d : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (t.val.val q ![d]) (γ q s) =
        γ q (ASDAdjoint.AdjointFiber.toEnd _ (v.val.val q ![d]) s)) →
    let V := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ
    ∀ (r r' : ASDAdjoint.CovariantTensor E 0) (F F' : ASDClosedGraph.TwoForm E),
    (ASDLinearization.ExteriorDerivativeRepresents E S.adjoint g μ Aref Dref b (V v) F ∧
      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (r q (fun i => Fin.elim0 i)) s =
          ASDLinearization.negativeCodifferentialAction E S.adjoint g Aref Dref b (V v) q s)) →
    (ASDLinearization.ExteriorDerivativeRepresents E S.adjoint g μ Aref Dref b (V t) F' ∧
      (∀ᵐ q ∂μ, ∀ s : E.Fiber q,
        ASDAdjoint.AdjointFiber.toEnd _ (r' q (fun i => Fin.elim0 i)) s =
          ASDLinearization.negativeCodifferentialAction E S.adjoint g Aref Dref b (V t) q s)) →
    ∀ᵐ q ∂μ,
      (∀ s : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r' q 0) (γ q s) =
        γ q (ASDAdjoint.AdjointFiber.toEnd _ (r q 0) s)) ∧
      ∀ (X Y : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (F' q ![X,Y]) (γ q s) =
          γ q (ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s) := one_parallel_gauge_carries_the_two_unprojected_rows_before_hodge.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneParallelGaugeCarriesTheTwoUnprojectedRowsBeforeHodge
