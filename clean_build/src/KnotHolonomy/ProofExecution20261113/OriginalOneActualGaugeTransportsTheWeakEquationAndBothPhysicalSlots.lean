import KnotHolonomy.ProofExecution20261113.OriginalEveryWeakSolutionReadsTheActualFirstJetOfItsOwnConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGraphCarriesItsOriginalWeakEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureTransformsUnderItsActualGauge

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNormalizedRowNorm
open scoped Topology ContDiff Manifold BigOperators Classical
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
set_option synthInstance.maxHeartbeats 900000
open OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualGaugeTransportsTheWeakEquationAndBothPhysicalSlots

universe u

theorem one_actual_gauge_transports_the_weak_equation_and_both_physical_slots :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    let Tensor := ASDAdjoint.CovariantTensor E;
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        g q ASDDomains.coefficientBasis (T q);
    S.GeometryConditions →
    let m := S.order;
    ∀ hm : 4 ≤ m,
    let i : Fin (m - 1 + 1) := ⟨1, by omega⟩;
    let Phys0 := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
      (fun _ => 1);
    let Form := ASDClosedGraph.TwoForm E;
    let Good := fun x : S.Configuration =>
      ∃ (u : Tensor 1) (du : Tensor 2) (H F : Form),
        Phys0 x u ∧
        CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
          g Dref.val ASDDomains.coefficientBasis u du ∧
        ASDClosedGraph.CurvatureRepresents E Aref H ∧
        ASDClosedGraph.WeakCurvatureIdentity E μ u du H F ∧
        (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0) ∧
        (∀ᵐ q ∂μ, val 2 du q = x.val i q) ∧
        ∀ a : Tensor 1, Phys0 x a → ∀ᵐ q ∂μ, u q = a q;
    ∀ a₀ : S.Solution, Good a₀.val ∧
      ∀ (s : S.Solution) (y : S.Configuration), S.Equivalent s.val y → Good y := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : MeasurableSpace P := borel P
  intro E J g μ Aref Dref
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro Tensor val hGeom m hm i Phys0 Form Good a₀
  have graph (s : S.Solution) :
      ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1) s.val :=
    OriginalASDNativeGraphCarriesItsOriginalWeakEquation.the_same_original_native_graph_solution_satisfies_its_weak_equation
      S hGeom s
  have read (x : S.Configuration)
      (hx : ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1) x) :
      Good x :=
    OriginalEveryWeakSolutionReadsTheActualFirstJetOfItsOwnConfiguration.every_weak_solution_reads_the_actual_first_jet_of_its_own_configuration
      S hGeom hm x hx
  refine ⟨read a₀.val (graph a₀), ?_⟩
  intro s y hsy
  obtain ⟨_, hGauge⟩ :=
    OriginalASDWeakCurvatureTransformsUnderItsActualGauge.the_same_original_weak_curvatures_and_equations_transform_under_the_gauge_witness
      S hGeom s.val y hsy
  exact read y (hGauge.2.2.2.mp (graph s))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    let Tensor := ASDAdjoint.CovariantTensor E;
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        g q ASDDomains.coefficientBasis (T q);
    S.GeometryConditions →
    let m := S.order;
    ∀ hm : 4 ≤ m,
    let i : Fin (m - 1 + 1) := ⟨1, by omega⟩;
    let Phys0 := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m - 1)
      (fun _ => 1);
    let Form := ASDClosedGraph.TwoForm E;
    let Good := fun x : S.Configuration =>
      ∃ (u : Tensor 1) (du : Tensor 2) (H F : Form),
        Phys0 x u ∧
        CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
          g Dref.val ASDDomains.coefficientBasis u du ∧
        ASDClosedGraph.CurvatureRepresents E Aref H ∧
        ASDClosedGraph.WeakCurvatureIdentity E μ u du H F ∧
        (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0) ∧
        (∀ᵐ q ∂μ, val 2 du q = x.val i q) ∧
        ∀ a : Tensor 1, Phys0 x a → ∀ᵐ q ∂μ, u q = a q;
    ∀ a₀ : S.Solution, Good a₀.val ∧
      ∀ (s : S.Solution) (y : S.Configuration), S.Equivalent s.val y → Good y := one_actual_gauge_transports_the_weak_equation_and_both_physical_slots.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualGaugeTransportsTheWeakEquationAndBothPhysicalSlots
