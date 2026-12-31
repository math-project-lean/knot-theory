import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalAllHighArgumentsHaveOneFaithfulPhysicalColorReadAtEveryTangentSlot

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
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private originalTensorReadout_bijective from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryWeakSolutionReadsTheActualFirstJetOfItsOwnConfiguration

universe u

theorem every_weak_solution_reads_the_actual_first_jet_of_its_own_configuration :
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
    ∀ x : S.Configuration,
      ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1) x →
      ∃ (u : Tensor 1) (du : Tensor 2) (H F : Form),
        Phys0 x u ∧
        CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
          g Dref.val ASDDomains.coefficientBasis u du ∧
        ASDClosedGraph.CurvatureRepresents E Aref H ∧
        ASDClosedGraph.WeakCurvatureIdentity E μ u du H F ∧
        (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0) ∧
        (∀ᵐ q ∂μ, val 2 du q = x.val i q) ∧
        ∀ a : Tensor 1, Phys0 x a → ∀ᵐ q ∂μ, u q = a q := by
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
  intro Tensor val hGeom m hm i Phys0 Form x hWeak
  obtain ⟨u, du, H, F, hu, hdu, hH, hF, hsd⟩ := hWeak
  -- Two physical representatives agree through the very same zeroth coordinate.
  have unique (a : Tensor 1) (ha : Phys0 x a) : ∀ᵐ q ∂μ, u q = a q := by
    let weighted := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      (V := ASDAdjoint.Fiber S.bundle) ASDDomains.coefficientBasis (p := 1) (fun _ => 1)
    have read (t : Tensor 1) (q : P) : weighted t q = val 1 t q :=
      coefficient_readout S.bundle S.adjoint g t q
    have hu' : weighted u =ᵐ[μ] (fun q => (1 : ℝ) • x.val 0 q) := hu
    have ha' : weighted a =ᵐ[μ] (fun q => (1 : ℝ) • x.val 0 q) := ha
    filter_upwards [hu'.trans ha'.symm] with q hq
    have he : val 1 u q = val 1 a q :=
      (read u q).symm.trans (hq.trans (read a q))
    exact (originalTensorReadout_bijective S.bundle S.adjoint g q 1).1 he
  refine ⟨u, du, H, F, hu, hdu, hH, hF, hsd, ?_, unique⟩
  -- Split the order before introducing the dependent Sobolev point. This keeps
  -- both slots in the original family with no change of representative.
  have slots (n : ℕ) (hn : 1 ≤ n)
      (z : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 n) :
      ∃ (a : Tensor 1) (da : Tensor 2),
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 n (fun _ => 1) z a ∧
        CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel g Dref.val
          ASDDomains.coefficientBasis a da ∧
        ∀ q : P, val 2 da q = z.val (⟨1, by omega⟩ : Fin (n + 1)) q := by
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨T, hSlots, _, hAll⟩ :=
        OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
          S hGeom 1 (k + 1) z
      let a : Tensor 1 := T.val 0
      let da : Tensor 2 := T.val ((0 : Fin (k + 1)).succ)
      have ha : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (k + 1)
          (fun _ => 1) z a := by
        simpa only [one_smul] using hAll (fun _ => 1)
      refine ⟨a, da, ha, T.property.2.1 (0 : Fin (k + 1)), ?_⟩
      intro q
      have hread : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
          ASDDomains.coefficientBasis (fun _ => 1) da q = val 2 da q :=
        coefficient_readout S.bundle S.adjoint g da q
      exact hread.symm.trans (hSlots ((0 : Fin (k + 1)).succ) q)
  obtain ⟨a, da, ha, hda, hread⟩ := slots (m - 1) (by omega) x
  have heq : ∀ᵐ q ∂μ, du q = da q :=
    OriginalASDNativeRankWeakDerivativeIsUniqueAlmostEverywhere.the_same_original_native_tensor_has_a_unique_weak_covariant_derivative_almost_everywhere
      S hGeom 1 u a du da (unique a ha) hdu hda
  filter_upwards [heq] with q hq
  have hval : val 2 du q = val 2 da q :=
    congrArg (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      (p := 2) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) hq
  exact hval.trans (hread q)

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
    ∀ x : S.Configuration,
      ASDClosedGraph.WeakASD E J S.atlas g μ S.reference Dref m (fun _ => 1) x →
      ∃ (u : Tensor 1) (du : Tensor 2) (H F : Form),
        Phys0 x u ∧
        CovariantWeakSobolev.WeakCovariantDerivative ASDAdjoint.AdjointModel
          g Dref.val ASDDomains.coefficientBasis u du ∧
        ASDClosedGraph.CurvatureRepresents E Aref H ∧
        ASDClosedGraph.WeakCurvatureIdentity E μ u du H F ∧
        (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0) ∧
        (∀ᵐ q ∂μ, val 2 du q = x.val i q) ∧
        ∀ a : Tensor 1, Phys0 x a → ∀ᵐ q ∂μ, u q = a q := every_weak_solution_reads_the_actual_first_jet_of_its_own_configuration.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryWeakSolutionReadsTheActualFirstJetOfItsOwnConfiguration
