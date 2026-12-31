import KnotHolonomy.ProofExecution20261113.OriginalTheOneLowSolutionAndItsSameTargetLiftEveryPhysicalOrder
import KnotHolonomy.ProofExecution20261113.OriginalTheThirdTestAndEqualChargeForceEqualityOnOneActualAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheCompactPhysicalBracketGivesBothActualAlternatingForms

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
open KnotHolonomy.Dots.Development.GaugeGeometry
open Pro002V004.OriginalActualCutoffLocalSlot
open OriginalASDSelectedSourceUsesItsActualFrames
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise

open OriginalEqualityOnAnyOpenSetDeterminesEveryUnweightedSlotAndAllFourActualOperatorReads
open private coefficient_readout from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private originalTensorReadout_bijective from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

namespace KnotHolonomy.ProofExecution20261113.OriginalAllHighArgumentsHaveOneFaithfulPhysicalColorReadAtEveryTangentSlot

universe u


private theorem one_input_ext {V : Type*} {W : Type*}
    [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => V) W)
    (h : ∀ v, A ![v] = B ![v]) : A = B := by
  apply ContinuousMultilinearMap.ext
  intro s
  have hs : s = ![s 0] := by
    funext i
    fin_cases i
    rfl
  rw [hs]
  exact h (s 0)

theorem all_high_arguments_have_one_faithful_physical_color_read_at_every_tangent_slot :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      S.GeometryConditions →
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let m := S.order
      ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
        (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
          ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m),
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← hX]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2,
      ∃ (Rep : X → Tensor)
        (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
        (∀ x, PhysOne x (Rep x)) ∧
        (∀ x q v, readX x q v = color q (Rep x q ![v])) ∧
        (∀ x D, PhysOne x D ↔ (∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v]))) ∧
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) ∧
        (∀ x y, ∀ᵐ q ∂μ, ∀ v, readX (x + y) q v = readX x q v + readX y q v) ∧
        (∀ c : ℝ, ∀ x, ∀ᵐ q ∂μ, ∀ v, readX (c • x) q v = c • readX x q v) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g hGeom
  let ad := ASDAdjoint.AdjointModel
  let _ : MeasurableSpace P := borel P
  intro μ m X hX Tensor enc PhysOne color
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
  let R := fun q : P => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 1) ad g q ASDDomains.coefficientBasis
  have bij (q : P) : Function.Bijective (R q) :=
    originalTensorReadout_bijective S.bundle S.adjoint g q 1
  let Rep : X → Tensor := fun x q => Classical.choose ((bij q).2 (x.val 0 q))
  have coord (x : X) (q : P) : R q (Rep x q) = x.val 0 q :=
    Classical.choose_spec ((bij q).2 (x.val 0 q))
  let readX := fun (x : X) (q : P) (v : TangentSpace (𝓡 4) q) =>
    color q (Rep x q ![v])
  let weighted := CovariantWeakSobolev.weightedTensor ad g
    (V := ASDAdjoint.Fiber S.bundle) ASDDomains.coefficientBasis (p := 1) (fun _ => 1)
  have hweighted (D : Tensor) (q : P) : weighted D q = R q (D q) :=
    coefficient_readout S.bundle S.adjoint g D q
  have realization (x : X) (D : Tensor) :
      PhysOne x D ↔ ∀ᵐ q ∂μ, Rep x q = D q := by
    change ((fun q => weighted D q) =ᵐ[μ] (fun q => (1 : ℝ) • x.val 0 q)) ↔ _
    constructor
    · intro h
      filter_upwards [h] with q hq
      change weighted D q = (1 : ℝ) • x.val 0 q at hq
      rw [hweighted, one_smul] at hq
      exact (bij q).1 ((coord x q).trans hq.symm)
    · intro h
      filter_upwards [h] with q hq
      change weighted D q = (1 : ℝ) • x.val 0 q
      rw [hweighted, one_smul, ← hq, coord]
  have slots (x : X) (D : Tensor) :
      PhysOne x D ↔ ∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v]) := by
    rw [realization]
    constructor
    · intro h
      filter_upwards [h] with q hq
      intro v
      change color q (Rep x q ![v]) = color q (D q ![v])
      rw [hq]
    · intro h
      filter_upwards [h] with q hq
      apply one_input_ext
      intro v
      exact (color q).injective (hq v)
  have represented (x : X) : PhysOne x (Rep x) :=
    (realization x (Rep x)).2 (Eventually.of_forall fun _ => rfl)
  refine ⟨Rep, readX, represented, fun _ _ _ => rfl, slots, ?_, ?_, ?_⟩
  · intro x y h
    have hrep : ∀ᵐ q ∂μ, Rep x q = Rep y q :=
      (realization x (Rep y)).1 ((slots x (Rep y)).2 h)
    have hzero : ∀ᵐ q ∂μ.restrict Set.univ, (enc x).val 0 q = (enc y).val 0 q := by
      rw [Measure.restrict_univ]
      filter_upwards [hrep] with q hq
      exact (coord x q).symm.trans ((congrArg (R q) hq).trans (coord y q))
    have hall :=
      (the_open_physical_value_in_its_four_true_metric_directions_determines_every_native_jet_on_that_same_set
        S hGeom Set.univ isOpen_univ).1 1 m (enc x) (enc y) hzero
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    change x.val i = y.val i
    apply Lp.ext
    have hi : ∀ᵐ q ∂μ.restrict Set.univ, x.val i q = y.val i q := hall i
    rw [Measure.restrict_univ] at hi
    exact hi
  · intro x y
    filter_upwards [Lp.coeFn_add (x.val 0) (y.val 0)] with q hq
    have add : Rep (x + y) q = Rep x q + Rep y q := by
      apply (bij q).1
      rw [coord, map_add, coord, coord]
      exact hq
    intro v
    change color q (Rep (x + y) q ![v]) = color q (Rep x q ![v]) + color q (Rep y q ![v])
    rw [add]
    exact map_add (color q) (Rep x q ![v]) (Rep y q ![v])
  · intro c x
    filter_upwards [Lp.coeFn_smul c (x.val 0)] with q hq
    have scale : Rep (c • x) q = c • Rep x q := by
      apply (bij q).1
      rw [coord, map_smul, coord]
      exact hq
    intro v
    change color q (Rep (c • x) q ![v]) = c • color q (Rep x q ![v])
    rw [scale]
    exact (color q).map_smul c (Rep x q ![v])

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      S.GeometryConditions →
      letI : MeasurableSpace P := borel P
      let μ := S.measure
      let m := S.order
      ∀ (X : Submodule ℝ (ASDLinearization.SourceSpace μ m))
        (hX : (X : Set (ASDLinearization.SourceSpace μ m)) =
          ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m),
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 1
      let enc := fun x : X =>
        (⟨x.val, by
          rw [← hX]
          exact x.property⟩ : ASDDomains.Sobolev S.bundle S.adjoint S.atlas g μ
            S.reference.val.val S.nativeAdjoint 1 m)
      let PhysOne := fun (x : X) (U : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas g μ
          S.reference.val.val S.nativeAdjoint 1 m (fun _ => 1) (enc x) U
      ∀ color : ∀ q : P, ASDAdjoint.Fiber S.bundle q ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2,
      ∃ (Rep : X → Tensor)
        (readX : X → ∀ q : P, TangentSpace (𝓡 4) q → SU2HilbertTrace.HilbertSU2),
        (∀ x, PhysOne x (Rep x)) ∧
        (∀ x q v, readX x q v = color q (Rep x q ![v])) ∧
        (∀ x D, PhysOne x D ↔ (∀ᵐ q ∂μ, ∀ v, readX x q v = color q (D q ![v]))) ∧
        (∀ x y, (∀ᵐ q ∂μ, ∀ v, readX x q v = readX y q v) → x = y) ∧
        (∀ x y, ∀ᵐ q ∂μ, ∀ v, readX (x + y) q v = readX x q v + readX y q v) ∧
        (∀ c : ℝ, ∀ x, ∀ᵐ q ∂μ, ∀ v, readX (c • x) q v = c • readX x q v) := all_high_arguments_have_one_faithful_physical_color_read_at_every_tangent_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAllHighArgumentsHaveOneFaithfulPhysicalColorReadAtEveryTangentSlot
