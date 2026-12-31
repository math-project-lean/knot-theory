import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002LowRealizations

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings

open private first_connection from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows

universe u

private theorem pair_slots {X : Type*} (w : Fin 2 → X) :
    w = ![w 0, w 1] := by
  funext i
  fin_cases i <;> rfl

/-- The original scalar trace contracts in the metric frame with a minus
sign. Both summands acquire this sign before any coordinate readout. -/
private theorem split_trace
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    let Tensor := ASDAdjoint.CovariantTensor S.bundle
    let Tr := originalScalarMetricTrace S.bundle S.metricData.metric
    ∀ (T c U : Tensor 2) (q : P) (r : ℝ),
      U q = T q + r • c q →
      Tr U q = Tr T q + r • Tr c q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P Tensor Tr T c U q r h
  let e := CovariantSobolev.metricFrame S.metricData.metric q
  have diag (i : Fin 4) :
      U q ![e i,e i] = T q ![e i,e i] + r • c q ![e i,e i] := by
    rw [h]
    rfl
  have sum_diag :
      (∑ i : Fin 4, U q ![e i,e i]) =
      (∑ i : Fin 4, T q ![e i,e i]) + r • ∑ i : Fin 4, c q ![e i,e i] := by
    simp only [diag, Finset.sum_add_distrib, Finset.smul_sum]
  apply ContinuousMultilinearMap.ext
  intro w
  change -(∑ i : Fin 4, U q ![e i,e i]) =
    -(∑ i : Fin 4, T q ![e i,e i]) + r • -(∑ i : Fin 4, c q ![e i,e i])
  rw [sum_diag, smul_neg, neg_add]

/-- Pass the normalized identity through the original coefficient map.
The weight on the final jet is one since the reciprocal is already in W. -/
private theorem read_normalized_trace
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    let Tensor := ASDAdjoint.CovariantTensor S.bundle
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    ∀ (φ : P → ℝ) (X Y Z : Tensor 0) (q : P),
      φ q ≠ 0 →
      Z q = X q + φ q • Y q →
      (φ q)⁻¹ • originalZeroRead S 0 (-X) q + originalZeroRead S 0 (-Y) q =
        -CovariantSobolev.weightedJet ad g S.nativeAdjoint.val ASDDomains.coefficientBasis
          (fun _ => 1) (fun z => (φ z)⁻¹ • Z z) 0 q := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P Tensor ad g φ X Y Z q hφ hZ
  let L := CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber S.bundle) (p := 0) ad g q ASDDomains.coefficientBasis
  let W : Tensor 0 := fun z => (φ z)⁻¹ • Z z
  have normalized : W q = (φ q)⁻¹ • X q + Y q := by
    change (φ q)⁻¹ • Z q = _
    rw [hZ]
    apply ContinuousMultilinearMap.ext
    intro w
    change (φ q)⁻¹ • (X q w + φ q • Y q w) = (φ q)⁻¹ • X q w + Y q w
    exact (smul_add (φ q)⁻¹ (X q w) (φ q • Y q w)).trans
      (congrArg (fun t => (φ q)⁻¹ • X q w + t) (inv_smul_smul₀ hφ (Y q w)))
  have hread :
      L (W q) = CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) W 0 q :=
    originalZeroRead_eq_zero_weightedJet S 0 W q
  change (φ q)⁻¹ • L (-(X q)) + L (-(Y q)) =
    -CovariantSobolev.weightedJet ad g S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) W 0 q
  rw [← hread, normalized, map_add, map_smul, map_neg, map_neg, smul_neg, neg_add]

/-- The full ordered pair is needed for the exterior row. The weight enters
the second commutator argument, while the derivative of the weighted field
is retained intact in the reference jet. -/
private theorem connection_split :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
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
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let ad := ASDAdjoint.AdjointModel
  ∀ (φ : P → ℝ),
  ∀ (a b : Tensor 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
  let v : Tensor 1 := fun q => φ q • b q
  ∀ (hv : CovariantSobolev.SmoothTensor ad v) (T c : Tensor 2),
    (∀ q w, T q w = CovariantSobolev.jetAt ad g Dref.val v 1 q w) →
    (∀ (q : P) (x y : TangentSpace (𝓡 4) q),
      c q ![x,y] = originalAdjointCommutator (E.Fiber q) (a q ![x]) (b q ![y])) →
    let DA1 := AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv
    ∀ q : P, DA1 q = T q + φ q • c q := by
  intro K d ν omega S G P E J g A D
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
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
  intro Aref Dref Tensor ad φ a b DA v hv T c hT hc DA1
  let R := AdjointFirstCovariantTensor.firstTensor E J g Dref.val v hv
  have href (q : P) (w : Fin 2 → TangentSpace (𝓡 4) q) :
      R q w = T q w := by
    have hjet : R q w = CovariantSobolev.jetAt ad g Dref.val v 1 q w :=
      congrFun (AdjointFirstCovariantTensor.firstTensor_full_value
        E J g Dref.val v hv q) w
    exact hjet.trans (hT q w).symm
  have hbracket (q : P) (x y : TangentSpace (𝓡 4) q) :
      originalAdjointCommutator (E.Fiber q) (a q ![x]) (v q ![y]) =
        φ q • c q ![x,y] := by
    rw [hc q x y]
    let B := originalAdjointCommutatorFamily (E.Fiber q) (a q ![x])
    change B (φ q • b q ![y]) = φ q • B (b q ![y])
    exact B.map_smul (φ q) (b q ![y])
  have hpair (q : P) (x y : TangentSpace (𝓡 4) q) :
      DA1 q ![x,y] = T q ![x,y] + φ q • c q ![x,y] := by
    let w : Fin 2 → TangentSpace (𝓡 4) q := ![x,y]
    have hleft : (fun _ : Fin 1 => w 0) = ![x] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have hright : (fun i : Fin 1 => w i.succ) = ![y] := by
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    have hconn := first_connection S a DA v hv q w
    change DA1 q w = R q w +
      originalAdjointCommutator (E.Fiber q) (a q (fun _ => w 0))
        (v q (fun i : Fin 1 => w i.succ)) at hconn
    rw [hleft, hright, href q w, hbracket q x y] at hconn
    exact hconn
  have hfull (q : P) : DA1 q = T q + φ q • c q := by
    apply ContinuousMultilinearMap.ext
    intro w
    change DA1 q w = T q w + φ q • c q w
    rw [pair_slots w]
    exact hpair q (w 0) (w 1)
  exact hfull

/-- Keep the full tensor identity together with its signed scalar consequence
so that both rows can use the identical connection and jet witnesses. -/
theorem the_actual_gauge_trace_is_the_negative_sum_of_the_two_normalized_rows :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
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
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let ad := ASDAdjoint.AdjointModel
  let φ := S.weight
  (∀ q : P, 0 < φ q) →
  ∀ (a b : Tensor 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
  let v : Tensor 1 := fun q => φ q • b q
  ∀ (hv : CovariantSobolev.SmoothTensor ad v) (T c : Tensor 2),
    (∀ q w, T q w = CovariantSobolev.jetAt ad g Dref.val v 1 q w) →
    (∀ (q : P) (x y : TangentSpace (𝓡 4) q),
      c q ![x,y] = originalAdjointCommutator (E.Fiber q) (a q ![x]) (b q ![y])) →
    let DA1 := AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv
    let val (p : ℕ) (U : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (U q)
    let Tr := originalScalarMetricTrace E g
    (∀ q : P, DA1 q = T q + φ q • c q) ∧
    (∀ q : P, (φ q)⁻¹ • val 0 (-Tr T) q + val 0 (-Tr c) q =
      -CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun z => (φ z)⁻¹ • Tr DA1 z) 0 q) := by
  intro K d ν omega S G P E J g A D μ
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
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
  intro Aref Dref Tensor ad φ hφ a b DA v hv T c hT hc DA1 val Tr
  have hfull : ∀ q : P, DA1 q = T q + φ q • c q :=
    connection_split S φ a b DA hv T c hT hc
  refine ⟨hfull, ?_⟩
  intro q
  have htrace : Tr DA1 q = Tr T q + φ q • Tr c q :=
    split_trace S T c DA1 q (φ q) (hfull q)
  exact read_normalized_trace S φ (Tr T) (Tr c) (Tr DA1) q (hφ q).ne' htrace

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let A := S.reference
  let D := S.nativeAdjoint
  let μ := S.measure
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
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
  let Aref := A.val.val
  let Dref := D
  let Tensor := ASDAdjoint.CovariantTensor E
  let ad := ASDAdjoint.AdjointModel
  let φ := S.weight
  (∀ q : P, 0 < φ q) →
  ∀ (a b : Tensor 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a)),
  let v : Tensor 1 := fun q => φ q • b q
  ∀ (hv : CovariantSobolev.SmoothTensor ad v) (T c : Tensor 2),
    (∀ q w, T q w = CovariantSobolev.jetAt ad g Dref.val v 1 q w) →
    (∀ (q : P) (x y : TangentSpace (𝓡 4) q),
      c q ![x,y] = originalAdjointCommutator (E.Fiber q) (a q ![x]) (b q ![y])) →
    let DA1 := AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv
    let val (p : ℕ) (U : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (U q)
    let Tr := originalScalarMetricTrace E g
    (∀ q : P, DA1 q = T q + φ q • c q) ∧
    (∀ q : P, (φ q)⁻¹ • val 0 (-Tr T) q + val 0 (-Tr c) q =
      -CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun z => (φ z)⁻¹ • Tr DA1 z) 0 q) := the_actual_gauge_trace_is_the_negative_sum_of_the_two_normalized_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows
