import KnotHolonomy.ProofExecution20261113.OriginalTheExteriorZeroRowIsTheProjectionOfTheFirstWeightedJet
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualConnectionAlsoSeparatesTheExteriorBracket

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 120000000

open private preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open OriginalTheExteriorZeroRowIsTheProjectionOfTheFirstWeightedJet

namespace KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstPhysicalIncrementAndTwoCommutatorsRemainInTheExteriorEquation

universe u

/-- The sum in the ambient L² space is read on a common conull set. -/
private theorem readSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a b d : Lp (NativeCoordinate 2) 2 μ) :
    ∀ᵐ q ∂μ, (a + b + (1 / 2 : ℝ) • d) q =
      a q + b q + (1 / 2 : ℝ) • d q := by
  filter_upwards [Lp.coeFn_add (a + b) ((1 / 2 : ℝ) • d),
    Lp.coeFn_add a b, Lp.coeFn_smul (1 / 2 : ℝ) d] with q hsum hab hd
  exact hsum.trans (congrArg₂ (fun u v : NativeCoordinate 2 => u + v) hab hd)

/-- Clearing a strictly positive scalar preserves the exact zero equation. -/
private theorem scaledZero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : Lp (NativeCoordinate 2) 2 μ) (φ : Ω → ℝ) (hpos : ∀ q, 0 < φ q)
    (f : Ω → NativeCoordinate 2) (h : ∀ᵐ q ∂μ, φ q • r q = f q) :
    r = 0 ↔ ∀ᵐ q ∂μ, f q = 0 := by
  have hz : ∀ᵐ q ∂μ, (0 : Lp (NativeCoordinate 2) 2 μ) q = 0 := Lp.coeFn_zero (NativeCoordinate 2) 2 μ
  constructor
  · intro hr
    filter_upwards [h, hz] with q hq hzq
    rw [← hq, hr, hzq, smul_zero]
  · intro hf
    apply Lp.ext
    filter_upwards [h, hz, hf] with q hq hzq hfq
    change r q = (0 : Lp (NativeCoordinate 2) 2 μ) q
    rw [hzq, ← inv_smul_smul₀ (hpos q).ne' (r q), hq, hfq, smul_zero]

theorem only_the_first_physical_increment_and_two_commutators_remain_in_the_exterior_equation :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    let m := S.order;
    ∀ hm : 4 ≤ m,
    let φ := S.weight;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m φ 0} →
    ∀ M : X 1 m →L[ℝ] X 1 m,
      (∀ x, (fun q => (M x).val 0 q) =ᵐ[S.measure] fun q => φ q • (x.val 0 q)) →
    let i : Fin (m+1) := ⟨1, by omega⟩;
    let L := fun (q : P) (t : NativeCoordinate 2) =>
      (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
    ∀ β x y : X 1 m,
    ∀ C : X 1 m → X 1 m → ASDLinearization.TargetSpace S.measure (m+1),
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    ∀ c d : Tensor 2,
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    (∀ᵐ q ∂S.measure,
      (show NativeCoordinate 2 from (WithLp.ofLp (C β x)).2 0 q) = val 2 (sd c) q ∧
      (show NativeCoordinate 2 from (WithLp.ofLp (C y x)).2 0 q) = val 2 (sd d) q) →
    let R (z : X 1 m) : Lp (NativeCoordinate 2) 2 S.measure :=
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (Pm z).val).2 (0 : Fin ((m-1)+1))) +
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C β z)).2 (0 : Fin (((m+1)-1)+1))) +
      (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C y z)).2 (0 : Fin (((m+1)-1)+1)));
    R x = 0 ↔ ∀ᵐ q ∂S.measure,
      L q ((show NativeCoordinate 2 from (M x).val i q) + φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 := by
  intro K disk ν omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    m hm φ hφ hpos X Y Pm hPm hdense M hM i L
    β x y C Tensor c d val sd hC R
  have hfirst := the_exterior_zero_row_is_the_projection_of_the_first_weighted_jet
    S hGeom isR hRegular endRegion hOpen hEndRegion TY hTY IY targetFrame hTarget
    hm hφ hpos Y Pm hPm hdense M hM x
  have hsum : ∀ᵐ q ∂S.measure, R x q =
      (show NativeCoordinate 2 from (WithLp.ofLp (Pm x).val).2 0 q) + (show NativeCoordinate 2 from (WithLp.ofLp (C β x)).2 0 q) +
      (1 / 2 : ℝ) • (show NativeCoordinate 2 from (WithLp.ofLp (C y x)).2 0 q) :=
    readSum
      (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (Pm x).val).2 0)
      (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C β x)).2 0)
      (show Lp (NativeCoordinate 2) 2 S.measure from (WithLp.ofLp (C y x)).2 0)
  refine scaledZero (R x) φ hpos
    (fun q => L q ((show NativeCoordinate 2 from (M x).val i q) + φ q • val 2 c q + (φ q / 2) • val 2 d q)) ?_
  filter_upwards [hsum, hfirst, hC] with q hsumq hfirstq hCq
  have hrow (T : Tensor 2) : L q (val 2 T q) = val 2 (sd T) q :=
    congrArg (fun z : NativePointRows => (WithLp.ofLp z).2)
      (same_native_first_rows_are_the_actual_trace_and_selfdual_exterior S T q)
  have hlinear (a b e : NativeCoordinate 2) :
      L q (a + φ q • b + (φ q / 2) • e) =
        L q a + φ q • L q b + (φ q / 2) • L q e := by
    let rows := nativeFirstRows (preferredOrientationSign G q)
    have h : rows (a + φ q • b + (φ q / 2) • e) =
        rows a + φ q • rows b + (φ q / 2) • rows e := by
      rw [map_add, map_add, map_smul, map_smul]
    exact congrArg (fun z : NativePointRows => (WithLp.ofLp z).2) h
  have hhalf : φ q * (1 / 2 : ℝ) = φ q / 2 := by ring
  change φ q • (show NativeCoordinate 2 from (WithLp.ofLp (Pm x).val).2 0 q) = L q ((M x).val i q) at hfirstq
  change φ q • R x q = L q ((show NativeCoordinate 2 from (M x).val i q) + φ q • val 2 c q + (φ q / 2) • val 2 d q)
  rw [hsumq, hCq.1, hCq.2, smul_add, smul_add, hfirstq,
    smul_smul, hhalf, hlinear, hrow c, hrow d]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
      ∀ (endRegion : Bool → Set P),
        (∀ e, IsOpen (endRegion e)) →
        (∀ e q, q ∈ endRegion e ↔
          ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 × Completion.PositiveTime)
            (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
            1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1)),
      (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint 1 →
    ∀ (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
           (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q)) →
    let m := S.order;
    ∀ hm : 4 ≤ m,
    let φ := S.weight;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m))
      (Pm : X 1 m →L[ℝ] Y),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint m φ 0} →
    ∀ M : X 1 m →L[ℝ] X 1 m,
      (∀ x, (fun q => (M x).val 0 q) =ᵐ[S.measure] fun q => φ q • (x.val 0 q)) →
    let i : Fin (m+1) := ⟨1, by omega⟩;
    let L := fun (q : P) (t : NativeCoordinate 2) =>
      (WithLp.ofLp (nativeFirstRows (preferredOrientationSign G q) t)).2;
    ∀ β x y : X 1 m,
    ∀ C : X 1 m → X 1 m → ASDLinearization.TargetSpace S.measure (m+1),
    let Tensor := ASDAdjoint.CovariantTensor S.bundle;
    ∀ c d : Tensor 2,
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
        (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    (∀ᵐ q ∂S.measure,
      (show NativeCoordinate 2 from (WithLp.ofLp (C β x)).2 0 q) = val 2 (sd c) q ∧
      (show NativeCoordinate 2 from (WithLp.ofLp (C y x)).2 0 q) = val 2 (sd d) q) →
    let R (z : X 1 m) : Lp (NativeCoordinate 2) 2 S.measure :=
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (Pm z).val).2 (0 : Fin ((m-1)+1))) +
      (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C β z)).2 (0 : Fin (((m+1)-1)+1))) +
      (1 / 2 : ℝ) • (show Lp (NativeCoordinate 2) 2 S.measure from
        (WithLp.ofLp (C y z)).2 (0 : Fin (((m+1)-1)+1)));
    R x = 0 ↔ ∀ᵐ q ∂S.measure,
      L q ((show NativeCoordinate 2 from (M x).val i q) + φ q • val 2 c q + (φ q / 2) • val 2 d q) = 0 := only_the_first_physical_increment_and_two_commutators_remain_in_the_exterior_equation.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOnlyTheFirstPhysicalIncrementAndTwoCommutatorsRemainInTheExteriorEquation
