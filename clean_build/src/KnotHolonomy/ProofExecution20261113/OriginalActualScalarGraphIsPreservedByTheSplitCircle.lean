import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis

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
open private conjAdjointFiber conjAdjointTensor from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private coefficient_readout zero_jet_is_coefficient smooth_conjugate_one_form
  metric_trace_conjugate one_form_slot_conjugation transport_linear transport_linear_eval
  dense_range_of_subtype_image extend_pointwise_relation_from_core
  kernel_iff_of_pointwise_linear_relation from KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private originalTensorReadout_bijective pointTensorOfReadout pointTensor_readout from KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private smooth_smul_fun first_weight first_connection from KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private equal_tensor_of_native_readout weak_stabilizer_end_regular
  section_of_smooth_end_coordinates smooth_parallel_gauge from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

namespace KnotHolonomy.ProofExecution20261113.OriginalActualScalarGraphIsPreservedByTheSplitCircle
universe u

/-- Three limits on one actual subsequence. No uniform bound on the pointwise
coordinate matrix is needed; nor do the three slots need the same fibre. -/
private theorem graphRowLimit
    {P X Y Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {V : P → Type*} [∀ q, TopologicalSpace (V q)] [∀ q, T2Space (V q)]
    {μ : Measure P} {f : ℕ → Lp X 2 μ} {g : ℕ → Lp Y 2 μ} {h : ℕ → Lp Z 2 μ}
    {x : Lp X 2 μ} {y : Lp Y 2 μ} {z : Lp Z 2 μ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) (hh : Tendsto h atTop (𝓝 z))
    (A : ∀ q : P, X × Y → V q) (B : ∀ q : P, Z → V q)
    (hA : ∀ q, Continuous (A q)) (hB : ∀ q, Continuous (B q))
    (hrow : ∀ n, ∀ᵐ q ∂μ, B q (h n q) = A q (f n q, g n q)) :
    ∀ᵐ q ∂μ, B q (z q) = A q (x q,y q) := by
  obtain ⟨i, hi, hfi⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hgi : Tendsto (g ∘ i) atTop (𝓝 y) := hg.comp hi.tendsto_atTop
  obtain ⟨j, hj, hgj⟩ := (tendstoInMeasure_of_tendsto_Lp hgi).exists_seq_tendsto_ae
  have hhj : Tendsto ((h ∘ i) ∘ j) atTop (𝓝 z) := (hh.comp hi.tendsto_atTop).comp hj.tendsto_atTop
  obtain ⟨k, hk, hhk⟩ := (tendstoInMeasure_of_tendsto_Lp hhj).exists_seq_tendsto_ae
  filter_upwards [hfi,hgj,hhk,ae_all_iff.mpr hrow] with q hx hy hz hq
  have ht := ((hx.comp hj.tendsto_atTop).comp hk.tendsto_atTop).prodMk_nhds
    (hy.comp hk.tendsto_atTop)
  have hb := ((hB q).tendsto _).comp hz
  have ha := ((hA q).tendsto _).comp ht
  exact tendsto_nhds_unique hb (ha.congr (fun n => (hq (i (j (k n)))).symm))

private theorem unpackContinuous {X V T : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
    {p : ℕ} (e : X ≃ₗ[ℝ] (T [×p]→L[ℝ] V)) (t : Fin p → T) :
    Continuous (fun x => e x t) := by
  let a : X →ₗ[ℝ] V :=
    { toFun := fun x => e x t
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }
  exact a.continuous_of_finiteDimensional

theorem the_same_original_closed_graph_coulomb_row_is_preserved_by_the_split_circle :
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
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 →
      inter (δ w) a.val a.val ∧
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)))) →
    ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (L₀ L : Ah →L[ℝ] Y),
    ASDLinearization.Realizes E S.adjoint S.atlas g μ Aref Dref m φ b Ah Y L₀ →
    (∀ x, (WithLp.ofLp (L x).val).1 = (WithLp.ofLp (L₀ x).val).1) →
    ∀ w : ℂ, ‖w‖ = 1 → ∀ x : Ah,
      ((WithLp.ofLp (L (ρ w x)).val).1 = 0 ↔ (WithLp.ofLp (L x).val).1 = 0) := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref Tan hWeight a U b hrep hA inter Ah
    encAh readAh hEnc hReal δ ρ hConj Y L₀ L hr hsame w hw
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
  let J := S.adjoint
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let ad := ASDAdjoint.AdjointModel
  let Tensor := ASDAdjoint.CovariantTensor E
  let basis := ASDDomains.coefficientBasis
  let V := ASDAdjoint.Fiber E
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref.val.val Dref
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref.val.val Dref
  let Sob := ASDDomains.Sobolev E J S.atlas g μ Aref.val.val Dref
  let Phys := fun (p k : ℕ) => ASDDomains.PhysicalRealization E J S.atlas g μ Aref.val.val Dref p k φ
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref.val.val S.nativeEnd m
  let Val (p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0
  have hm : 4 ≤ m := hGeom.order_admissible
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  have hφ : ∀ q, 0 < φ q := fun q => (hWeight.1.2.1 q).1
  let DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref.val.val b) := by
    rw [← hA]
    exact NativeAdjointConnectionConstruction.nativeAdjointConnection E J U
  let firstRef (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor (p+1) :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g Dref.val T hT q
  let firstA (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T) : Tensor 2 :=
    fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q
  let tr (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :=
    ∑ i : Fin 4, firstA T hT q ![CovariantSobolev.metricFrame g q i, CovariantSobolev.metricFrame g q i]
  let readLin (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := V) (p := p) ad g q basis
  let coeff {p : ℕ} (T : Tensor p) := CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) T
  have coeff_eq {p : ℕ} (T : Tensor p) (q : P) : coeff T q = readLin p q (T q) :=
    coefficient_readout E J g T q
  have jet_zero {p : ℕ} (T : Tensor p) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q = coeff T q :=
    zero_jet_is_coefficient E J g Dref.val T q
  let decode (q : P) : Val 0 ≃ₗ[ℝ] V q :=
    (pointTensorOfReadout E J g q 0).trans (continuousMultilinearCurryFin0 ℝ (Model 4) (V q)).toLinearEquiv
  have decode_read (q : P) (T : Tensor 0) : decode q (coeff T q) = T q 0 := by
    calc
      decode q (coeff T q) = decode q (readLin 0 q (T q)) := congrArg (decode q) (coeff_eq T q)
      _ = T q 0 := by
        change (pointTensorOfReadout E J g q 0 (readLin 0 q (T q))) 0 = T q 0
        exact congrArg
          (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q) (V q) => f 0)
          (pointTensor_readout E J g q 0 (T q))
  let XT := ASDLinearization.SourceSpace μ m
  let YT := ASDLinearization.TargetSpace μ m
  let scalar : YT →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) := WithLp.fstL 2 ℝ _ _
  let j₁ : Fin (m+1) := ⟨1, by omega⟩
  let in₀ : XT →L[ℝ] Lp (Val 1) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m+1))
  let in₁ : XT →L[ℝ] Lp (Val 2) 2 μ := PiLp.proj (𝕜 := ℝ) 2 _ j₁
  let out₀ : YT →L[ℝ] Lp (Val 0) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin (m-1+1))).comp scalar
  let out (y : Y) := out₀ y.val
  -- This is the positive trace in the original -d_A^* row, not the
  -- negative trace from the older gauge convention.
  let row (q : P) (z : Val 1 × Val 2) : V q :=
    ∑ i : Fin 4,
      let t := CovariantSobolev.metricFrame g q i
      let f := pointTensorOfReadout E J g q 1 z.1 ![t]
      let d := pointTensorOfReadout E J g q 2 z.2 ![t,t]
      mvfderiv (𝓡 4) φ q t • f + φ q • d +
        originalAdjointCommutator (E.Fiber q) (b q ![t]) (φ q • f)
  have row_cont (q : P) : Continuous (row q) := by
    unfold row
    apply continuous_finsetSum
    intro i _
    let t := CovariantSobolev.metricFrame g q i
    letI : FiniteDimensional ℝ (V q) :=
      FiniteDimensional.of_surjective (decode q).toLinearMap (decode q).surjective
    let A := originalAdjointCommutatorLinear (E.Fiber q) (b q ![t])
    let B : V q →ₗ[ℝ] V q :=
      { toFun := fun x => A x
        map_add' := fun x y => map_add A x y
        map_smul' := fun r x => map_smul A r x }
    have h₀ : Continuous (fun z : Val 1 × Val 2 => pointTensorOfReadout E J g q 1 z.1 ![t]) :=
      (unpackContinuous (pointTensorOfReadout E J g q 1) ![t]).comp continuous_fst
    have h₁ : Continuous (fun z : Val 1 × Val 2 => pointTensorOfReadout E J g q 2 z.2 ![t,t]) :=
      (unpackContinuous (pointTensorOfReadout E J g q 2) ![t,t]).comp continuous_snd
    have hh (r : ℝ) : Continuous (fun z : Val 1 × Val 2 =>
        r • pointTensorOfReadout E J g q 1 z.1 ![t]) := (continuous_const_smul r).comp h₀
    have hd : Continuous (fun z : Val 1 × Val 2 =>
        φ q • pointTensorOfReadout E J g q 2 z.2 ![t,t]) := (continuous_const_smul (φ q)).comp h₁
    exact ((hh (mvfderiv (𝓡 4) φ q t)).add hd).add
      (B.continuous_of_finiteDimensional.comp (hh (φ q)))
  have row_smooth (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (W : Tensor 1) (hW : CovariantSobolev.SmoothTensor ad W)
      (hEq : (fun q => φ q • T q : Tensor 1) = W) (q : P) :
      row q (coeff T q, coeff (firstRef 1 T hT) q) = tr W hW q := by
    subst W
    apply Finset.sum_congr rfl
    intro i _
    let t := CovariantSobolev.metricFrame g q i
    let xy : Fin 2 → Tan q := ![t,t]
    have ht : (fun l : Fin 1 => xy l.succ) = ![t] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hc : (fun _ : Fin 1 => xy 0) = ![t] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hwgt := first_weight S φ hφsm T hT q xy
    have hconn := first_connection S b DA (fun p => φ p • T p) hW q xy
    change mvfderiv (𝓡 4) φ q t • pointTensorOfReadout E J g q 1 (coeff T q) ![t] +
        φ q • pointTensorOfReadout E J g q 2 (coeff (firstRef 1 T hT) q) xy +
        originalAdjointCommutator (E.Fiber q) (b q ![t])
          (φ q • pointTensorOfReadout E J g q 1 (coeff T q) ![t]) =
        AdjointFirstCovariantTensor.firstTensor E J g DA.val (fun p => φ p • T p) hW q xy
    have hread {p : ℕ} (z : Tensor p) :
        pointTensorOfReadout E J g q p (coeff z q) = z q :=
      (congrArg (pointTensorOfReadout E J g q p) (coeff_eq z q)).trans (pointTensor_readout E J g q p _)
    rw [hread T, hread (firstRef 1 T hT),hconn,hwgt,ht,hc]
    rfl
  have action_trace (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (q : P) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (tr T hT q) s =
        ASDLinearization.negativeCodifferentialAction E J g Aref Dref b T q s := by
    let t := CovariantSobolev.tangentFrame (n := 4) q
    let d := CovariantSobolev.metricFrame g q
    let c := (CovariantSobolev.metricGram g q)⁻¹
    let Z := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q
    have hz := actual_metric_frame_trace g q Z.toMultilinearMap
    change (∑ i : Fin 4, Z ![d i,d i]) = ∑ i : Fin 4, ∑ j : Fin 4, c i j • Z ![t i,t j] at hz
    let ev : V q →ₗ[ℝ] E.Fiber q :=
      { toFun := fun x => ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q) x s
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    change ev (∑ i : Fin 4, Z ![d i,d i]) =
      ∑ i : Fin 4, ∑ j : Fin 4, c i j • ASDLinearization.covariantAction E J g Aref Dref b T q (t i) (t j) s
    rw [hz, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    apply congrArg (fun z : E.Fiber q => c i j • z)
    let xy : Fin 2 → Tan q := ![t i,t j]
    have ht : (fun l : Fin 1 => xy l.succ) = ![t j] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hc : (fun _ : Fin 1 => xy 0) = ![t i] := funext fun l => by
      rw [Subsingleton.elim l 0]
      rfl
    have hconn : Z xy = firstRef 1 T hT q xy +
        originalAdjointCommutator (E.Fiber q) (b q (fun _ => xy 0)) (T q (fun l => xy l.succ)) :=
      first_connection S b DA T hT q xy
    rw [hc,ht] at hconn
    have hval : firstRef 1 T hT q xy = CovariantSobolev.jetAt ad g Dref.val T 1 q xy :=
      congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) xy
    change ev (Z xy) = _
    rw [hconn,hval,map_add]
    exact (add_sub_assoc _ _ _).symm
  have j1_read (p : ℕ) (T : Tensor p) (hT : CovariantSobolev.SmoothTensor ad T) (q : P) :
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q =
        coeff (firstRef p T hT) q := by
    apply PiLp.ext
    intro a
    simp only [coeff,CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,one_mul]
    let v := fun i : Fin (p+1) => CovariantSobolev.metricFrame g q (a.1 i)
    have he := congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val T hT q) v
    change CovariantSobolev.metricFiberCoefficient ad basis q
      (CovariantSobolev.jetAt ad g Dref.val T 1 q v) a.2 =
      CovariantSobolev.metricFiberCoefficient ad basis q (firstRef p T hT q v) a.2
    rw [← he] <;> rfl
  have core_row (p : XT × YT)
      (hp : p ∈ ASDLinearization.CoreGraph E J S.atlas g μ Aref Dref m φ b) :
      ∀ᵐ q ∂μ, φ q • decode q (out₀ p.2 q) = row q (in₀ p.1 q,in₁ p.1 q) := by
    obtain ⟨v,u₀,u₂,r₀,r₂,F,hv,hu,_,h₀,_,_,hcod,_⟩ := hp
    rw [hv,hu]
    let T := v.val.val
    have ht : CovariantSobolev.SmoothTensor ad T := v.val.property.1
    let W : Tensor 1 := fun q => φ q • T q
    have hw' : CovariantSobolev.SmoothTensor ad W := smooth_smul_fun E J φ hφsm T ht
    have hj₀ : ∀ᵐ q ∂μ, in₀ (coreJet 1 m v) q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 0 q :=
      (v.val.property.2 (0 : Fin (m+1))).coeFn_toLp
    have hj₁ : ∀ᵐ q ∂μ, in₁ (coreJet 1 m v) q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) T 1 q :=
      (v.val.property.2 j₁).coeFn_toLp
    change coeff r₀ =ᵐ[μ] (fun q => φ q • u₀.val.ofLp 0 q) at h₀
    change ∀ᵐ q ∂μ, φ q • decode q (u₀.val.ofLp 0 q) =
      row q (in₀ (coreJet 1 m v) q,in₁ (coreJet 1 m v) q)
    filter_upwards [hj₀,hj₁,h₀,hcod] with q hq₀ hq₁ hrow hc
    rw [hq₀,hq₁,jet_zero,j1_read 1 T ht,row_smooth T ht W hw' rfl]
    have htq : r₀ q 0 = tr W hw' q := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro s
      change ASDAdjoint.AdjointFiber.toEnd _ (r₀ q 0) s = ASDAdjoint.AdjointFiber.toEnd _ (tr W hw' q) s
      rw [show (0 : Fin 0 → Tan q) = (fun i => Fin.elim0 i) from Subsingleton.elim _ _]
      exact (hc s).trans (action_trace W hw' q s).symm
    have hh : coeff r₀ q = φ q • u₀.val.ofLp 0 q := hrow
    rw [← map_smul,← hh,decode_read,htq]
  have graph_row (x : Ah) :
      ∀ᵐ q ∂μ, φ q • decode q (out (L₀ x) q) = row q (in₀ x.val q,in₁ x.val q) := by
    have hmem : (x.val, (L₀ x).val) ∈
        ASDLinearization.ClosedGraph E J S.atlas g μ Aref Dref m φ b := by
      rw [← hr.2.2.2.2]
      exact ⟨x,rfl⟩
    obtain ⟨u,hu,hlim⟩ := mem_closure_iff_seq_limit.mp hmem
    have hx₀ : Tendsto (fun n => in₀ (u n).1) atTop (𝓝 (in₀ x.val)) :=
      (in₀.continuous.tendsto _).comp ((continuous_fst.tendsto (x.val,(L₀ x).val)).comp hlim)
    have hx₁ : Tendsto (fun n => in₁ (u n).1) atTop (𝓝 (in₁ x.val)) :=
      (in₁.continuous.tendsto _).comp ((continuous_fst.tendsto (x.val,(L₀ x).val)).comp hlim)
    have hy : Tendsto (fun n => out₀ (u n).2) atTop (𝓝 (out (L₀ x))) :=
      (out₀.continuous.tendsto _).comp ((continuous_snd.tendsto (x.val,(L₀ x).val)).comp hlim)
    have hdec (q : P) : Continuous (fun z : Val 0 => φ q • decode q z) :=
      (continuous_const_smul (φ q)).comp (decode q).toLinearMap.continuous_of_finiteDimensional
    exact graphRowLimit (V := V) hx₀ hx₁ hy row (fun q z => φ q • decode q z) row_cont hdec (fun n => core_row _ (hu n))
  -- Only the *particular* core representative or its smooth conjugate is
  -- smooth. No smoothness assumption is made on a general chart element.
  have smooth_row (x : Ah) (T : Tensor 1) (hT : CovariantSobolev.SmoothTensor ad T)
      (hx : Phys 1 m (encAh x) T) :
      ∀ᵐ q ∂μ, φ q • decode q (out (L₀ x) q) = tr T hT q := by
    let W : Tensor 1 := fun q => (φ q)⁻¹ • T q
    have hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (φ q)⁻¹) :=
      hφsm.inv₀ (fun q => ne_of_gt (hφ q))
    have hW : CovariantSobolev.SmoothTensor ad W :=
      smooth_smul_fun E J _ hwi T hT
    have hEq : (fun q => φ q • W q : Tensor 1) = T :=
      funext fun q => smul_inv_smul₀ (ne_of_gt (hφ q)) _
    have hj := OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets.same_smooth_normalized_physical_value_has_all_its_actual_closure_jets
      S hGeom 1 m φ hφsm hφ (encAh x) T hT hx
    have j₀s : ∀ᵐ q ∂μ, in₀ (encAh x).val q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) W 0 q := (hj 0).1
    have j₁s : ∀ᵐ q ∂μ, in₁ (encAh x).val q =
        CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) W 1 q := (hj j₁).1
    rw [hEnc] at j₀s j₁s
    filter_upwards [graph_row x,j₀s,j₁s] with q hq h₀ h₁
    rw [hq,h₀,h₁,jet_zero,j1_read 1 W hW]
    exact row_smooth W hW T hT hEq q
  -- Recover the actual smooth parallel gauge from the weak equation.
  let u := δ w
  let F := ASDWeightedGauge.EndModel
  let WEnd := ASDWeightedGauge.EndFiber E
  let DU := NativeEndConnectionConstruction.nativeEndConnection E H U
  have smoothStab : ∃ uS : ASDConfiguration.SmoothGauge E,
      ASDWeightedGauge.ContinuousGauge.ofSmooth E uS = gm u ∧
      ASDConfiguration.Intertwines E uS U U := by
    have hu : inter u a.val a.val := (hConj w hw).1
    obtain ⟨a₁,a₂,T,h₁,h₂,hJet,hm,hEq⟩ := hu
    have hSame (a' : ASDAdjoint.CovariantTensor E 1)
        (ha' : ASDDomains.PhysicalRealization E J S.atlas g μ Aref.val.val S.nativeAdjoint 1 (m-1)
          (fun _ => 1) a.val a') : ∀ᵐ q ∂μ, a' q = b q := by
      have heq := ha'.trans hrep.symm
      filter_upwards [heq] with q hq
      exact equal_tensor_of_native_readout ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis a' b q hq
    let j : Fin m := ⟨0,hm⟩
    let T₁ : CovariantSobolev.Tensor (n := 4) (V := WEnd) 1 := T j.succ
    have hW : CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (ASDWeightedGauge.gaugeTensor E (gm u)) T₁ := by
      have hh := hJet.2.1 j
      change CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val
        ASDWeightedGauge.endCoefficientBasis (T 0) T₁ at hh
      rwa [hJet.1] at hh
    have hComm : ∀ᵐ q ∂μ, ∀ (v : Tan q) (w : E.Fiber q),
        ASDAdjoint.FrobeniusEnd.toEnd _ (T₁ q (fun _ => v)) w =
          (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) ((gm u).map q w) := by
      filter_upwards [hSame a₁ h₁, hSame a₂ h₂, hEq hm] with q hq₁ hq₂ hq
      intro v w
      have hq' := hq v w
      rw [hq₁, hq₂] at hq'
      exact eq_sub_of_add_eq hq'
    have hRest := weak_stabilizer_end_regular E H g μ hGeom.volume
      S.reference U S.nativeEnd DU b hA (gm u) T₁ hW hComm
    have hSmooth := section_of_smooth_end_coordinates E H (gm u) hRest.1
    obtain ⟨uS, huS, hInter⟩ := smooth_parallel_gauge E H (gm u) hSmooth U DU hRest.2
    exact ⟨uS,huS,hInter⟩
  let act := ρ w
  have samePhys {x : Ah} {T W : Tensor 1}
      (hT : Phys 1 m (encAh x) T) (hW : Phys 1 m (encAh x) W) :
      ∀ᵐ q ∂μ, T q = W q := by
    have hh := hT.trans hW.symm
    filter_upwards [hh] with q hq
    exact (originalTensorReadout_bijective E J g q 1).1
      ((coeff_eq T q).symm.trans (hq.trans (coeff_eq W q)))
  have nativeClosure : (Ah : Set XT) = closure (Set.range (coreJet 1 m)) := hr.1
  let core (v : Core 1 m) : Ah := ⟨coreJet 1 m v, by
    change coreJet 1 m v ∈ (Ah : Set XT)
    rw [nativeClosure]
    exact subset_closure (mem_range_self v)⟩
  have dense : DenseRange core :=
    dense_range_of_subtype_image (coreJet 1 m) core (fun _ => rfl) nativeClosure
  let physicalCore (v : Core 1 m) : Tensor 1 := fun q => φ q • v.val.val q
  have physCore (v : Core 1 m) : Phys 1 m (encAh (core v)) (physicalCore v) := by
    have hread : (fun q => (coreJet 1 m v).ofLp 0 q) =ᵐ[μ]
      CovariantSobolev.weightedJet ad g Dref.val basis (fun _ => 1) v.val.val 0 :=
      (v.val.property.2 0).coeFn_toLp
    change coeff (physicalCore v) =ᵐ[μ] (fun q => φ q • (encAh (core v)).val.ofLp 0 q)
    rw [hEnc]
    filter_upwards [hread] with q hq
    have hh := hq.trans ((jet_zero v.val.val q).trans (coeff_eq v.val.val q))
    calc
      coeff (physicalCore v) q = readLin 1 q (φ q • v.val.val q) := coeff_eq (physicalCore v) q
      _ = φ q • readLin 1 q (v.val.val q) := map_smul (readLin 1 q) _ _
      _ = φ q • (coreJet 1 m v).ofLp 0 q := congrArg (fun z : Val 1 => φ q • z) hh.symm
  have coreTransport (v : Core 1 m) :
      Phys 1 m (encAh (act (core v))) (conjAdjointTensor E (gm u) (physicalCore v)) := by
    let T := physicalCore v
    let R := conjAdjointTensor E (gm u) T
    have hx := samePhys (x := core v) (hReal (core v)) (physCore v)
    have heq : ∀ᵐ q ∂μ, readAh (act (core v)) q = R q := by
      filter_upwards [hx,(hConj w hw).2 (core v)] with q hq hu
      apply one_form_slot_conjugation E (gm u) T (readAh (act (core v))) q
      intro r t
      have hSlot := hu r t
      rw [hq] at hSlot
      exact hSlot
    change coeff R =ᵐ[μ] (fun q => φ q • (encAh (act (core v))).val.ofLp 0 q)
    filter_upwards [heq,hReal (act (core v))] with q hq hq'
    exact (coeff_eq R q).trans
      ((congrArg (readLin 1 q) hq.symm).trans ((coeff_eq (readAh (act (core v))) q).symm.trans hq'))
  let fiber (q : P) := conjAdjointFiber E (gm u) q
  let op (q : P) : Val 0 →L[ℝ] Val 0 := transport_linear (decode q) (fiber q)
  have op_eval (q : P) (v : Val 0) : decode q (op q v) = fiber q (decode q v) :=
    transport_linear_eval (decode q) (fiber q) v
  have op_inj (q : P) : Function.Injective (op q) := by
    intro z t hz
    apply (decode q).injective
    apply (fiber q).injective
    simpa only [op_eval] using congrArg (decode q) hz
  have onCore (v : Core 1 m) :
      ∀ᵐ q ∂μ, out (L₀ (act (core v))) q = op q (out (L₀ (core v)) q) := by
    obtain ⟨hS, hSame, hPar⟩ := smoothStab
    let T := physicalCore v
    let R := conjAdjointTensor E (gm u) T
    have hT : CovariantSobolev.SmoothTensor ad T :=
      smooth_smul_fun E J φ hφsm v.val.val v.val.property.1
    have hR : CovariantSobolev.SmoothTensor ad R := by
      have hs := smooth_conjugate_one_form S hS T hT
      rwa [hSame] at hs
    have trace_for (c : ASDWeightedGauge.ContinuousGauge E)
        (hc : c = ASDWeightedGauge.ContinuousGauge.ofSmooth E hS)
        (hcT : CovariantSobolev.SmoothTensor ad (conjAdjointTensor E c T)) (q : P) :
        tr (conjAdjointTensor E c T) hcT q = conjAdjointFiber E c q (tr T hT q) := by
      subst c
      have hh := metric_trace_conjugate E J g U _ DA hA hS hPar T hT hcT q
      let σ := ASDWeightedGauge.ContinuousGauge.ofSmooth E hS
      change -tr (conjAdjointTensor E σ T) hcT q = conjAdjointFiber E σ q (-tr T hT q) at hh
      rw [map_neg] at hh
      exact neg_injective hh
    have hTrace (q : P) : tr R hR q = fiber q (tr T hT q) := trace_for _ hSame.symm hR q
    filter_upwards [smooth_row (core v) T hT (physCore v),
      smooth_row (act (core v)) R hR (coreTransport v)] with q ht hu
    apply (decode q).injective
    apply smul_right_injective _ (ne_of_gt (hφ q))
    dsimp only
    rw [hu,hTrace,← ht,op_eval,map_smul]
  have hout : Continuous out := out₀.continuous.comp continuous_subtype_val
  have whole (x : Ah) : ∀ᵐ q ∂μ, out (L₀ (act x)) q = op q (out (L₀ x) q) :=
    extend_pointwise_relation_from_core dense hout L₀.continuous act.continuous op onCore x
  -- The projection, not the whole two-slot target, lives in the
  -- scalar Sobolev space. Only that projection has faithful zero jet.
  have scalar_mem (y : Y) :
      scalar y.val ∈ ASDDomains.SobolevJetSet E J S.atlas g μ Aref.val.val Dref 0 (m-1) := by
    have hy : y.val ∈ (Y : Set YT) := y.property
    rw [hr.2.1] at hy
    change y.val ∈ scalar ⁻¹' closure (Set.range (coreJet 0 (m-1)))
    refine closure_minimal ?_ (isClosed_closure.preimage scalar.continuous) hy
    rintro z ⟨v₀,v₂,G',rfl,_⟩
    exact subset_closure (mem_range_self v₀)
  have scalar_iff (y : Y) : scalar y.val = 0 ↔ out y = 0 := by
    constructor
    · intro hy
      change (scalar y.val).ofLp 0 = 0
      rw [hy]
      rfl
    · intro ho
      let enc (v : Y) : Sob 0 (m-1) := ⟨scalar v.val,scalar_mem v⟩
      have he : enc y = enc 0 :=
        AdjointZeroJetFaithfulness.zeroJet_injective E J S.atlas g μ Aref.val.val Dref 0 (m-1)
          hGeom.volume (show out y = out 0 from ho)
      exact congrArg (fun v : Sob 0 (m-1) => v.val) he
  intro x
  rw [hsame,hsame]
  change scalar (L₀ (act x)).val = 0 ↔ scalar (L₀ x).val = 0
  rw [scalar_iff,scalar_iff]
  exact kernel_iff_of_pointwise_linear_relation (out := fun z : Lp (Val 0) 2 μ => z)
    Function.injective_id rfl op op_inj (whole x)

end KnotHolonomy.ProofExecution20261113.OriginalActualScalarGraphIsPreservedByTheSplitCircle
