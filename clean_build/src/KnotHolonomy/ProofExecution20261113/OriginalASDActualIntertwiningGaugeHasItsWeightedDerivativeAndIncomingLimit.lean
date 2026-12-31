import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
universe u

private def exactType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let EndMap := F →L[ℝ] F;
  ∀ (hGeom : S.GeometryConditions),
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P EndMap (borel P) (borel EndMap)
    (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt F V a).symmL ℝ q))) →
  S.EndWeightConditions (fun e : Bool => e = false) →
  let m := S.order;
  let first : Fin (m+1) := ⟨1, by
    have hm : 4 ≤ S.order := hGeom.order_admissible
    omega⟩;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let WW := ASDDomains.Sobolev E J S.atlas g μ Aref Dref;
  let PHigh := fun (x : WW 1 m) (xv : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight x xv;
  let PLow := fun (x : S.Configuration) (xv : Tensor 1) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1) x xv;
  let Gauge := S.Gauge;
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let RW := ASDWeightedGauge.WeakJets E m;
  let EndR := CovariantSobolev.Tensor (n := 4) (V := V) 1;
  let zeta := ASDWeightedGauge.gaugeTensor E;
  let abc := ASDWeightedGauge.endCoefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let AdV := ASDAdjoint.Fiber E;
  let frameD := CovariantWeakSobolev.chartDomain (n := 4) F (V := V);
  let frameA := CovariantWeakSobolev.chartDomain (n := 4) ad (V := AdV);
  let go := fun (u : Gauge) (a : P) (l : Fin ASDWeightedGauge.endCoefficientDimension) =>
    CovariantWeakSobolev.tensorCoefficient F abc (zeta (gm u)) a Fin.elim0 l;
  let WJet := fun (u : Gauge) (T : RW) =>
    ASDWeightedGauge.WeakJetRealization E H g μ Aref S.nativeEnd m u.val.1 u.val.2 T;
  ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 m))
    (hX : (X : Set (ASDDomains.JetSpace μ 1 m)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 m),
    let enc (x : X) : WW 1 m := ⟨x.val,by
      rw [← hX]
      exact x.property⟩;
    ∀ q₀ : P, ∃ (read : X → Tensor 1) (C : ℝ),
      0 < C ∧
      (∀ x, PHigh (enc x) (read x)) ∧
      (∀ x a (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension),
        ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad ASDDomains.coefficientBasis
          (read x) a j l) (frameA a)) ∧
      (∀ (x : X) (q : P) (v : Tan q) (w : E.Fiber q),
        ‖ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w‖ ≤
          C * S.weight q * ‖x‖ * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
      ∀ (a0 : X) (aRef : Tensor 1),
        CovariantSobolev.SmoothTensor ad aRef → PHigh (enc a0) aRef →
        ∀ (readChart : X → Tensor 1) (incl : X → S.Configuration),
          (∀ x, PHigh (enc x) (readChart x)) →
          (∀ x, PLow (incl x) (aRef + readChart x)) →
          (∀ x, ∀ᵐ q ∂μ, read x q = readChart x q) ∧
          ∀ (x y : X) (u : Gauge), inter u (incl x) (incl y) →
            ∃ (T : RW) (dt : EndR),
              WJet u T ∧
              (∀ᵐ q ∂μ, dt q = T first q) ∧
              (∀ a l, ContDiffOn ℝ 1 (go u a l) (frameD a)) ∧
              (∀ (a : P) (z : Model 4), z ∈ frameD a →
                ∀ (i : Fin 4) (l : Fin ASDWeightedGauge.endCoefficientDimension),
                  fderiv ℝ (go u a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
                    CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val abc
                      (zeta (gm u)) dt a i Fin.elim0 l z) ∧
              (∀ q : P, ∀ (v : Tan q) (w : E.Fiber q),
                ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w =
                  (gm u).map q
                    (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w) -
                  ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) ((gm u).map q w)) ∧
              (∀ q : P, ∀ (v : Tan q) (w : E.Fiber q),
                ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
                  C * S.weight q * (2 * ‖a0‖ + ‖x‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖) ∧
              let R := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) false);
              ∃ (lim : R → SU2Model ≃ₗᵢ[ℂ] SU2Model),
                (∀ v : SU2Model, Continuous (fun y : R => lim y v)) ∧
                ∀ (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
                  (hoff : ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk)),
                  let q := ASDGeometry.endPoint G false z hoff;
                  ∀ w : E.Fiber q,
                    ‖ASDReference.endCoefficient E false q ((gm u).map q w) -
                        lim (ASDGeometry.endBoundaryPoint G false z hoff)
                          (ASDReference.endCoefficient E false q w)‖ ≤
                      (C / S.delta false) * (2 * ‖a0‖ + ‖x‖ + ‖y‖) *
                        Real.exp (-S.delta false * z.2.val) *
                        ‖ASDReference.endCoefficient E false q w‖

open ASDWeightedGauge
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open PhysicalTangent
open scoped MeasureTheory
open private actual_core_read_raw pointTensorOfReadout readout_pointTensor pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private originalAdjointWeakCoefficient_boundedByItsCFC from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeChartAndCartanReads

private theorem norm_oneForm_eval
    {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : P → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℝ (V p)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V (𝓡 4)] {r : ℕ}
    (g : SmoothMetric (n := 4) P) (b : Module.Basis (Fin r) ℝ F) (q : P)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace (𝓡 4) q) (V q))
    (v : TangentSpace (𝓡 4) q) :
    ‖T (fun _ => v)‖ ≤ 4 * ‖originalTensorReadout (V := V) F g q b T‖ *
        Real.sqrt (g.tensor q v v) := by
  let B := originalMetricONB g q
  let v' := (toNative g q).symm v
  let L := continuousMultilinearCurryFin1 ℝ (PhysicalTangent g q) (V q)
    (physicalTensor g q T)
  let C := originalTensorReadout (V := V) F g q b T
  have hV : ‖v'‖ = Real.sqrt (g.tensor q v v) := by
    change ‖v'‖ = Real.sqrt (g.tensor q v'.val v'.val)
    rw [← norm_sq_eq_g g q v', Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hsum : (∑ i : Fin 4, (B.repr v' i) • B i) = v' := B.sum_repr v'
  have hCoord (i : Fin 4) : ‖B.repr v' i‖ ≤ ‖v'‖ := by
    have hsq : (B.repr v' i) ^ 2 ≤ ∑ j : Fin 4, (B.repr v' j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (B.repr v' j)) (Finset.mem_univ i)
    rw [← EuclideanSpace.real_norm_sq_eq, B.repr.norm_map] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using hsq)
  have hBlock (i : Fin 4) : ‖L (B i)‖ ≤ ‖C‖ := by
    have hh : ‖physicalTensor g q T (fun _ : Fin 1 => B i)‖ ^ 2 ≤
        ∑ a : Fin 1 → Fin 4, ‖physicalTensor g q T (fun j => B (a j))‖ ^ 2 :=
      Finset.single_le_sum (fun a _ => sq_nonneg ‖physicalTensor g q T (fun j => B (a j))‖)
        (Finset.mem_univ (fun _ : Fin 1 => i))
    rw [← originalTensorReadout_norm_sq F g q b B] at hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  calc
    ‖T (fun _ => v)‖ = ‖L v'‖ := rfl
    _ = ‖∑ i : Fin 4, (B.repr v' i) • L (B i)‖ := by
      conv_lhs => rw [← hsum]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin 4, ‖(B.repr v' i) • L (B i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 4, ‖v'‖ * ‖C‖ := Finset.sum_le_sum
      (fun i _ => by rw [norm_smul]; exact mul_le_mul (hCoord i) (hBlock i) (norm_nonneg _) (norm_nonneg _))
    _ = 4 * ‖C‖ * Real.sqrt (g.tensor q v v) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hV]
      ring

private theorem actual_adjoint_operator_bound
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (q : ASDGeometry.Complement G) (A : ASDAdjoint.Fiber E q) (w : E.Fiber q),
      ‖ASDAdjoint.AdjointFiber.toEnd _ A w‖ ≤
        ‖ASDAdjoint.AdjointFiber.endInclusion SU2Model‖ * ‖A‖ * ‖w‖ := by
  letI := J.fiberBundle
  letI := J.vectorBundle
  intro q A w
  let hq := FiberBundle.mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U := J.unitaryFrame q q hq
  let Aq := (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearEquivAt ℝ q hq A
  let L := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  have hval : L Aq (U w) = U (ASDAdjoint.AdjointFiber.toEnd _ A w) := by
    change ASDAdjoint.AdjointFiber.toEnd SU2Model Aq (U w) = _
    rw [J.frame_conjugation q q hq A]
    change U (ASDAdjoint.AdjointFiber.toEnd _ A (U.symm (U w))) = _
    rw [U.symm_apply_apply]
  rw [← U.norm_map (ASDAdjoint.AdjointFiber.toEnd _ A w), ← hval]
  calc
    ‖L Aq (U w)‖ ≤ ‖L Aq‖ * ‖U w‖ := (L Aq).le_opNorm _
    _ ≤ (‖L‖ * ‖Aq‖) * ‖U w‖ :=
      mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [U.norm_map, AdjointUnitaryFrame.trivialization_norm E J q q hq A]

private theorem continuous_adjoint_coefficient_of_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ (a : ASDGeometry.Complement G) (β : Fin p → Fin 4) (l : Fin ASDDomains.coefficientDimension),
        ContinuousOn (CovariantWeakSobolev.tensorCoefficient ASDAdjoint.AdjointModel
          ASDDomains.coefficientBasis T a β l)
          (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p T hT a β l
  exact ((ASDDomains.coefficientBasis.coord l).toContinuousLinearMap.continuous.comp_continuousOn
    (hT a β).continuousOn)

private theorem continuous_adjoint_chartDomain
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      IsOpen (CovariantWeakSobolev.chartDomain (n := 4) ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro a
  exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓡 4) a)
    (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet


private theorem smooth_weighted_adjoint_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (w : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ) ∞ w →
      ∀ {p : ℕ} (T : ASDAdjoint.CovariantTensor E p), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun q => w q • T q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro w hw p T hT
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
  intro U hU Y hY q hq
  have hp := ((AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mp hT)
    U hU Y hY q hq
  exact ((hw q).smul_section (hp.contMDiffAt (hU.mem_nhds hq))).contMDiffWithinAt

private theorem actual_high_oneForm_read :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;

  ∀ (hGeom : S.GeometryConditions), S.EndWeightConditions (fun e => e = false) →
    let m := S.order
    let Tensor := ASDAdjoint.CovariantTensor E
    let WW := ASDDomains.Sobolev E J S.atlas g μ Aref Dref
    let b := ASDDomains.coefficientBasis
    let r := ASDDomains.coefficientDimension
    let ad := ASDAdjoint.AdjointModel
    let AdV := ASDAdjoint.Fiber E
    let Tan := TangentSpace (𝓡 4) (M := P)
    let frameA := CovariantWeakSobolev.chartDomain (n := 4) ad (V := AdV)
    ∀ (X : Submodule ℝ (ASDDomains.JetSpace μ 1 m))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 m)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 m),
    let enc (x : X) : WW 1 m := ⟨x.val, by
      rw [← hX]
      exact x.property⟩
    ∀ q₀ : P, ∃ (read : X → Tensor 1) (C : ℝ),
      0 < C ∧
      (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight (enc x) (read x)) ∧
      (∀ x a (j : Fin 1 → Fin 4) (l : Fin r),
        ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (read x) a j l) (frameA a)) ∧
      (∀ (x : X) (q : P) (v : Tan q) (w : E.Fiber q),
        ‖ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w‖ ≤
          C * S.weight q * ‖x‖ * Real.sqrt (g.tensor q v v) * ‖w‖) := by
  classical
  intro K disk ν omega S G P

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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩

  intro E J g Aref Dref μ hGeom hEnd m Tensor WW b r ad AdV Tan frameA X hX enc q₀
  have hm : 4 ≤ m := hGeom.order_admissible
  have hPos : ∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1 := hEnd.1.2.1
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hEnd.1.1
  obtain ⟨ev, M, hNorm, hCore, hAe⟩ := actual_core_read_raw S hGeom q₀ 1 m hm X hX
  let R (q : P) := originalTensorReadout (V := AdV) (p := 1) ad g q b
  let read (x : X) : Tensor 1 := fun q => pointTensorOfReadout E J g q 1 (S.weight q • ev q x)
  have hRval (T : Tensor 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = R q (T q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, R, originalTensorReadout_full_value, one_mul]
    rfl
  have hReadEq (x : X) (q : P) : R q (read x q) = S.weight q • ev q x :=
    readout_pointTensor E J g q 1 _
  have hReadCore (a : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 m)
      (x : X) (hx : x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m a) :
      read x = fun q => S.weight q • a.val.val q := by
    funext q
    change pointTensorOfReadout E J g q 1 (S.weight q • ev q x) = _
    rw [hCore a x hx q, map_smul]
    exact congrArg (S.weight q • ·) (pointTensor_readout E J g q 1 (a.val.val q))
  have hReadPhys (x : X) :
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m S.weight (enc x) (read x) := by
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (read x) =ᵐ[μ]
      (fun q => S.weight q • x.val.ofLp 0 q)
    filter_upwards [hAe x] with q hq
    rw [hRval, hReadEq, hq]
  let Mpos := max 1 M
  have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hReadOp (x : X) (q : P) : ‖R q (read x q)‖ ≤ S.weight q * (Mpos * ‖x‖) := by
    rw [hReadEq, norm_smul, Real.norm_of_nonneg (hPos q).1.le]
    exact mul_le_mul_of_nonneg_left
      (((ev q).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        ((hNorm q).trans (le_max_right _ _)) (norm_nonneg _))) (hPos q).1.le
  have hReadSub (x y : X) (q : P) : read (x - y) q = read x q - read y q := by
    simp only [read, map_sub, smul_sub]
  have hChart (x : X) (a : P) (β : Fin 1 → Fin 4) (l : Fin r) :
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (read x) a β l) (frameA a) := by
    let jet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 m
    have hx : x.val ∈ closure (range jet) := by
      rw [show closure (range jet) = (X : Set _) from hX.symm]
      exact x.property
    obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp hx
    choose ax hax using hv
    let xn (n : ℕ) : X :=
      ⟨v n, by
        change v n ∈ (X : Set _)
        rw [hX]
        exact subset_closure (show v n ∈ range jet from ⟨ax n,hax n⟩)⟩
    have hLim : Tendsto xn atTop (𝓝 x) :=
      Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.mpr ht
    let f (T : Tensor 1) := CovariantWeakSobolev.tensorCoefficient ad b T a β l
    have hfp (n : ℕ) : ContinuousOn (f (read (xn n))) (frameA a) := by
      rw [hReadCore (ax n) (xn n) (hax n).symm]
      exact continuous_adjoint_coefficient_of_smooth E J _
        (smooth_weighted_adjoint_tensor E J S.weight hw _ (ax n).val.property.1) a β l
    have hOpen := continuous_adjoint_chartDomain E J a
    intro z hz
    obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp hOpen z hz
    let K := Metric.closedBall z (ρ / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hSub : K ⊆ frameA a := (Metric.closedBall_subset_ball (by linarith)).trans hBall
    obtain ⟨B, hB, hBound⟩ := originalAdjointWeakCoefficient_boundedByItsCFC S a β l K hK hSub
    have hd (t : Model 4) (ht : t ∈ K) (n : ℕ) :
        f (read (xn n) - read x) t = f (read (xn n)) t - f (read x) t := by
      let q := (extChartAt (𝓡 4) a).symm t
      let e := trivializationAt ad AdV a
      let v (j : Fin 1) := chartFrame a t (β j)
      have hq : q ∈ e.baseSet := (hSub ht).2
      change b.repr (e ⟨q, (read (xn n) q - read x q) v⟩).2 l =
        b.repr (e ⟨q, read (xn n) q v⟩).2 l - b.repr (e ⟨q, read x q v⟩).2 l
      simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hq, sub_apply, map_sub, Finsupp.sub_apply]
    have hUnif : TendstoUniformlyOn (fun n => f (read (xn n))) (f (read x)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hLim' : Tendsto (fun n => (B * Mpos) * ‖xn n - x‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero, mul_zero] using
          (tendsto_const_nhds.mul (hLim.sub tendsto_const_nhds).norm :
            Tendsto (fun n => (B * Mpos) * ‖xn n - x‖) atTop (𝓝 ((B * Mpos) * ‖x - x‖)))
      filter_upwards [(tendsto_order.1 hLim').2 ε hε] with n hn t ht
      rw [dist_comm, Real.dist_eq, ← hd t ht n]
      let q := (extChartAt (𝓡 4) a).symm t
      calc
        _ ≤ B * ‖R q ((read (xn n) - read x) q)‖ := hBound _ t ht
        _ = B * ‖R q (read (xn n - x) q)‖ := by rw [hReadSub]; rfl
        _ ≤ B * (Mpos * ‖xn n - x‖) := by
          apply mul_le_mul_of_nonneg_left _ hB
          exact (hReadOp _ q).trans (mul_le_of_le_one_left
            (mul_nonneg hMpos.le (norm_nonneg _)) (hPos q).2)
        _ = (B * Mpos) * ‖xn n - x‖ := (mul_assoc _ _ _).symm
        _ < ε := hn
    have hC : ContinuousOn (f (read x)) K :=
      hUnif.continuousOn (Eventually.of_forall fun n => (hfp n).mono hSub).frequently
    have hNH : K ∈ 𝓝 z := Metric.closedBall_mem_nhds _ (by positivity)
    exact ((hC z (mem_of_mem_nhds hNH)).continuousAt hNH).continuousWithinAt
  let C₀ := max 1 ‖ASDAdjoint.AdjointFiber.endInclusion SU2Model‖
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := 4 * C₀ * Mpos
  refine ⟨read, C, mul_pos (mul_pos (by norm_num) hC₀) hMpos, hReadPhys, hChart, ?_⟩
  intro x q v w
  have hBound := norm_oneForm_eval g b q (read x q) v
  have hT : ‖read x q (fun _ => v)‖ ≤
      4 * (S.weight q * (Mpos * ‖x‖)) * Real.sqrt (g.tensor q v v) := by
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hReadOp x q) (by norm_num)) (Real.sqrt_nonneg _))
  calc
    _ ≤ ‖ASDAdjoint.AdjointFiber.endInclusion SU2Model‖ * ‖read x q (fun _ => v)‖ * ‖w‖ :=
      actual_adjoint_operator_bound E J q _ w
    _ ≤ C₀ * (4 * (S.weight q * (Mpos * ‖x‖)) * Real.sqrt (g.tensor q v v)) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hT (norm_nonneg _) hC₀.le)
        (norm_nonneg _)
    _ = _ := by dsimp only [C]; ring

open private inverse_chart_preserves_physical_ae weak_local_hasFDerivAt from_continuous_end_coordinates
  gauge_section_continuous equal_tensor_of_native_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

private theorem regularity_of_same_first_end_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (Aref : E.NativeConnection) (DE : ASDWeightedGauge.NativeEndConnection E H Aref) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    let P := ASDGeometry.Complement G
    let F := ASDWeightedGauge.EndModel
    let V := ASDWeightedGauge.EndFiber E
    let b := endCoefficientBasis
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (u : ContinuousGauge E) (T dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      CovariantWeakSobolev.WeakCovariantDerivative F g DE.val b (gaugeTensor E u) T →
      (∀ᵐ q ∂μ, dt q = T q) →
      (∀ a i l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient F b dt a (Fin.cases i β) l) (O a)) →
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) ∧
      ∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g DE.val b (gaugeTensor E u) dt a i β l z := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro P F V b O β u T dt hWeak hAE hCont f
  let Q (a : P) (i : Fin 4) (l : Fin endCoefficientDimension) :=
    CovariantWeakSobolev.weakPartialCoefficient F g DE.val b (gaugeTensor E u) dt a i β l
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let D (a : P) (l : Fin endCoefficientDimension) (z : Model 4) : Model 4 →L[ℝ] ℝ :=
    ∑ i : Fin 4, Q a i l z • (B.toBasis.coord i).toContinuousLinearMap
  have hDVal (a : P) (i : Fin 4) (l : Fin endCoefficientDimension) (z : Model 4) :
      D a l z (B i) = Q a i l z := by
    simp [D, Module.Basis.coord_apply, Finset.sum_ite_eq', B]
  have hF (a : P) (l : Fin endCoefficientDimension) : ContinuousOn (f a l) (O a) :=
    from_continuous_end_coordinates E H u a l
  have hQ (a : P) (i : Fin 4) (l : Fin endCoefficientDimension) : ContinuousOn (Q a i l) (O a) := by
    have hsum : ContinuousOn (fun z => ∑ j, CovariantWeakSobolev.connectionCoefficient F
        DE.val b a i l j z * f a j z) (O a) := by
      apply continuousOn_finsetSum
      intro j _
      exact (EndTensorChartWeakGreen.nativeConnection_chartCoefficient_contDiffOn
        E H Aref DE a b i l j).continuousOn.mul (hF a j)
    change ContinuousOn (fun z => Q a i l z) (O a)
    simp only [Q, CovariantWeakSobolev.weakPartialCoefficient,
      Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero]
    exact (hCont a i l).sub hsum
  have hD (a : P) (l : Fin endCoefficientDimension) : ContinuousOn (D a l) (O a) :=
    continuousOn_finsetSum _ (fun i _ => (hQ a i l).smul continuousOn_const)
  have hAgreement (a : P) (i : Fin 4) (l : Fin endCoefficientDimension)
      (φ : Model 4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφo : tsupport φ ⊆ O a) :
      (∫ z, Q a i l z * φ z) = -(∫ z, f a l z * fderiv ℝ φ z (B i)) := by
    have old := hWeak.2.2 a i β l φ hφ hφc hφo
    rw [← old]
    let C := tsupport φ
    let obs := CovariantWeakSobolev.weakPartialCoefficient F g DE.val b (gaugeTensor E u) T a i β l
    let g₁ := fun z => Q a i l z * φ z
    let g₂ := fun z => obs z * φ z
    change (∫ z, g₁ z) = ∫ z, g₂ z
    have hz (z : Model 4) (hz : z ∉ C) : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have h₁ : (∫ z in C, g₁ z) = ∫ z, g₁ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => by dsimp [g₁]; rw [hz z hz', mul_zero])
    have h₂ : (∫ z in C, g₂ z) = ∫ z, g₂ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => by dsimp [g₂]; rw [hz z hz', mul_zero])
    have hAeChart := inverse_chart_preserves_physical_ae g μ hμ a C hφc
      (fun z hz => (hφo hz).1) _ hAE
    refine h₁.symm.trans ((integral_congr_ae ?_).trans h₂)
    filter_upwards [hAeChart] with z hz
    simp only [g₁, g₂, Q, obs, CovariantWeakSobolev.weakPartialCoefficient,
      CovariantWeakSobolev.tensorCoefficient, hz]
  have hDeriv (a : P) (l : Fin endCoefficientDimension) (z : Model 4) (hz : z ∈ O a) :
      HasFDerivAt (f a l) (D a l z) z := by
    refine weak_local_hasFDerivAt (EndTensorChartWeakGreen.chartDomain_isOpen E H a)
      (hF a l) (hD a l) ?_ z hz
    intro i φ hφ hφc hφo
    change (∫ z, D a l z (B i) * φ z) = -(∫ z, f a l z * fderiv ℝ φ z (B i))
    simpa only [hDVal] using hAgreement a i l φ hφ hφc hφo
  refine ⟨?_, ?_⟩
  · intro a l
    change ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (f a l) (O a)
    rw [contDiffOn_succ_iff_fderiv_of_isOpen (EndTensorChartWeakGreen.chartDomain_isOpen E H a)]
    refine ⟨fun z hz => (hDeriv a l z hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h
      simp at h
    · exact contDiffOn_zero.mpr ((hD a l).congr (fun z hz => (hDeriv a l z hz).fderiv))
  · intro a z hz i l
    rw [(hDeriv a l z hz).fderiv, hDVal]

private theorem norm_sub_le_exp_of_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {c δ a t : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (ha : 1 < a) (hat : a ≤ t)
    (hf : ∀ s > (1 : ℝ), HasDerivAt f (f' s) s)
    (hB : ∀ s > (1 : ℝ), ‖f' s‖ ≤ c * Real.exp (-δ * s)) :
    ‖f t - f a‖ ≤ (c / δ) * Real.exp (-δ * a) := by
  let b (s : ℝ) := (c / δ) * (Real.exp (-δ * a) - Real.exp (-δ * s))
  have hb (s : ℝ) : HasDerivAt b (c * Real.exp (-δ * s)) s := by
    have h₀ : HasDerivAt (fun z : ℝ => -δ * z) (-δ) s := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul (-δ)
    have h₁ := (Real.hasDerivAt_exp (-δ * s)).comp s h₀
    have h₂ := ((hasDerivAt_const s (Real.exp (-δ * a))).sub h₁).const_mul (c / δ)
    have heq : (c / δ) * (0 - Real.exp (-δ * s) * -δ) = c * Real.exp (-δ * s) := by
      field_simp [ne_of_gt hδ]
      ring
    rw [← heq]
    exact h₂
  have hfcont : ContinuousOn (fun s => f s - f a) (Icc a t) := by
    intro s hs
    exact ((hf s (ha.trans_le hs.1)).continuousAt.sub continuousAt_const).continuousWithinAt
  have hfderiv (s : ℝ) (hs : s ∈ Ico a t) :
      HasDerivWithinAt (fun z => f z - f a) (f' s) (Ici s) s := by
    change HasDerivWithinAt (f - fun _ => f a) (f' s) (Ici s) s
    simpa only [sub_zero] using
      ((hf s (ha.trans_le hs.1)).sub (hasDerivAt_const s (f a))).hasDerivWithinAt
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hfcont hfderiv
    (show ‖f a - f a‖ ≤ b a by simp [b]) hb
    (fun s hs => hB s (ha.trans_le hs.1)) (right_mem_Icc.mpr hat)
  apply h.trans
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hc hδ.le)

open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open private tensorEvaluation_eventually from
  KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation

private theorem continuous_actual_adjoint_evaluation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let ad := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    let O := CovariantWeakSobolev.chartDomain (n := 4) ad (V := V)
    let b := ASDDomains.coefficientBasis
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      (∀ a β l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b T a β l) (O a)) →
      ∀ (q : P) (Y : ∀ x : P, TangentSpace (𝓡 4) x),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) P)) q →
      ContinuousAt (fun x => (⟨x, T x (fun _ => Y x)⟩ : TotalSpace ad V)) q := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P ad V O b T hCont q Y hY
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt ad V q
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hz : e q ∈ O q := ⟨e.map_source hq, by
    change e.symm (e q) ∈ t.baseSet
    rw [e.left_inv hq]
    exact FiberBundle.mem_baseSet_trivializationAt ad V q⟩
  let S (β : Fin 1 → Fin 4) (x : P) :=
    T x (fun j => nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ (β j)) x)
  let c (β : Fin 1 → Fin 4) (x : P) :=
    ∏ j : Fin 1, (chartVector q Y (e x)) (β j)
  have hc (β : Fin 1 → Fin 4) : ContinuousAt (c β) q := by
    exact (MDifferentiableAt.prod (t := Finset.univ)
      (fun j _ => chartVector_coeff_mdifferentiableAt q Y hY (β j))).continuousAt
  have hS (β : Fin 1 → Fin 4) : ContinuousAt (fun x => (t (⟨x, S β x⟩ : TotalSpace ad V)).2) q := by
    let f (l : Fin ASDDomains.coefficientDimension) :=
      CovariantWeakSobolev.tensorCoefficient ad b T q β l
    have hf (l : Fin ASDDomains.coefficientDimension) : ContinuousAt (fun x => f l (e x)) q :=
      (((hCont q β l (e q) hz).continuousAt ((continuous_adjoint_chartDomain E J q).mem_nhds hz)).comp
        (continuousAt_extChartAt (I := 𝓡 4) q))
    have hsum : ContinuousAt (fun x : P => ∑ l, f l (e x) • b l) q :=
      tendsto_finsetSum _ (fun l _ => (hf l).smul continuousAt_const)
    apply hsum.congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hq] with x hx
    have hleft := e.left_inv hx
    have hT : (fun j => chartFrame q (e x) (β j)) =
      fun j => nativeChartCoordinateField (𝓡 4) q (EuclideanSpace.basisFun (Fin 4) ℝ (β j))
        (e.symm (e x)) := by
      funext j
      exact (nativeChartCoordinateField_inverseChart (𝓡 4) q _ (e.map_source hx)).symm
    change (t ⟨x, S β x⟩).2 = ∑ l, f l (e x) • b l
    conv_lhs => rw [← hleft]
    simp only [f, CovariantWeakSobolev.tensorCoefficient, hT, S]
    exact (b.sum_repr _).symm
  have hsum : ContinuousAt (fun x : P => ∑ β, c β x • (t ⟨x, S β x⟩).2) q :=
    tendsto_finsetSum _ (fun β _ => (hc β).smul (hS β))
  apply (FiberBundle.continuousAt_section ad q).2
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually E J T q (fun _ => Y),
    t.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt ad V q)] with x hx ht
  change (t ⟨x, T x (fun _ => Y x)⟩).2 = _
  simp only [← t.continuousLinearMapAt_apply_of_mem ℝ ht]
  rw [hx, map_sum]
  simp only [c, S, map_smul]
  rfl

private theorem continuous_end_product_difference
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let V := E.Fiber
    let F := ASDWeightedGauge.EndModel
    let W := ASDWeightedGauge.EndFiber E
    ∀ (a b : ASDAdjoint.Section E) (u : ContinuousGauge E) (q : P),
      ContinuousAt (fun x => (⟨x, a x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
      ContinuousAt (fun x => (⟨x, b x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q →
      ContinuousAt (fun x => (⟨x, (u.map x).toContinuousLinearMap.comp (ASDAdjoint.AdjointFiber.toEnd _ (a x)) -
        (ASDAdjoint.AdjointFiber.toEnd _ (b x)).comp (u.map x).toContinuousLinearMap⟩ : TotalSpace F W)) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro P V F W a b u q ha hb
  let e := trivializationAt SU2Model V q
  let OP := SU2Model →L[ℂ] SU2Model
  let C (A : (x : P) → V x →L[ℂ] V x) (x : P) : OP :=
    (e.continuousLinearMapAt ℂ x).comp ((A x).comp (e.symmL ℂ x))
  let A (x : P) := ASDAdjoint.AdjointFiber.toEnd _ (a x)
  let B (x : P) := ASDAdjoint.AdjointFiber.toEnd _ (b x)
  let U (x : P) := (u.map x).toContinuousLinearMap
  have ha' : ContinuousAt (fun x => (⟨x,A x⟩ : TotalSpace OP (fun q => V q →L[ℂ] V q))) q := by
    simpa only [A, ContinuousAt, ASDAdjoint.adjointTotalTopology, ASDWeightedGauge.endTotalTopology, nhds_induced, tendsto_comap_iff, Function.comp_def] using ha
  have hb' : ContinuousAt (fun x => (⟨x,B x⟩ : TotalSpace OP (fun q => V q →L[ℂ] V q))) q := by
    simpa only [B, ContinuousAt, ASDAdjoint.adjointTotalTopology, ASDWeightedGauge.endTotalTopology, nhds_induced, tendsto_comap_iff, Function.comp_def] using hb
  have hu' : ContinuousAt (fun x => (⟨x,U x⟩ : TotalSpace OP (fun q => V q →L[ℂ] V q))) q := by
    simpa only [U, ContinuousAt, ASDAdjoint.adjointTotalTopology, ASDWeightedGauge.endTotalTopology, nhds_induced, tendsto_comap_iff, Function.comp_def] using (gauge_section_continuous E u).continuousAt (x := q)
  have hcA : ContinuousAt (C A) q := ((continuousAt_hom_bundle (RingHom.id ℂ) _).mp ha').2
  have hcB : ContinuousAt (C B) q := ((continuousAt_hom_bundle (RingHom.id ℂ) _).mp hb').2
  have hcU : ContinuousAt (C U) q := ((continuousAt_hom_bundle (RingHom.id ℂ) _).mp hu').2
  let mul := ContinuousLinearMap.compL ℂ SU2Model SU2Model SU2Model
  have hProd : ContinuousAt (fun x => (C U x).comp (C A x) - (C B x).comp (C U x)) q :=
    (mul.continuous₂.continuousAt.comp (hcU.prodMk hcA)).sub
      (mul.continuous₂.continuousAt.comp (hcB.prodMk hcU))
  suffices h : ContinuousAt (fun x => (⟨x, (U x).comp (A x) - (B x).comp (U x)⟩ :
      TotalSpace OP (fun q => V q →L[ℂ] V q))) q by
    simpa only [ContinuousAt, ASDWeightedGauge.endTotalTopology, nhds_induced,
      tendsto_comap_iff, Function.comp_def] using h
  apply (continuousAt_hom_bundle (RingHom.id ℂ) _).mpr
  refine ⟨continuousAt_id, hProd.congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt SU2Model V q)] with x hx
  let L := e.continuousLinearEquivAt ℂ x hx
  have hL : e.continuousLinearMapAt ℂ x = L.toContinuousLinearMap :=
    (e.coe_continuousLinearEquivAt_eq' hx).symm
  have hLi : e.symmL ℂ x = L.symm.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact (congrFun (e.symm_continuousLinearEquivAt_eq hx) v).symm
  change C (fun p => (U p).comp (A p) - (B p).comp (U p)) x = _
  apply ContinuousLinearMap.ext
  intro v
  simp only [C,hL,hLi,sub_apply]
  change L (U x (A x (L.symm v)) - B x (U x (L.symm v))) =
    L (U x (L.symm (L (A x (L.symm v))))) -
      L (B x (L.symm (L (U x (L.symm v)))))
  simp only [map_sub,L.symm_apply_apply]

private def intertwining_first_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (u : ContinuousGauge E) (a b : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.Tensor (n := 4) (V := EndFiber E) 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u a b q

  letI : NormedAddCommGroup (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : NormedSpace ℝ (TangentSpace (𝓡 4) q) := inferInstanceAs (NormedSpace ℝ (Model 4))
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
    inferInstanceAs (FiniteDimensional ℝ (Model 4))

  let U := (u.map q).toContinuousLinearMap
  let op := ASDAdjoint.FrobeniusEnd.operatorLinearEquiv (E.Fiber q)
  let I := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtype
  let C := ContinuousLinearMap.compL ℂ (E.Fiber q) (E.Fiber q) (E.Fiber q)
  let L₁ := (op.symm.toLinearMap.comp (C U).toLinearMap).comp op.toLinearMap
  let L₂ := (op.symm.toLinearMap.comp (C.flip U).toLinearMap).comp op.toLinearMap
  let A := continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) (a q)
  let B := continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) (b q)
  let L : TangentSpace (𝓡 4) q →ₗ[ℝ] EndFiber E q :=
    (L₁.restrictScalars ℝ).comp (I.comp A.toLinearMap) -
      (L₂.restrictScalars ℝ).comp (I.comp B.toLinearMap)
  exact (continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 4) q) (EndFiber E q)).symm
    L.toContinuousLinearMap

private theorem intertwining_first_tensor_apply
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (u : ContinuousGauge E) (a b : ASDAdjoint.CovariantTensor E 1)
      (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
      ASDAdjoint.FrobeniusEnd.toEnd _ (intertwining_first_tensor E u a b q (fun _ => v)) w =
        u.map q (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) w) -
          ASDAdjoint.AdjointFiber.toEnd _ (b q (fun _ => v)) (u.map q w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u a b q v w
  rfl

private theorem adjoint_coefficient_add_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let ad := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    let O := CovariantWeakSobolev.chartDomain (n := 4) ad (V := V)
    let b := ASDDomains.coefficientBasis
    ∀ (T U : ASDAdjoint.CovariantTensor E 1) (a : P) (β : Fin 1 → Fin 4)
      (i : Fin ASDDomains.coefficientDimension),
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b T a β i) (O a) →
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b U a β i) (O a) →
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (T+U) a β i) (O a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P ad V O b T U a β i hT hU
  apply (hT.add hU).congr
  intro z hz
  let e := trivializationAt ad V a
  let q := (extChartAt (𝓡 4) a).symm z
  let v (j : Fin 1) := chartFrame a z (β j)
  have hq : q ∈ e.baseSet := hz.2
  change b.repr (e ⟨q, (T q + U q) v⟩).2 i =
    b.repr (e ⟨q, T q v⟩).2 i + b.repr (e ⟨q, U q v⟩).2 i
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hq, add_apply,
    map_add, Finsupp.add_apply]

private theorem first_intertwining_coefficient_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) (H : EndGeometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let ad := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    let F := EndModel
    let W := EndFiber E
    let O := CovariantWeakSobolev.chartDomain (n := 4) ad (V := V)
    let b := ASDDomains.coefficientBasis
    ∀ (u : ContinuousGauge E) (T U : ASDAdjoint.CovariantTensor E 1),
      (∀ a β l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b T a β l) (O a)) →
      (∀ a β l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b U a β l) (O a)) →
      ∀ (a : P) (i : Fin 4) (l : Fin endCoefficientDimension),
        ContinuousOn
          (CovariantWeakSobolev.tensorCoefficient F endCoefficientBasis (intertwining_first_tensor E u T U)
            a (Fin.cases i Fin.elim0) l)
          (CovariantWeakSobolev.chartDomain (n := 4) F (V := W) a) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P ad V F W O b u T U hT hU a i l z hz
  let e := extChartAt (𝓡 4) a
  let t := trivializationAt F W a
  let Y := nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
  have hY : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P)) (e.symm z) :=
    (coordinateField_smoothAt a _ (e.map_target hz.1)).mdifferentiableAt (by simp)
  let A (x : P) := T x (fun _ => Y x)
  let B (x : P) := U x (fun _ => Y x)
  let σ (x : P) : TotalSpace F W := ⟨x, (u.map x).toContinuousLinearMap.comp (ASDAdjoint.AdjointFiber.toEnd _ (A x)) -
    (ASDAdjoint.AdjointFiber.toEnd _ (B x)).comp (u.map x).toContinuousLinearMap⟩
  have hσ : ContinuousAt σ (e.symm z) := continuous_end_product_difference E A B u _
    (continuous_actual_adjoint_evaluation E J T hT _ Y hY)
    (continuous_actual_adjoint_evaluation E J U hU _ Y hY)
  have hSource : σ (e.symm z) ∈ t.source := t.mem_source.mpr (show e.symm z ∈ t.baseSet from hz.2)
  have hOn := ((t.continuousAt hSource).comp hσ).snd
  have hval := ((endCoefficientBasis.coord l).toContinuousLinearMap.continuous.continuousAt.comp
    (hOn.comp (continuousAt_extChartAt_symm'' (I := 𝓡 4) hz.1)))
  apply (hval.congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz.1] with w hw
  let x := e.symm w
  have hY' : (fun j : Fin 1 => chartFrame a w (Fin.cases i Fin.elim0 j)) = fun _ => Y x := by
    funext j
    rw [Subsingleton.elim j 0]
    exact (nativeChartCoordinateField_inverseChart (𝓡 4) a _ hw).symm
  change endCoefficientBasis.repr
      (t ⟨x, intertwining_first_tensor E u T U x
        (fun j : Fin 1 => chartFrame a w (Fin.cases i Fin.elim0 j))⟩).2 l =
      endCoefficientBasis.repr (t (σ x)).2 l
  rw [hY']
  rfl

private theorem actual_gauge_norm
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (u : ContinuousGauge E)
    (q : ASDGeometry.Complement G) (w : E.Fiber q) :
    ‖u.map q w‖ = ‖w‖ := by
  have h := congrArg (RCLike.re (K := ℂ)) (u.hermitian q w w)
  change RCLike.re (inner ℂ (u.map q w) (u.map q w)) = RCLike.re (inner ℂ w w) at h
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.ge)

private theorem complete_incoming_frame
    {R : Type*} [TopologicalSpace R] (U U' : R → ℝ → SU2Model →L[ℂ] SU2Model)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hcont : ∀ t > 1, ∀ w : SU2Model, Continuous (fun y => U y t w))
    (hiso : ∀ y t, 1 < t → ∀ w : SU2Model, ‖U y t w‖ = ‖w‖)
    (hderiv : ∀ y t, 1 < t → ∀ w : SU2Model, HasDerivAt (fun s => U y s w) (U' y t w) t)
    (hbound : ∀ y t, 1 < t → ∀ w : SU2Model, ‖U' y t w‖ ≤ c * Real.exp (-δ * t) * ‖w‖) :
    ∃ L : R → SU2Model ≃ₗᵢ[ℂ] SU2Model,
      (∀ w : SU2Model, Continuous (fun y => L y w)) ∧
      ∀ y t, 1 < t → ∀ w : SU2Model,
        ‖U y t w - L y w‖ ≤ (c / δ) * Real.exp (-δ * t) * ‖w‖ := by
  classical
  let r (n : ℕ) : ℝ := (n : ℝ) + 2
  let b (t : ℝ) := (c / δ) * Real.exp (-δ * t)
  have hb (t : ℝ) : 0 ≤ b t := mul_nonneg (div_nonneg hc hδ.le) (Real.exp_pos _).le
  have hr (n : ℕ) : 1 < r n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp only [r]
    linarith
  have hrInf : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hbLim : Tendsto (fun n => b (r n)) atTop (𝓝 0) := by
    have hex := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hδ) hrInf)
    simpa only [mul_zero] using (tendsto_const_nhds.mul hex :
      Tendsto (fun n => (c / δ) * Real.exp (-δ * r n)) atTop (𝓝 ((c / δ) * 0)))
  have hPair (y : R) (s t : ℝ) (hs : 1 < s) (hst : s ≤ t) :
      ‖U y t - U y s‖ ≤ b s := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hb s)
    intro w
    have h := norm_sub_le_exp_of_derivative (V := SU2Model) (f := fun z => U y z w)
      (f' := fun z => U' y z w) (c := c * ‖w‖)
      hδ (mul_nonneg hc (norm_nonneg _)) hs hst
      (fun z hz => hderiv y z hz w)
      (fun z hz => (hbound y z hz w).trans_eq (by ring))
    change ‖U y t w - U y s w‖ ≤ b s * ‖w‖
    exact h.trans_eq (by dsimp [b]; ring)
  have hCauchy (y : R) : CauchySeq (fun n => U y (r n)) := by
    refine cauchySeq_of_le_tendsto_0' (fun n => b (r n)) ?_ hbLim
    intro n m hnm
    rw [dist_comm, dist_eq_norm]
    apply hPair y (r n) (r m) (hr n)
    have hc : (n : ℝ) ≤ m := by exact_mod_cast hnm
    dsimp only [r]
    linarith
  choose L hL using fun y => cauchySeq_tendsto_of_complete (hCauchy y)
  have hLbound (y : R) (s : ℝ) (hs : 1 < s) : ‖L y - U y s‖ ≤ b s := by
    apply le_of_tendsto ((hL y).sub tendsto_const_nhds).norm
    filter_upwards [hrInf.eventually_ge_atTop s] with n hn
    exact hPair y s (r n) hs hn
  let eval (w : SU2Model) := ContinuousLinearMap.apply ℂ SU2Model w
  have hNorm (y : R) (w : SU2Model) : ‖L y w‖ = ‖w‖ := by
    have ha : Tendsto (fun n => ‖U y (r n) w‖) atTop (𝓝 ‖L y w‖) :=
      ((((eval w).continuous.tendsto (L y)).comp (hL y)).norm)
    have he (n : ℕ) : ‖U y (r n) w‖ = ‖w‖ := hiso y _ (hr n) w
    exact tendsto_nhds_unique ha (by simpa only [he] using tendsto_const_nhds)
  let I (y : R) : SU2Model →ₗᵢ[ℂ] SU2Model := ⟨(L y).toLinearMap, hNorm y⟩
  let lim (y : R) : SU2Model ≃ₗᵢ[ℂ] SU2Model := LinearIsometryEquiv.ofSurjective (I y)
    (LinearMap.injective_iff_surjective.mp (I y).injective)
  have hVal (y : R) (w : SU2Model) : lim y w = L y w := rfl
  have hErr (y : R) (s : ℝ) (hs : 1 < s) (w : SU2Model) :
      ‖U y s w - lim y w‖ ≤ b s * ‖w‖ := by
    rw [hVal, norm_sub_rev]
    change ‖(L y - U y s) w‖ ≤ _
    exact ((L y - U y s).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hLbound y s hs) (norm_nonneg _))
  refine ⟨lim, ?_, hErr⟩
  intro w
  have hU : TendstoUniformly (fun n y => U y (r n) w) (fun y => lim y w) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hl : Tendsto (fun n => b (r n) * ‖w‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hbLim.mul_const ‖w‖
    filter_upwards [(tendsto_order.1 hl).2 ε hε] with n hn y
    rw [dist_comm, dist_eq_norm]
    exact (hErr y _ (hr n) w).trans_lt hn
  exact hU.continuous (Eventually.of_forall fun n => hcont _ (hr n) w).frequently

open private originalMetricVolume_hasFinitePositiveNeighborhoods from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore

private theorem pointwise_eq_of_continuous_adjoint_reads
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    let ad := ASDAdjoint.AdjointModel
    let V := ASDAdjoint.Fiber E
    let O := CovariantWeakSobolev.chartDomain (n := 4) ad (V := V)
    let b := ASDDomains.coefficientBasis
    ∀ (T U : ASDAdjoint.CovariantTensor E 1),
      (∀ a β l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b T a β l) (O a)) →
      (∀ a β l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b U a β l) (O a)) →
      (∀ᵐ q ∂S.measure, T q = U q) → T = U := by
  classical
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E J
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  letI : Measure.IsOpenPosMeasure S.measure := (originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom).2
  intro ad V O b T U hT hU hAE
  funext q
  apply ContinuousMultilinearMap.ext
  intro vs
  let v := vs 0
  have hv : vs = fun _ => v := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hv]
  let Y := FiberBundle.extend (Model 4) v
  let e := trivializationAt ad V q
  have hb := FiberBundle.mem_baseSet_trivializationAt ad V q
  obtain ⟨D, hDQ, hD⟩ := FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) v
  obtain ⟨U₀, hSub, hOpen, hq₀⟩ := mem_nhds_iff.mp hDQ
  let read (R : ASDAdjoint.CovariantTensor E 1) (p : P) := (e (⟨p,R p (fun _ => Y p)⟩ : TotalSpace ad V)).2
  let Z := U₀ ∩ e.baseSet
  have hZ : IsOpen Z := hOpen.inter e.open_baseSet
  have hRead (R : ASDAdjoint.CovariantTensor E 1)
      (hR : ∀ a β l, ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b R a β l) (O a)) :
      ContinuousOn (read R) Z := by
    intro p hp
    have hY : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 4) P)) p :=
      ((hD.mono hSub p hp.1).contMDiffAt (hOpen.mem_nhds hp.1)).mdifferentiableAt (by simp)
    exact (((e.continuousAt (e.mem_source.mpr hp.2)).comp
      (continuous_actual_adjoint_evaluation E J R hR p Y hY)).snd).continuousWithinAt
  have hEq : read T =ᵐ[S.measure.restrict Z] read U := ae_restrict_of_ae (by
    filter_upwards [hAE] with p hp
    change (e ⟨p,T p (fun _ => Y p)⟩).2 = (e ⟨p,U p (fun _ => Y p)⟩).2
    rw [hp])
  have he := Measure.eqOn_open_of_ae_eq hEq hZ (hRead T hT) (hRead U hU) ⟨hq₀,hb⟩
  change (e ⟨q,T q (fun _ => Y q)⟩).2 = (e ⟨q,U q (fun _ => Y q)⟩).2 at he
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb, ← e.continuousLinearMapAt_apply_of_mem ℝ hb,
    ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hb] at he
  have hYq : Y q = v := FiberBundle.extend_apply_self _ _
  simpa only [hYq] using (e.continuousLinearEquivAt ℝ q hb).injective he

open private actual_end_point_off_surface_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

private abbrev Incoming (K : Representative) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) false)

private def positive_time_lift (t : ℝ) : Completion.PositiveTime :=
  if ht : 0 < t then ⟨t,ht⟩ else ⟨2,show (0:ℝ) < 2 by norm_num⟩

private theorem positive_time_lift_value {t : ℝ} (ht : 0 < t) :
    (positive_time_lift t).val = t := by
  simp only [positive_time_lift,dite_eq_left ht]

private theorem positive_time_lift_has_mfderiv {t : ℝ} (ht : 0 < t) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) positive_time_lift t (ContinuousLinearMap.id ℝ ℝ) := by
  have he : ((Subtype.val : Completion.PositiveTime → ℝ) ∘ positive_time_lift) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact positive_time_lift_value hr
  have hl : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ positive_time_lift t :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen _ _).mp
      (contMDiffAt_id.congr_of_eventuallyEq he)
  refine ⟨hl.continuousAt, ?_⟩
  have hcharts : writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) t positive_time_lift =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with r hr
    simpa [writtenInExtChartAt, extChartAt, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.extend] using positive_time_lift_value hr
  have hfd : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) t positive_time_lift)
      (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id (𝕜 := ℝ) t).congr_of_eventuallyEq hcharts
  change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) t positive_time_lift)
    (ContinuousLinearMap.id ℝ ℝ) (Set.range (𝓘(ℝ,ℝ))) t
  exact hfd.hasFDerivWithinAt

private theorem open_subtype_mfderiv_invertible
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (U : TopologicalSpace.Opens M) (q : U) :
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q).IsInvertible := by
  classical
  let lift (x : M) : U := if hx : x ∈ U then ⟨x,hx⟩ else q
  have he : (Subtype.val : U → M) ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with x hx
    change (lift x).val = x
    rw [show lift x = ⟨x,hx⟩ from dite_eq_left hx]
  have hq : lift q.val = q := dite_eq_left q.property
  have hl : ContMDiffAt (𝓡 4) (𝓡 4) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq he)
  have hvl : ContMDiff (𝓡 4) (𝓡 4) ∞ (Subtype.val : U → M) :=
    contMDiff_subtype_val
  let A := mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → M) q
  let B : TangentSpace (𝓡 4) q.val →L[ℝ] TangentSpace (𝓡 4) q :=
    (mfderiv (𝓡 4) (𝓡 4) lift q.val)
  have hve : lift ∘ (Subtype.val : U → M) = id := by
    funext x
    change lift x.val = x
    exact dite_eq_left x.property
  have hAB := mfderiv_comp q.val
    ((hvl (lift q.val)).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
  have hBA := mfderiv_comp q (hl.mdifferentiableAt (by simp)) ((hvl q).mdifferentiableAt (by simp))
  rw [hve, mfderiv_id] at hBA
  rw [he.mfderiv_eq, mfderiv_id, hq] at hAB
  have h1 : Function.LeftInverse B A := fun v => (DFunLike.congr_fun hBA v).symm
  have h2 : Function.RightInverse B A := fun v => (DFunLike.congr_fun hAB v).symm
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B h1 h2,rfl⟩

private def incoming_parameter {K : Representative} (y : Incoming K) (t : ℝ) :
    UnitS3 × Completion.PositiveTime := (y.val, positive_time_lift t)

private theorem incoming_parameter_has_mfderiv
    {K : Representative} (y : Incoming K) {t : ℝ} (ht : 0 < t) :
    HasMFDerivAt 𝓘(ℝ,ℝ) Completion.ambientEndModel (incoming_parameter y) t
      ((0 : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ] TangentSpace (𝓡 3) y.val).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
  (hasMFDerivAt_const (I := 𝓘(ℝ,ℝ)) (I' := 𝓡 3) (x := t) y.val).prodMk
    (positive_time_lift_has_mfderiv ht)

private theorem incoming_parameter_off
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (y : Incoming K) (t : ℝ) :
    ASDGeometry.openEndMap (d := disk) false (incoming_parameter y t) ∉
      Set.range (Completion.surfaceMap disk) :=
  (actual_end_point_off_surface_iff G false (incoming_parameter y t)).mpr y.property

private def incoming_point
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (y : Incoming K) (t : ℝ) : ASDGeometry.Complement G :=
  ASDGeometry.endPoint G false (incoming_parameter y t) (incoming_parameter_off G y t)

private theorem incoming_point_continuous_in_space
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (t : ℝ) :
    Continuous (fun y : Incoming K => incoming_point G y t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact (G.innerOpenEnd_immersion.contMDiff.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _

private theorem incoming_point_mdiff_and_unit_velocity
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (y : Incoming K) (t : ℝ), 0 < t →
      MDifferentiableAt 𝓘(ℝ,ℝ) (𝓡 4) (incoming_point G y) t ∧
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (incoming_point G y) t) 1 =
        ASDGeometry.endVector G false (incoming_parameter y t) (incoming_parameter_off G y t) (0,1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro y t ht
  let g := ASDGeometry.openEndMap (d := disk) false
  let f := incoming_parameter y
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  have hfe := incoming_parameter_has_mfderiv y ht
  have hg : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ g := G.innerOpenEnd_immersion.contMDiff
  have hf : ContMDiffAt 𝓘(ℝ,ℝ) Completion.ambientEndModel ∞ f t :=
    contMDiffAt_const.prodMk
      ((ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen _ _).mp
        (contMDiffAt_id.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds ht] with r hr using positive_time_lift_value hr)))
  have hQ : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ (incoming_point G y) t :=
    (ContMDiffAt.subtypeVal_comp_iff G.complementOpen _ _).mp ((hg (f t)).comp t hf)
  have hqm := hQ.mdifferentiableAt (by simp)
  refine ⟨hqm, ?_⟩
  have hi : MDifferentiableAt (𝓡 4) (𝓡 4) inc (incoming_point G y t) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)
      (incoming_point G y t)).mdifferentiableAt (by simp)
  have hinc := mfderiv_comp t hi hqm
  have houter := mfderiv_comp t ((hg (f t)).mdifferentiableAt (by simp)) hfe.mdifferentiableAt
  change mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (g ∘ f) t = _ at hinc
  have hchain := hinc.symm.trans houter
  rw [hfe.mfderiv] at hchain
  have hv := congrArg (fun A => A (1 : TangentSpace 𝓘(ℝ,ℝ) t)) hchain
  let L := mfderiv (𝓡 4) (𝓡 4) inc (incoming_point G y t)
  have hInv : L.IsInvertible := open_subtype_mfderiv_invertible G.complementOpen (incoming_point G y t)
  change L ((mfderiv 𝓘(ℝ,ℝ) (𝓡 4) (incoming_point G y) t) 1) =
    mfderiv Completion.ambientEndModel (𝓡 4) g (f t) (0,1) at hv
  change _ = L.inverse _
  exact (hInv.inverse_apply_eq.mpr hv.symm).symm

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_local_smooth_section_has_global_germ)

open private original_fiber_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine

private def incoming_trivialization
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.Fiber → ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  exact E.inner.pullback (FramedLine.complementInclusion G)

private theorem incoming_trivialization_atlas
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    MemTrivializationAtlas (incoming_trivialization E) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  exact ⟨⟨E.inner, inferInstance, rfl⟩⟩

private theorem incoming_trivialization_complex_linear
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) : (incoming_trivialization E).IsLinear ℂ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  change (E.inner.pullback (FramedLine.complementInclusion G)).IsLinear ℂ
  infer_instance

private theorem incoming_trivialization_base
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (y : Incoming K) (r : ℝ) :
    incoming_point G y r ∈ (incoming_trivialization E).baseSet := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let p := incoming_parameter y r
  let e := (p.1, Completion.positiveTimeToEndTime p.2)
  exact E.inner_end ⟨e,rfl⟩

private theorem incoming_frame_isometry
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (y : Incoming K) (r : ℝ) :
    ∃ L : E.Fiber (incoming_point G y r) ≃ₗᵢ[ℂ] SU2Model,
      ∀ w, L w = ASDReference.endCoefficient E false (incoming_point G y r) w := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  let e := incoming_trivialization E
  letI : e.IsLinear ℂ := incoming_trivialization_complex_linear E
  let q := incoming_point G y r
  let p := incoming_parameter y r
  let pe := (p.1, Completion.positiveTimeToEndTime p.2)
  let hq : q ∈ e.baseSet := incoming_trivialization_base E y r
  let A := e.continuousLinearEquivAt ℂ q hq
  have hNorm (w : SU2Model) : ‖A.symm w‖ = ‖w‖ := by
    have hIn := congrArg (RCLike.re (K := ℂ)) (E.inner_unitary pe w w)
    have hv : A.symm w = E.inner.symmL ℂ q.val w := by
      rw [show A.symm w = e.symmL ℂ q w from
        congrFun (e.symm_continuousLinearEquivAt_eq hq) w]
      have hA : q.val ∈ E.inner.baseSet := hq
      rw [e.symmL_apply (R := ℂ) hq, E.inner.symmL_apply (R := ℂ) hA]
      apply A.injective
      change (e ⟨q,e.symm q w⟩).2 = (e ⟨q,E.inner.symm q.val w⟩).2
      rw [e.apply_mk_symm hq]
      change w = (E.inner ⟨q.val,E.inner.symm q.val w⟩).2
      rw [E.inner.apply_mk_symm hA]
    rw [hv]
    rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at hIn
    apply le_antisymm
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hIn.le
    · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hIn.ge
  let B : SU2Model ≃ₗᵢ[ℂ] E.Fiber q := ⟨A.symm.toLinearEquiv,hNorm⟩
  refine ⟨B.symm, ?_⟩
  intro w
  change A w = (e (⟨q,w⟩ : OriginalTotal E)).2
  calc
    A w = e.continuousLinearMapAt ℂ q w :=
      congrFun (Bundle.Trivialization.coe_continuousLinearEquivAt_eq e hq) w
    _ = _ := e.continuousLinearMapAt_apply_of_mem ℂ hq w

private theorem incoming_smooth_section_time_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (s : ASDConfiguration.Section S.bundle) (hs : ASDConfiguration.SmoothSection S.bundle s)
    (y : Incoming K) (r : ℝ) (hr : 1 < r) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := incoming_point S.completion y r
    let z := incoming_parameter y r
    let h := incoming_parameter_off S.completion y r
    let v := ASDGeometry.endVector S.completion false z h (0,1)
    HasDerivAt (fun t => ASDReference.endCoefficient S.bundle false
      (incoming_point S.completion y t) (s (incoming_point S.completion y t)))
      (ASDReference.endCoefficient S.bundle false q (S.reference.val.val s q v)) r := by
  classical
  let G := S.completion
  let E := S.bundle
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := original_fiber_smooth E
  let e := incoming_trivialization E
  letI : MemTrivializationAtlas e := incoming_trivialization_atlas E
  intro q z h v
  let zPath := incoming_parameter y
  let g := ASDGeometry.openEndMap (d := disk) false
  let Q (p : UnitS3 × Completion.PositiveTime) : P :=
    if hp : g p ∉ range (Completion.surfaceMap disk) then ASDGeometry.endPoint G false p hp else q
  have hq : Q z = q := dite_eq_left h
  have hg : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ g := G.innerOpenEnd_immersion.contMDiff
  have hZ : ∀ᶠ p in 𝓝 z, g p ∉ range (Completion.surfaceMap disk) :=
    ((hg z).continuousAt) (G.complementOpen.isOpen.mem_nhds h)
  have hQ : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ Q z := by
    apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen _ _).mp
    apply (hg z).congr_of_eventuallyEq
    filter_upwards [hZ] with p hp
    change (Q p).val = g p
    rw [show Q p = ASDGeometry.endPoint G false p hp from dite_eq_left hp]
    rfl
  let read (p : P) := (e (⟨p,s p⟩ : OriginalTotal E)).2
  have hmem : (⟨q,s q⟩ : OriginalTotal E) ∈ e.source :=
    e.mem_source.mpr (incoming_trivialization_base E y r)
  have hread : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2Model) ∞ read q :=
    ((e.contMDiffAt_iff (IM := 𝓡 4) (n := ∞)
      (f := fun p : P => (⟨p,s p⟩ : OriginalTotal E)) (x₀ := q) hmem).mp (hs q)).2
  let φ := ASDReference.endSection E false s
  have hEnd : ContMDiffAt Completion.ambientEndModel 𝓘(ℝ,SU2Model) ∞ φ z := by
    apply (hread.comp_of_eq hQ hq).congr_of_eventuallyEq
    filter_upwards [hZ] with p hp
    change ASDReference.endSection E false s p = read (Q p)
    rw [ASDReference.endSection,dite_eq_left hp,
      show Q p = ASDGeometry.endPoint G false p hp from dite_eq_left hp]
    rfl
  have hpath := incoming_parameter_has_mfderiv y (zero_lt_one.trans hr)
  have hstage := hEnd.mdifferentiableAt (by simp)
  have hDf := (hstage.comp r hpath.mdifferentiableAt).differentiableAt.hasDerivAt
  have hc := mvfderiv_comp_apply r hstage hpath.mdifferentiableAt (1 : ℝ)
  rw [hpath.mfderiv, mvfderiv_eq_fderiv] at hc
  change deriv (φ ∘ zPath) r = mvfderiv Completion.ambientEndModel φ z (0,1) at hc
  have htime : 1 < z.2.val := by
    change 1 < (positive_time_lift r).val
    rwa [positive_time_lift_value (zero_lt_one.trans hr)]
  have href := hGeom.ends false s hs z htime h (0,1)
  have hzero : ASDGeometry.endSpatialVector G false z h (0,1) = 0 := map_zero _
  have href' : ASDReference.endCoefficient E false q (S.reference.val.val s q v) =
      mvfderiv Completion.ambientEndModel φ z (0,1) := by
    rw [hzero, map_zero] at href
    have hLP : WithLp.toLp 2 (fun _ : Fin 2 => (0 : ℂ)) = (0 : SU2Model) := rfl
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at href
    rw [hLP, add_zero] at href
    exact href
  rw [hc, ← href'] at hDf
  apply hDf.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    change ASDReference.endCoefficient E false (incoming_point G y t) (s (incoming_point G y t)) =
      ASDReference.endSection E false s (incoming_parameter y t)
    rw [ASDReference.endSection,dite_eq_left (incoming_parameter_off G y t)]
    rfl

private def incoming_framed_operator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (A : E.Fiber q →L[ℂ] E.Fiber q) : SU2Model →L[ℂ] SU2Model := by
  let e := incoming_trivialization E
  letI : e.IsLinear ℂ := incoming_trivialization_complex_linear E
  exact (e.continuousLinearMapAt ℂ q).comp (A.comp (e.symmL ℂ q))

private theorem incoming_framed_operator_apply
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (q : ASDGeometry.Complement G)
    (hq : q ∈ (incoming_trivialization E).baseSet)
    (A : E.Fiber q →L[ℂ] E.Fiber q) (w : SU2Model) :
    incoming_framed_operator E q A w =
      ASDReference.endCoefficient E false q (A ((incoming_trivialization E).symm q w)) := by
  let e := incoming_trivialization E
  letI : e.IsLinear ℂ := incoming_trivialization_complex_linear E
  change e.continuousLinearMapAt ℂ q (A (e.symmL ℂ q w)) = (e ⟨q,A (e.symm q w)⟩).2
  rw [e.symmL_apply (R := ℂ) hq, e.continuousLinearMapAt_apply_of_mem ℂ hq]

private theorem incoming_framed_gauge_continuous
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (u : ContinuousGauge E) (r : ℝ) (w : SU2Model) :
    Continuous (fun y : Incoming K =>
      incoming_framed_operator E (incoming_point G y r) (u.map (incoming_point G y r)).toContinuousLinearMap w) := by
  let e := incoming_trivialization E
  let q := fun y : Incoming K => incoming_point G y r
  have hq := incoming_point_continuous_in_space G r
  have hbase (y : Incoming K) : q y ∈ e.baseSet := incoming_trivialization_base E y r
  let s (x : ASDGeometry.Complement G) : OriginalTotal E := ⟨x,e.symm x w⟩
  have hs : Continuous (s ∘ q) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have he := (e.continuousAt_symm_prodMk_left (v := w) (hbase y)).congr_of_eventuallyEq (by
      filter_upwards [e.open_baseSet.mem_nhds (hbase y)] with x hx
      exact e.mk_symm hx w)
    exact he.comp hq.continuousAt
  let f := fun p : OriginalTotal E => (⟨p.proj,u.map p.proj p.snd⟩ : OriginalTotal E)
  have hf : Continuous (f ∘ s ∘ q) := u.continuous.comp hs
  have hF : Continuous (fun y => (e (f (s (q y)))).2) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hmem : f (s (q y)) ∈ e.source := e.mem_source.mpr (hbase y)
    have he : ContinuousAt (fun p : OriginalTotal E => e p) (f (s (q y))) :=
      e.continuousAt hmem
    have hc : ContinuousAt (fun y : Incoming K => f (s (q y))) y := hf.continuousAt
    exact (ContinuousAt.comp'
      (f := fun y : Incoming K => f (s (q y))) (g := fun p : OriginalTotal E => e p) he hc).snd
  convert hF using 1
  funext y
  exact incoming_framed_operator_apply E (q y) (hbase y) _ w

private theorem incoming_frame_column_time_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (y : Incoming K) (r : ℝ) (hr : 1 < r) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let q := incoming_point G y r
    let z := incoming_parameter y r
    let v := ASDGeometry.endVector G false z (incoming_parameter_off G y r) (0,1)
    ∀ (a : P) (ha : q ∈ (trivializationAt F V a).baseSet)
      (i : Fin endCoefficientDimension) (w : SU2Model),
      let b := CovariantWeakSobolev.frameSection F endCoefficientBasis a i
      HasDerivAt (fun t => incoming_framed_operator E (incoming_point G y t)
        (ASDAdjoint.FrobeniusEnd.toEnd _ (b (incoming_point G y t))) w)
        (incoming_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val b q v)) w) r := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI := original_fiber_smooth E
  intro P F V q z v a ha i w b
  let e := incoming_trivialization E
  letI : MemTrivializationAtlas e := incoming_trivialization_atlas E
  let tb := trivializationAt F V a
  let s : ASDConfiguration.Section E := fun p => e.symm p w
  have hq : q ∈ e.baseSet := incoming_trivialization_base E y r
  have hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p => (⟨p,s p⟩ : OriginalTotal E)) e.baseSet := by
    apply (e.contMDiffOn_section_baseSet_iff).mpr
    apply contMDiffOn_const.congr
    intro x hx
    change (e ⟨x,e.symm x w⟩).2 = w
    rw [e.apply_mk_symm hx]
  have hb := EndTensorChartWeakGreen.frameSection_contMDiffOn E H a endCoefficientBasis i
  obtain ⟨sg,hsg,hg⟩ := original_local_smooth_section_has_global_germ
    («F» := SU2Model) (V := E.Fiber) e.baseSet e.open_baseSet q hq s hs
  obtain ⟨bg,hbg,hB⟩ := original_local_smooth_section_has_global_germ
    («F» := F) (V := V) tb.baseSet tb.open_baseSet q ha b hb
  let A : ASDConfiguration.Section E := fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (bg p) (sg p)
  have hA : ASDConfiguration.SmoothSection E A :=
    (H.inclusion_smooth.comp hbg).clm_bundle_apply hsg
  let qr := incoming_point G y
  have hMd := (incoming_point_mdiff_and_unit_velocity G y r (zero_lt_one.trans hr)).1
  have hsgv : S.reference.val.val sg q v = 0 := by
    have h0 := incoming_smooth_section_time_derivative S hGeom sg hsg y r hr
    have hconst : (fun t => ASDReference.endCoefficient E false (qr t) (sg (qr t))) =ᶠ[𝓝 r] fun _ => w := by
      filter_upwards [hMd.continuousAt.eventually hg] with t ht
      rw [ht]
      change (e ⟨qr t,e.symm (qr t) w⟩).2 = w
      rw [e.apply_mk_symm (incoming_trivialization_base E y t)]
    have hEq : ASDReference.endCoefficient E false q (S.reference.val.val sg q v) = 0 :=
      h0.deriv.symm.trans ((hasDerivAt_const r w).congr_of_eventuallyEq hconst).deriv
    obtain ⟨L,hL⟩ := incoming_frame_isometry E y r
    apply L.injective
    calc
      _ = ASDReference.endCoefficient E false q (S.reference.val.val sg q v) := hL _
      _ = 0 := hEq
      _ = L 0 := (map_zero L).symm
  have hCov := S.nativeEnd.property.2 bg sg hbg hsg q v
  change ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val bg q v) (sg q) =
    S.reference.val.val A q v - ASDAdjoint.FrobeniusEnd.toEnd _ (bg q) (S.reference.val.val sg q v) at hCov
  rw [hsgv,map_zero,sub_zero] at hCov
  have hBAe : ∀ᶠ p : P in 𝓝 q, b p = bg p := by
    filter_upwards [hB] with p hp using hp.symm
  have hD := (S.nativeEnd.val.isCovariantDerivativeOn (s := univ)).congr_of_eventuallyEq
    (((hb q ha).contMDiffAt (tb.open_baseSet.mem_nhds ha)).mdifferentiableAt (by simp))
    ((hbg q).mdifferentiableAt (by simp)) univ_mem hBAe
  have hsgq : sg q = s q := hg.self_of_nhds
  rw [← hD,hsgq] at hCov
  have hDeriv : HasDerivAt (fun t => ASDReference.endCoefficient E false (qr t) (A (qr t)))
      (ASDReference.endCoefficient E false q (S.reference.val.val A q v)) r :=
    incoming_smooth_section_time_derivative S hGeom A hA y r hr
  have hFr : incoming_framed_operator E q
      (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val b q v)) w =
    ASDReference.endCoefficient E false q
      (ASDAdjoint.FrobeniusEnd.toEnd _ (S.nativeEnd.val b q v) (s q)) :=
    incoming_framed_operator_apply E q hq _ w
  rw [← hCov, ← hFr] at hDeriv
  apply hDeriv.congr_of_eventuallyEq
  filter_upwards [hMd.continuousAt.eventually hg,hMd.continuousAt.eventually hB] with t ht hbt
  rw [incoming_framed_operator_apply E (qr t) (incoming_trivialization_base E y t)]
  change ASDReference.endCoefficient E false (qr t)
      (ASDAdjoint.FrobeniusEnd.toEnd _ (b (qr t)) (s (qr t))) =
    ASDReference.endCoefficient E false (qr t)
      (ASDAdjoint.FrobeniusEnd.toEnd _ (bg (qr t)) (sg (qr t)))
  rw [ht,hbt]

private theorem same_incoming_gauge_time_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (u : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) →
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E u) dt a i β l z) →
      ∀ (y : Incoming K) (r : ℝ), 1 < r →
      let q := incoming_point G y r
      let z := incoming_parameter y r
      let v := ASDGeometry.endVector G false z (incoming_parameter_off G y r) (0,1)
      ∀ w : SU2Model,
        HasDerivAt (fun t => incoming_framed_operator E (incoming_point G y t)
          (u.map (incoming_point G y t)).toContinuousLinearMap w)
          (incoming_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v))) w) r := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β u dt f hCont hPartial y r hr q z v w
  let e := extChartAt (𝓡 4) q
  let t := trivializationAt F V q
  let B := EuclideanSpace.basisFun (Fin 4) ℝ
  let ξ := e q
  have hqs : q ∈ e.source := mem_extChartAt_source q
  have hqt : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt F V q
  have hx : ξ ∈ O q := ⟨e.map_source hqs, by
    change e.symm ξ ∈ t.baseSet; rw [e.left_inv hqs]; exact hqt⟩
  let ray := incoming_point G y
  let hRay := incoming_point_mdiff_and_unit_velocity G y r (zero_lt_one.trans hr)
  have hChart : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) e q :=
    mdifferentiableAt_extChartAt (mem_chart_source (Model 4) q)
  let v' := mvfderiv (𝓡 4) e q v
  have hv' : HasDerivAt (e ∘ ray) v' r := by
    have hd := (hChart.comp r hRay.1).differentiableAt.hasDerivAt
    have he := mvfderiv_comp_apply r hChart hRay.1 (1 : ℝ)
    rw [hRay.2,mvfderiv_eq_fderiv] at he
    convert hd using 1
    exact he.symm
  let Φ (j : Fin endCoefficientDimension) (s : ℝ) := f q j (e (ray s))
  let Φ' (j : Fin endCoefficientDimension) := fderiv ℝ (f q j) ξ v'
  have hΦ (j : Fin endCoefficientDimension) : HasDerivAt (Φ j) (Φ' j) r := by
    have hf := ((hCont q j ξ hx).contDiffAt
      ((EndTensorChartWeakGreen.chartDomain_isOpen E H q).mem_nhds hx)).differentiableAt (by simp)
    exact hf.hasFDerivAt.comp_hasDerivAt r hv'
  let X (j : Fin endCoefficientDimension) (p : P) : V p := CovariantWeakSobolev.frameSection F b q j p
  let D (j : Fin endCoefficientDimension) := S.nativeEnd.val (X j) q
  let Ψ (j : Fin endCoefficientDimension) (s : ℝ) :=
    incoming_framed_operator E (ray s) (ASDAdjoint.FrobeniusEnd.toEnd _ (X j (ray s))) w
  let Ψ' (j : Fin endCoefficientDimension) :=
    incoming_framed_operator E q (ASDAdjoint.FrobeniusEnd.toEnd _ (D j v)) w
  have hΨ (j : Fin endCoefficientDimension) : HasDerivAt (Ψ j) (Ψ' j) r :=
    incoming_frame_column_time_derivative S hGeom y r hr q hqt j w
  let C (s : ℝ) := ∑ j : Fin endCoefficientDimension, Φ j s • Ψ j s
  have hC : HasDerivAt C
      (∑ j : Fin endCoefficientDimension, (Φ j r • Ψ' j + Φ' j • Ψ j r)) r := by
    apply HasDerivAt.fun_sum
    intro j _
    exact (hΦ j).smul (hΨ j)
  let L := t.continuousLinearEquivAt ℝ q hqt
  let repr := b.repr
  have hFrame (j : Fin endCoefficientDimension) : L (X j q) = b j := by
    change (t ⟨q,t.symm q (b j)⟩).2 = b j
    rw [t.apply_mk_symm hqt]
  let W := FiberBundle.extend (Model 4) v
  let a (i : Fin 4) := B.toBasis.repr v' i
  let Y (i : Fin 4) := nativeChartCoordinateField (𝓡 4) q (B i) q
  have hW : W q = v := FiberBundle.extend_apply_self _ _
  have hξinv : (extChartAt (𝓡 4) q).symm ξ = q := extChartAt_to_inv q
  have hV : ∑ i : Fin 4, a i • Y i = v := by
    have h := (nativeFrame_eventually_reconstruct q W).self_of_nhds
    have hCV : chartVector q W ξ = v' := by
      dsimp only [chartVector]
      rw [hξinv, hW]
      rfl
    have ha (i : Fin 4) : (chartVector q W ξ) i = a i := by
      rw [hCV]
      rfl
    change W q = ∑ i : Fin 4, (chartVector q W ξ) i • Y i at h
    rw [hW] at h
    simp only [ha] at h
    exact h.symm
  have hDt (i : Fin 4) (l : Fin endCoefficientDimension) :
      repr (L (dt q (fun _ => Y i))) l =
        fderiv ℝ (f q l) ξ (B i) +
          ∑ j : Fin endCoefficientDimension, repr (L (D j (Y i))) l * Φ j r := by
    have h := hPartial q ξ hx i l
    have hY' : chartFrame q ξ i = Y i := by
      have hh := nativeChartCoordinateField_inverseChart (𝓡 4) q (B i) hx.1
      change nativeChartCoordinateField (𝓡 4) q (B i) ((extChartAt (𝓡 4) q).symm ξ) =
        chartFrame q ξ i at hh
      rw [hξinv] at hh
      exact hh.symm
    have hY : (fun k : Fin 1 => chartFrame q ξ (Fin.cases i β k)) = fun _ => Y i := by
      funext k
      rw [Subsingleton.elim k 0]
      exact hY'
    simp only [CovariantWeakSobolev.weakPartialCoefficient, Finset.univ_eq_empty (α := Fin 0),
      Finset.sum_empty, add_zero, CovariantWeakSobolev.tensorCoefficient,
      CovariantWeakSobolev.connectionCoefficient, hY, hY'] at h
    let a0 (p : P) : ℝ := b.repr (t ⟨p,dt p (fun _ => Y i)⟩).2 l
    let conn (j : Fin endCoefficientDimension) (p : P) : ℝ :=
      b.repr (t ⟨p,S.nativeEnd.val (X j) p (Y i)⟩).2 l
    change fderiv ℝ (f q l) ξ (B i) =
      a0 ((extChartAt (𝓡 4) q).symm ξ) - ∑ j : Fin endCoefficientDimension,
        conn j ((extChartAt (𝓡 4) q).symm ξ) * f q j ξ at h
    rw [hξinv] at h
    change a0 q = fderiv ℝ (f q l) ξ (B i) +
      ∑ j : Fin endCoefficientDimension, conn j q * f q j ξ
    exact eq_add_of_sub_eq h.symm
  have hVec : dt q (fun _ => v) =
      ∑ j : Fin endCoefficientDimension, (Φ j r • D j v + Φ' j • X j q) := by
    let dtL : Model 4 →L[ℝ] V q :=
      continuousMultilinearCurryFin1 ℝ (Model 4) (V q) (show Model 4 [×1]→L[ℝ] V q from dt q)
    apply L.injective
    apply b.repr.injective
    ext l
    have hld (j : Fin endCoefficientDimension) :
        repr (L (D j v)) l = ∑ i : Fin 4, a i * repr (L (D j (Y i))) l := by
      conv_lhs => rw [← hV]
      simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    have hlt : repr (L (dt q (fun _ => v))) l =
        ∑ i : Fin 4, a i * repr (L (dt q (fun _ => Y i))) l := by
      change repr (L (dtL v)) l = ∑ i : Fin 4, a i * repr (L (dtL (Y i))) l
      conv_lhs => rw [← hV]
      simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
    have hlin : ∑ i : Fin 4, a i * fderiv ℝ (f q l) ξ (B i) = Φ' l := by
      calc
        _ = fderiv ℝ (f q l) ξ (∑ i : Fin 4, a i • B i) := by simp [map_sum,map_smul]
        _ = _ := by
          have hsum : (∑ i : Fin 4, a i • B i) = v' := B.toBasis.sum_repr v'
          rw [hsum]
    simp only [map_sum,map_add,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
      Finsupp.add_apply,smul_eq_mul,hFrame,Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change repr (L (dt q (fun _ => v))) l =
      (∑ j : Fin endCoefficientDimension, Φ j r * repr (L (D j v)) l) + Φ' l
    rw [hlt]
    simp_rw [hDt,mul_add,Finset.mul_sum]
    rw [Finset.sum_add_distrib,hlin,Finset.sum_comm]
    simp_rw [hld,Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  let frame := incoming_trivialization E
  letI : frame.IsLinear ℂ := incoming_trivialization_complex_linear E
  let J (p : P) (T : V p) := incoming_framed_operator E p (ASDAdjoint.FrobeniusEnd.toEnd _ T) w
  have hJ (p : P) : ∃ L : V p →ₗ[ℝ] SU2Model, ∀ T, L T = J p T := by
    refine ⟨((frame.continuousLinearMapAt ℂ p).comp
      ((ContinuousLinearMap.apply ℂ (E.Fiber p) (frame.symmL ℂ p w)).comp
        (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber p)).toContinuousLinearMap)).toLinearMap.restrictScalars ℝ,
      fun T => rfl⟩
  choose jLinear hj using hJ
  have hDval : J q (dt q (fun _ => v)) =
      ∑ j : Fin endCoefficientDimension, (Φ j r • Ψ' j + Φ' j • Ψ j r) := by
    rw [← hj q, hVec, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [(jLinear q).map_add, (jLinear q).map_smul, (jLinear q).map_smul]
    rw [hj q (D j v), hj q (X j q)]
  rw [← hDval] at hC
  apply hC.congr_of_eventuallyEq
  have hOpen : IsOpen (e.source ∩ t.baseSet) := (isOpen_extChartAt_source q).inter t.open_baseSet
  filter_upwards [hRay.1.continuousAt (hOpen.mem_nhds ⟨hqs,hqt⟩)] with s hs
  let p := ray s
  let A : V p := (u.map p).toContinuousLinearMap
  let Lp := t.continuousLinearEquivAt ℝ p hs.2
  have hPinv : (extChartAt (𝓡 4) q).symm (e (ray s)) = p := e.left_inv hs.1
  have hGauge (p' : P) (vs : Fin 0 → TangentSpace (𝓡 4) p') :
      gaugeTensor E u p' vs = (show V p' from (u.map p').toContinuousLinearMap) := rfl
  have hΦrepr (j : Fin endCoefficientDimension) : Φ j s = b.repr (Lp A) j := by
    change CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) q β j (e (ray s)) = _
    simp only [CovariantWeakSobolev.tensorCoefficient, hGauge]
    let value (x : P) : ℝ := b.repr (t ⟨x, (u.map x).toContinuousLinearMap⟩).2 j
    change value ((extChartAt (𝓡 4) q).symm (e (ray s))) = value p
    exact congrArg value hPinv
  have hX (j : Fin endCoefficientDimension) : X j p = Lp.symm (b j) := by
    apply Lp.injective
    rw [Lp.apply_symm_apply]
    change (t ⟨p,t.symm p (b j)⟩).2 = b j
    rw [t.apply_mk_symm hs.2]
  have hA : A = ∑ j : Fin endCoefficientDimension, Φ j s • X j p := by
    apply Lp.injective
    rw [map_sum]
    simp only [map_smul, hX, Lp.apply_symm_apply, hΦrepr]
    exact (b.sum_repr _).symm
  change J p A = ∑ j, Φ j s • J p (X j p)
  calc
    J p A = jLinear p A := (hj p A).symm
    _ = jLinear p (∑ j : Fin endCoefficientDimension, Φ j s • X j p) :=
      congrArg (jLinear p) hA
    _ = ∑ j : Fin endCoefficientDimension, jLinear p (Φ j s • X j p) :=
      map_sum (jLinear p) (fun j => Φ j s • X j p) Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [(jLinear p).map_smul, hj p (X j p)]

private theorem original_incoming_limit_from_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
    (hEnd : S.EndWeightConditions (fun e => e = false)) :
    let G := S.completion
    let E := S.bundle
    let H := S.endGeometry
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    let P := ASDGeometry.Complement G
    let F := EndModel
    let V := EndFiber E
    let b := endCoefficientBasis
    let g := S.metricData.metric
    let O := CovariantWeakSobolev.chartDomain (n := 4) F (V := V)
    let β : Fin 0 → Fin 4 := Fin.elim0
    ∀ (u : ContinuousGauge E) (dt : CovariantSobolev.Tensor (n := 4) (V := V) 1),
      let f := fun a l => CovariantWeakSobolev.tensorCoefficient F b (gaugeTensor E u) a β l
      (∀ a l, ContDiffOn ℝ 1 (f a l) (O a)) →
      (∀ (a : P) (z : Model 4), z ∈ O a → ∀ i l,
        fderiv ℝ (f a l) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
          CovariantWeakSobolev.weakPartialCoefficient F g S.nativeEnd.val b (gaugeTensor E u) dt a i β l z) →
      ∀ c : ℝ, 0 ≤ c →
      (∀ (q : P) (v : TangentSpace (𝓡 4) q) (w : E.Fiber q),
        ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
          c * S.weight q * Real.sqrt (g.tensor q v v) * ‖w‖) →
      ∃ (lim : Incoming K → SU2Model ≃ₗᵢ[ℂ] SU2Model),
        (∀ w : SU2Model, Continuous (fun y => lim y w)) ∧
        ∀ (z : UnitS3 × Completion.PositiveTime) (hz : 1 < z.2.val)
          (hoff : ASDGeometry.openEndMap (d := disk) false z ∉ Set.range (Completion.surfaceMap disk)),
          let q := ASDGeometry.endPoint G false z hoff
          ∀ w : E.Fiber q,
            ‖ASDReference.endCoefficient E false q (u.map q w) -
                lim (ASDGeometry.endBoundaryPoint G false z hoff)
                  (ASDReference.endCoefficient E false q w)‖ ≤
              (c / S.delta false) * Real.exp (-S.delta false * z.2.val) *
                ‖ASDReference.endCoefficient E false q w‖ := by
  classical
  intro G E H
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro P F V b g O β u dt f hC hF c hc hB
  let e := incoming_trivialization E
  have hδ := hEnd.1.2.2.1 false rfl
  let vel (y : Incoming K) (r : ℝ) :=
    ASDGeometry.endVector G false (incoming_parameter y r) (incoming_parameter_off G y r) (0,1)
  let U (y : Incoming K) (r : ℝ) :=
    incoming_framed_operator E (incoming_point G y r) (u.map (incoming_point G y r)).toContinuousLinearMap
  let D (y : Incoming K) (r : ℝ) :=
    incoming_framed_operator E (incoming_point G y r)
      (ASDAdjoint.FrobeniusEnd.toEnd _ (dt (incoming_point G y r) (fun _ => vel y r)))
  have frame_const (y : Incoming K) (r : ℝ) :
      ∃ L : E.Fiber (incoming_point G y r) ≃ₗᵢ[ℂ] SU2Model,
        (∀ w, L w = ASDReference.endCoefficient E false (incoming_point G y r) w) ∧
        ∀ w, e.symm (incoming_point G y r) w = L.symm w := by
    obtain ⟨L,hL⟩ := incoming_frame_isometry E y r
    refine ⟨L,hL,?_⟩
    intro w
    apply L.injective
    rw [L.apply_symm_apply,hL]
    change (e ⟨incoming_point G y r,e.symm (incoming_point G y r) w⟩).2 = w
    rw [e.apply_mk_symm (incoming_trivialization_base E y r)]
  have hU (y : Incoming K) (r : ℝ) (hr : 1 < r) (w : SU2Model) : ‖U y r w‖ = ‖w‖ := by
    obtain ⟨L,hL,hBack⟩ := frame_const y r
    dsimp only [U]
    rw [incoming_framed_operator_apply E _ (incoming_trivialization_base E y r)]
    change ‖ASDReference.endCoefficient E false (incoming_point G y r)
      (u.map (incoming_point G y r) (e.symm (incoming_point G y r) w))‖ = ‖w‖
    rw [← hL, L.norm_map, actual_gauge_norm E u, hBack, L.symm.norm_map]
  have hTime (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      1 < (incoming_parameter y r).2.val := by
    change 1 < (positive_time_lift r).val
    rwa [positive_time_lift_value (zero_lt_one.trans hr)]
  have hW (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      S.weight (incoming_point G y r) = Real.exp (-S.delta false * r) := by
    have h := hEnd.1.2.2.2 false (incoming_parameter y r) (hTime y r hr)
      (incoming_parameter_off G y r)
    split at h
    · have hrEq : (incoming_parameter y r).2.val = r := positive_time_lift_value (zero_lt_one.trans hr)
      rw [hrEq] at h
      exact h
    · rename_i hf
      exact (hf rfl).elim
  have hMetric (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      g.tensor (incoming_point G y r) (vel y r) (vel y r) = 1 := by
    let z := incoming_parameter y r
    let hp := incoming_parameter_off G y r
    have h := hGeom.metric.2.2 false z (hTime y r hr) hp (0,1) (0,1)
    have hz : ASDGeometry.endSpatialVector G false z hp (0,1) = 0 := map_zero _
    have hzero := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner_smul_left
      (ASDGeometry.endKnot (K := K) false) (ν : ℝ) 0 (ASDGeometry.endBoundaryPoint G false z hp) 0 0
    have hzero' : KnotHolonomy.Dots.Development.SphereIntegration.patchedConeInner
        (ASDGeometry.endKnot (K := K) false) (ν : ℝ) (ASDGeometry.endBoundaryPoint G false z hp) 0 0 = 0 := by
      simpa only [zero_smul,zero_mul] using hzero
    rw [hz,hzero'] at h
    exact h.trans (by norm_num)
  have hD (y : Incoming K) (r : ℝ) (hr : 1 < r) (w : SU2Model) :
      ‖D y r w‖ ≤ c * Real.exp (-S.delta false * r) * ‖w‖ := by
    obtain ⟨L,hL,hBack⟩ := frame_const y r
    dsimp only [D]
    rw [incoming_framed_operator_apply E _ (incoming_trivialization_base E y r),← hL,L.norm_map,hBack]
    have hh := hB (incoming_point G y r) (vel y r) (L.symm w)
    rwa [hW y r hr,hMetric y r hr,Real.sqrt_one,mul_one,L.symm.norm_map] at hh
  obtain ⟨lim,hLim,hErr⟩ := complete_incoming_frame U D hc hδ
    (fun r _ w => incoming_framed_gauge_continuous E u r w) hU
    (same_incoming_gauge_time_derivative S hGeom u dt hC hF) hD
  refine ⟨lim,hLim,?_⟩
  have hLink (y : Incoming K) (r : ℝ) (hr : 1 < r) :
      let q := incoming_point G y r
      ∀ w : E.Fiber q,
        ‖ASDReference.endCoefficient E false q (u.map q w) -
            lim y (ASDReference.endCoefficient E false q w)‖ ≤
          (c / S.delta false) * Real.exp (-S.delta false * r) *
            ‖ASDReference.endCoefficient E false q w‖ := by
    intro q w
    obtain ⟨L,hL,hBack⟩ := frame_const y r
    have h := hErr y r hr (L w)
    dsimp only [U] at h
    rw [incoming_framed_operator_apply E _ (incoming_trivialization_base E y r),hBack,
      L.symm_apply_apply,hL] at h
    exact h
  intro z hz hoff
  let y := ASDGeometry.endBoundaryPoint G false z hoff
  have hzEq : incoming_parameter y z.2.val = z :=
    Prod.ext rfl (Subtype.ext (positive_time_lift_value (zero_lt_one.trans hz)))
  have hqEq : incoming_point G y z.2.val = ASDGeometry.endPoint G false z hoff := by
    apply Subtype.ext
    exact congrArg (ASDGeometry.openEndMap (d := disk) false) hzEq
  have hb := hLink y z.2.val hz
  dsimp only at hb
  rw [hqEq] at hb
  exact hb

theorem the_same_original_intertwining_gauge_has_its_weighted_first_derivative_and_incoming_limit :
    exactType.{u} := by
  classical
  intro K disk ν omega S G P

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
  letI := G.ambientT2
  letI : BorelSpace P := ⟨rfl⟩

  intro E J g Aref Dref μ H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro F V Tan TanMap EndMap hGeom hTan hEndMeas hEnd m first Tensor WW PHigh PLow Gauge gm inter
    RW EndR zeta abc ad AdV frameD frameA go WJet X hX enc q₀
  obtain ⟨read,C,hC,hRead,hChart,hBound⟩ := actual_high_oneForm_read S hGeom hEnd X hX q₀
  refine ⟨read,C,hC,hRead,hChart,hBound,?_⟩
  intro a0 aRef haRef hRef readChart incl hReadChart hIncl
  let b := ASDDomains.coefficientBasis
  let Z (T : Tensor 1) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hUnique (T U : Tensor 1) (he : Z T =ᵐ[μ] Z U) : ∀ᵐ q ∂μ, T q = U q := by
    filter_upwards [he] with q hq
    exact equal_tensor_of_native_readout ad g b T U q hq
  have hReadSame : ∀ x, ∀ᵐ q ∂μ, read x q = readChart x q :=
    fun x => hUnique _ _ ((hRead x).trans (hReadChart x).symm)
  have hRefChart (a : P) (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension) :
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b aRef a j l) (frameA a) :=
    continuous_adjoint_coefficient_of_smooth E J aRef haRef a j l
  have hrefEq : read a0 = aRef :=
    pointwise_eq_of_continuous_adjoint_reads S hGeom _ _ (hChart a0) hRefChart
      (hUnique _ _ ((hRead a0).trans hRef.symm))
  have hFullChart (x : X) (a : P) (j : Fin 1 → Fin 4) (l : Fin ASDDomains.coefficientDimension) :
      ContinuousOn (CovariantWeakSobolev.tensorCoefficient ad b (aRef+read x) a j l) (frameA a) :=
    adjoint_coefficient_add_continuous E J aRef (read x) a j l (hRefChart a j l) (hChart x a j l)
  have hFullBound (x : X) (q : P) (v : Tan q) (w : E.Fiber q) :
      ‖ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w‖ ≤
        C * S.weight q * (‖a0‖ + ‖x‖) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
    let I := ASDAdjoint.AdjointFiber.endInclusion (E.Fiber q)
    have he : ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w =
        ASDAdjoint.AdjointFiber.toEnd _ (read a0 q (fun _ => v)) w +
        ASDAdjoint.AdjointFiber.toEnd _ (read x q (fun _ => v)) w := by
      rw [← hrefEq]
      change I ((read a0 q + read x q) (fun _ => v)) w = I (read a0 q (fun _ => v)) w + I (read x q (fun _ => v)) w
      simp only [add_apply,map_add]
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add (hBound a0 q v w) (hBound x q v w)).trans_eq (by ring))
  refine ⟨hReadSame,?_⟩
  intro x y u hu
  obtain ⟨a₁,a₂,T,h₁,h₂,hJet,hm,hInter⟩ := hu
  have h1 : ∀ᵐ q ∂μ, a₁ q = (aRef+read x) q := by
    filter_upwards [hUnique _ _ (h₁.trans (hIncl x).symm),hReadSame x] with q hq hx
    rw [hq]
    change aRef q + readChart x q = aRef q + read x q
    rw [hx]
  have h2 : ∀ᵐ q ∂μ, a₂ q = (aRef+read y) q := by
    filter_upwards [hUnique _ _ (h₂.trans (hIncl y).symm),hReadSame y] with q hq hy
    rw [hq]
    change aRef q + readChart y q = aRef q + read y q
    rw [hy]
  let U := gm u
  let dt := intertwining_first_tensor E U (aRef+read x) (aRef+read y)
  have hPoint (q : P) (v : Tan q) (w : E.Fiber q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w =
        U.map q (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w) -
        ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) (U.map q w) :=
    intertwining_first_tensor_apply E U _ _ q v w
  have hAE : ∀ᵐ q ∂μ, dt q = T first q := by
    filter_upwards [h1,h2,hInter hm] with q hx hy hq
    apply ContinuousMultilinearMap.ext
    intro vs
    have hv : vs = fun _ => vs 0 := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [hv]
    apply (ASDAdjoint.FrobeniusEnd.operatorLinearEquiv (E.Fiber q)).injective
    ext w
    change ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => vs 0)) w =
      ASDAdjoint.FrobeniusEnd.toEnd _ (T first q (fun _ => vs 0)) w
    rw [hPoint]
    have h := hq (vs 0) w
    rw [hx,hy] at h
    exact (eq_sub_of_add_eq h).symm
  have hWeak : CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val abc (zeta U) (T first) := by
    let j : Fin m := ⟨0,hm⟩
    have h := hJet.2.1 j
    change CovariantWeakSobolev.WeakCovariantDerivative F g S.nativeEnd.val abc (T 0) (T first) at h
    rw [hJet.1] at h
    exact h
  have hDT := first_intertwining_coefficient_continuous E J H U _ _ (hFullChart x) (hFullChart y)
  obtain ⟨hC1,hFDeriv⟩ := regularity_of_same_first_end_tensor E H g μ hGeom.volume Aref S.nativeEnd
    U (T first) dt hWeak hAE hDT
  have hDTBound (q : P) (v : Tan q) (w : E.Fiber q) :
      ‖ASDAdjoint.FrobeniusEnd.toEnd _ (dt q (fun _ => v)) w‖ ≤
        C * S.weight q * (2 * ‖a0‖ + ‖x‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
    rw [hPoint]
    calc
      _ ≤ ‖U.map q (ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read x) q (fun _ => v)) w)‖ +
          ‖ASDAdjoint.AdjointFiber.toEnd _ ((aRef+read y) q (fun _ => v)) (U.map q w)‖ :=
        norm_sub_le _ _
      _ ≤ C * S.weight q * (‖a0‖ + ‖x‖) * Real.sqrt (g.tensor q v v) * ‖w‖ +
          C * S.weight q * (‖a0‖ + ‖y‖) * Real.sqrt (g.tensor q v v) * ‖w‖ := by
        rw [actual_gauge_norm E U]
        apply add_le_add (hFullBound x q v w)
        simpa only [actual_gauge_norm E U] using hFullBound y q v (U.map q w)
      _ = _ := by ring
  refine ⟨T,dt,hJet,hAE,hC1,hFDeriv,hPoint,hDTBound,?_⟩
  let L := 2 * ‖a0‖ + ‖x‖ + ‖y‖
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨lim,hLim,hTail⟩ := original_incoming_limit_from_derivative S hGeom hEnd U dt hC1 hFDeriv
    (C * L) (mul_nonneg hC.le hL) (fun q v w => (hDTBound q v w).trans_eq (by dsimp only [L]; ring))
  refine ⟨lim,hLim,?_⟩
  intro z hz hoff q w
  have ht := hTail z hz hoff w
  exact ht.trans_eq (by dsimp only [L]; ring)

end KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasItsWeightedDerivativeAndIncomingLimit
