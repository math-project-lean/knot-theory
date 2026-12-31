import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualNativeGraphHasItsActualCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm

noncomputable section
open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets

universe u

def ExpectedWholeB2295 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let μ := S.measure;
  let g := S.metricData.metric;
  let F := ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ;
  let tensor := fun (β : F) (q : P) => (β q).toContinuousMultilinearMap;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  let e := fun q (i : Fin 4) => CovariantSobolev.metricFrame g q i;
  let readZero := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 6 => β q ![e q (ASDGeometry.pairFirst i),
      e q (ASDGeometry.pairSecond i)]) : EuclideanSpace ℝ (Fin 6));
  let readOne := fun (β : F) (q : P) =>
    (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
      CovariantSobolev.jetAt ℝ g Dref (tensor β) 1 q
        ![e q i.1,e q i.2.1,e q i.2.2]) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4));
  S.GeometryConditions → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (C : Set P) (β : F), IsCompact C →
    CovariantSobolev.SmoothTensor ℝ (tensor β) →
    (∀ q : P, q ∉ C → β q = 0) →
    IsCompact ((fun q : P => (q.val : M)) '' C) ∧ μ C < ⊤ ∧
    (∀ q : P, q ∉ C → readZero β q = 0 ∧ readOne β q = 0) ∧
    Measurable (readZero β) ∧ Measurable (readOne β) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖readZero β q‖ + ‖readOne β q‖ ≤ B) ∧
    MemLp (readZero β) 2 μ ∧ MemLp (readOne β) 2 μ


open Filter CovariantSobolev
open KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
open KnotHolonomy.ProofExecution20261113

local notation "E4" => Model 4

private theorem scalar_tensor_eval_expanded {W : Type u}
    [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W] {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => W) ℝ)
    (e : Fin 4 → W) (v : Fin p → W) (c : Fin p → Fin 4 → ℝ)
    (hc : ∀ i, v i = ∑ j, c i j • e j) :
    T v = ∑ b : Fin p → Fin 4, (∏ i, c i (b i)) * T (fun i => e (b i)) := by
  rw [show v = fun i => ∑ j, c i j • e j from funext hc,
    T.map_sum (fun i j => c i j • e j)]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [smul_eq_mul] using T.map_smul_univ (fun i => c i (b i)) (fun i => e (b i))

section ScalarFirstJet

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

local notation "ScTensor" => CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial M ℝ)
local notation "D₀" => trivialNativeCovariantDerivative (M := M) (𝓡 4) ℝ

set_option maxHeartbeats 1100000 in
private theorem scalar_tensor_evaluation_in_chart {p : ℕ}
    (T : ScTensor p) (hT : SmoothTensor ℝ T) (a : M)
    (Y : Fin p → VectorField (n := 4) (M := M))
    (hY : ∀ j, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 4) M)) (extChartAt (𝓡 4) a).source) :
    ContDiffOn ℝ ∞ (fun z : E4 =>
      T ((extChartAt (𝓡 4) a).symm z) (fun j => Y j ((extChartAt (𝓡 4) a).symm z)))
      (extChartAt (𝓡 4) a).target := by
  let e := extChartAt (𝓡 4) a
  let term (b : Fin p → Fin 4) (z : E4) :=
    (∏ i, (chartVector a (Y i) z) (b i)) * T (e.symm z) (fun i => chartFrame a z (b i))
  have hCoord (i : Fin p) (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun z : E4 => (chartVector a (Y i) z) j) e.target := by
    intro z hz
    have hChart := chartVector_smoothAt a (Y i) e.source
      (isOpen_extChartAt_source a) (hY i) hz (e.map_target hz)
    let L : E4 →L[ℝ] ℝ := EuclideanSpace.proj j
    exact (L.contDiff.contDiffAt.comp z hChart).contDiffWithinAt
  have hTerm (b : Fin p → Fin 4) : ContDiffOn ℝ ∞ (term b) e.target := by
    have hProd : ContDiffOn ℝ ∞ (fun z => ∏ i, (chartVector a (Y i) z) (b i)) e.target :=
      contDiffOn_prod (fun i _ => hCoord i (b i))
    have hVal := (original_smooth_iff_chart ℝ T).mp hT a b
    exact hProd.mul hVal
  have hSum : ContDiffOn ℝ ∞ (fun z => ∑ b : Fin p → Fin 4, term b z) e.target :=
    ContDiffOn.sum (fun b _ => hTerm b)
  apply hSum.congr
  intro z hz
  exact scalar_tensor_eval_expanded (T (e.symm z)) (chartFrame a z)
    (fun i => Y i (e.symm z)) (fun i j => (chartVector a (Y i) z) j)
    (fun i => (chartFrame_reconstruct a (Y i) z hz).symm)

set_option maxHeartbeats 1250000 in
private theorem scalar_trivial_derivative_in_chart
    (a : M) (σ : M → ℝ)
    (hσ : ContDiffOn ℝ ∞ (fun z => σ ((extChartAt (𝓡 4) a).symm z))
      (extChartAt (𝓡 4) a).target)
    (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z : E4 =>
      D₀ σ ((extChartAt (𝓡 4) a).symm z)
        (nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ i)
          ((extChartAt (𝓡 4) a).symm z))) (extChartAt (𝓡 4) a).target := by
  let e := extChartAt (𝓡 4) a
  let h : E4 → ℝ := fun z => σ (e.symm z)
  let w := EuclideanSpace.basisFun (Fin 4) ℝ i
  have hOpen : IsOpen e.target := isOpen_extChartAt_target a
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ h) e.target := hσ.fderiv_of_isOpen hOpen (by simp)
  have hEval : ContDiffOn ℝ ∞ (fun z => fderiv ℝ h z w) e.target :=
    hd.clm_apply contDiffOn_const
  apply hEval.congr
  intro z hz
  let q := e.symm z
  have hq : q ∈ e.source := e.map_target hz
  have hq' : q ∈ (chartAt E4 a).source := by
    simpa only [e, extChartAt_source] using hq
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) hq'
  have hAt : ContDiffAt ℝ ∞ h (e q) := by
    rw [show e q = z from e.right_inv hz]
    exact (hσ z hz).contDiffAt (hOpen.mem_nhds hz)
  have hσNear : σ =ᶠ[𝓝 q] h ∘ e := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hq] with x hx
    change σ x = σ (e.symm (e x))
    rw [e.left_inv hx]
  have hσAt : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ σ q :=
    (hAt.contMDiffAt.comp q he).congr_of_eventuallyEq hσNear
  have hInv : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) e.symm z :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz).contMDiffAt
      (hOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hComp := mfderiv_comp_apply z (hσAt.mdifferentiableAt (by simp)) hInv w
  rw [mfderiv_eq_fderiv] at hComp
  change D₀ σ q (nativeChartCoordinateField (𝓡 4) a w q) = fderiv ℝ h z w
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) a w hz,
    trivialNativeCovariantDerivative_apply]
  exact hComp.symm

set_option maxHeartbeats 1800000 in
private theorem smooth_scalar_first_tensor {p : ℕ}
    (g : SmoothMetric (n := 4) M) (T : ScTensor p) (hT : SmoothTensor ℝ T) :
    SmoothTensor ℝ (fun q => firstTensor ℝ g D₀ T hT q) := by
  apply (original_smooth_iff_chart ℝ _).mpr
  intro a b
  let e := extChartAt (𝓡 4) a
  let X : Fin (p+1) → VectorField (n := 4) (M := M) := fun i =>
    nativeChartCoordinateField (𝓡 4) a (EuclideanSpace.basisFun (Fin 4) ℝ (b i))
  have hU : IsOpen e.source := isOpen_extChartAt_source a
  have hX (i : Fin (p+1)) :
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q, X i q⟩ : TangentBundle (𝓡 4) M)) e.source := by
    intro q hq
    exact (coordinateField_smoothAt a _ hq).contMDiffWithinAt
  let tail : Fin p → VectorField (n := 4) (M := M) := fun i => X i.succ
  let σ : M → ℝ := fun q => T q (fun i => tail i q)
  have hσ : ContDiffOn ℝ ∞ (fun z => σ (e.symm z)) e.target :=
    scalar_tensor_evaluation_in_chart T hT a tail (fun i => hX i.succ)
  have hD : ContDiffOn ℝ ∞ (fun z => D₀ σ (e.symm z) (X 0 (e.symm z))) e.target :=
    scalar_trivial_derivative_in_chart a σ hσ (b 0)
  let corr (i : Fin p) := Function.update tail i (leviCivitaFormula g (tail i) (X 0))
  have hCorr (i : Fin p) :
      ContDiffOn ℝ ∞ (fun z => T (e.symm z) (fun j => corr i j (e.symm z))) e.target := by
    apply scalar_tensor_evaluation_in_chart T hT a (corr i)
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [corr, Function.update_self] using
        leviCivitaFormula_contMDiffOn g e.source hU (X 0) (tail i) (hX 0) (hX i.succ)
    · simpa only [corr, Function.update_of_ne hji] using hX j.succ
  have hSum : ContDiffOn ℝ ∞
      (fun z => ∑ i, T (e.symm z) (fun j => corr i j (e.symm z))) e.target :=
    ContDiffOn.sum (fun i _ => hCorr i)
  apply (hD.sub hSum).congr
  intro z hz
  let q := e.symm z
  have hq : q ∈ e.source := e.map_target hz
  have hLocal (i : Fin (p+1)) :
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) M)) q :=
    (hX i q hq).contMDiffAt (hU.mem_nhds hq)
  have hFrame : (fun i => chartFrame a z (b i)) = fun i => X i q := by
    funext i
    exact (nativeChartCoordinateField_inverseChart (𝓡 4) a _ hz).symm
  change firstTensor ℝ g D₀ T hT q (fun i => chartFrame a z (b i)) =
    covariantStep ℝ g D₀ p (fun Y x => T x (fun j => Y j x)) X q
  rw [hFrame, covariantStep_eq_firstTensor ℝ g D₀ T hT q X hLocal]

set_option maxHeartbeats 1000000 in
private theorem scalar_first_tensor_zero_of_zero_germ {p : ℕ}
    (g : SmoothMetric (n := 4) M) (T : ScTensor p) (hT : SmoothTensor ℝ T)
    (q : M) (hNear : ∀ᶠ x in 𝓝 q, T x = 0) : firstTensor ℝ g D₀ T hT q = 0 := by
  ext v
  rw [congrFun (firstTensor_full_value ℝ g D₀ T hT q) v]
  let X : Fin (p+1) → VectorField (n := 4) (M := M) :=
    fun i => FiberBundle.extend E4 (v i)
  let σ : M → ℝ := fun x => T x (fun i : Fin p => X i.succ x)
  have hσ : σ =ᶠ[𝓝 q] (fun _ => 0) :=
    hNear.mono (fun x hx => by simp [σ, hx])
  have hDerivative := hσ.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ))
  have hD : D₀ σ q (X 0 q) = 0 := by
    rw [trivialNativeCovariantDerivative_apply, mvfderiv, hDerivative, mfderiv_const]
    simp
  have hZero : T q = 0 := hNear.self_of_nhds
  change D₀ σ q (X 0 q) - ∑ i : Fin p,
      T q (fun j => Function.update (fun k : Fin p => X k.succ) i
        (leviCivitaFormula g (X i.succ) (X 0)) j q) = 0
  simp [hD, hZero]

end ScalarFirstJet

open scoped Matrix Matrix.Norms.Elementwise
open PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SingularAnalysis

open private measurable_of_open_cover actual_inverse_tangent_transition_measurable from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualSourceFramesMeasureTheirSignedHodgeVolume
open private compact_quad_unit_bound from
  KnotHolonomy.ProofExecution20261113.OriginalASDLocalChartJetsControlTheirActualPhysicalPositiveNorm

private theorem euclidean_read_norm_le_card {ι : Type} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (C : ℝ) (hC : ∀ i, ‖v i‖ ≤ C) :
    ‖v‖ ≤ (Fintype.card ι : ℝ) * C := by
  let e := EuclideanSpace.basisFun ι ℝ
  have he : v = ∑ i, v i • e i := by
    simpa only [e, EuclideanSpace.basisFun_repr] using (e.sum_repr v).symm
  calc
    ‖v‖ = ‖∑ i, v i • e i‖ := congrArg norm he
    _ ≤ ∑ i, ‖v i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, C := Finset.sum_le_sum (fun i _ => by
      simpa only [norm_smul, e.norm_eq_one, mul_one] using hC i)
    _ = (Fintype.card ι : ℝ) * C := by simp

section RegularRead

variable {P : Type u} [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
  [ChartedSpace E4 P] [IsManifold (𝓡 4) ∞ P] [MeasurableSpace P] [BorelSpace P]
  [MeasurableSpace (TangentBundle (𝓡 4) P)] [BorelSpace (TangentBundle (𝓡 4) P)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4200000 in
set_option linter.style.haveILetI false in
private theorem regular_metric_tensor_read_memLp {p : ℕ} {ι : Type} [Fintype ι]
    (g : SmoothMetric (n := 4) P)
    (hAxis : ∀ j : Fin 4, Measurable (fun q : P =>
      (⟨q, CovariantSobolev.metricFrame g q j⟩ : TangentBundle (𝓡 4) P)))
    (T : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) p)
    (hT : SmoothTensor ℝ T) (idx : ι → Fin p → Fin 4)
    (C : Set P) (hC : IsCompact C) (hZero : ∀ q ∉ C, T q = 0)
    (μ : Measure P) (hFinite : μ C < ⊤) :
    let read := fun q : P =>
      (WithLp.toLp 2 (fun k : ι =>
        T q (fun i => CovariantSobolev.metricFrame g q (idx k i))) : EuclideanSpace ℝ ι);
    (∀ q ∉ C, read q = 0) ∧ Measurable read ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖read q‖ ≤ B) ∧ MemLp read 2 μ := by
  classical
  intro read
  let Tg := TangentSpace (𝓡 4) (M := P)
  let u (j : Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ j
  let axis (q : P) (j : Fin 4) := CovariantSobolev.metricFrame g q j
  have hUnit (q : P) (j : Fin 4) : g.tensor q (axis q j) (axis q j) = 1 := by
    have hFrame : (CFCMetricReadout.originalMetricONB g q j).val = axis q j := by
      rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j]
      rfl
    rw [← hFrame, ← PhysicalTangent.norm_sq_eq_g]
    simp only [(CFCMetricReadout.originalMetricONB g q).norm_eq_one, one_pow]
  have hLocal (a : P) : ∃ O : Set P, IsOpen O ∧ a ∈ O ∧
      (∀ k : ι, Measurable (fun q : O => (read q.val) k)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ O, ‖read q‖ ≤ B := by
    let e := extChartAt (𝓡 4) a
    have hTargetOpen : IsOpen e.target := isOpen_extChartAt_target a
    have haTarget : e a ∈ e.target := mem_extChartAt_target a
    obtain ⟨r, hr, hTarget⟩ : ∃ r > 0, Metric.closedBall (e a) r ⊆ e.target :=
      Metric.nhds_basis_closedBall.mem_iff.mp (hTargetOpen.mem_nhds haTarget)
    let closed := Metric.closedBall (e a) r
    let O : Set P := e.source ∩ e ⁻¹' Metric.ball (e a) r
    have hO : IsOpen O := (continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) Metric.isOpen_ball
    have ha : a ∈ O := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr⟩
    have hClosed : IsCompact closed := isCompact_closedBall _ _
    obtain ⟨K, hK, hQuad⟩ := compact_quad_unit_bound closed hClosed
      (CovariantSobolev.chartMetric g a)
      (fun i j => (ChartMetricCoefficients.chartMetric_smooth g a i j).continuousOn.mono hTarget)
      (fun z hz v hv => by
        have hv' : (fun i => v i) ≠ 0 := fun h => hv (PiLp.ext fun i => congrFun h i)
        exact ChartMetricCoefficients.chartMetric_positive g a z (hTarget hz) (fun i => v i) hv')
    let dφ := fun z : E4 => mfderiv 𝓘(ℝ, E4) (𝓡 4) e.symm z
    let tr := trivializationAt E4 Tg a
    let coord (q : P) (j : Fin 4) := tr.continuousLinearMapAt ℝ q (axis q j)
    have hInv (q : P) (hq : q ∈ O) (j : Fin 4) : dφ (e q) (coord q j) = axis q j := by
      have hs : q ∈ (chartAt E4 a).source := by
        rw [← extChartAt_source (𝓡 4)]
        exact hq.1
      have ht := DFunLike.congr_fun
        (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := a) hq.1)
        (axis q j)
      simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
        ContinuousLinearMap.comp_apply] at ht
      change dφ (e q) (tr.continuousLinearMapAt ℝ q (axis q j)) = axis q j
      rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 4) (x₀ := a) (x := q) hs]
      exact ht
    have hRep (z : E4) (v : E4) : (∑ i : Fin 4, v i • chartFrame a z i) = dφ z v := by
      have hsum : ∑ i : Fin 4, v i • u i = v := by
        simpa only [u, EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v)
      change ∑ i : Fin 4, v i • dφ z (u i) = dφ z v
      simpa only [map_sum, map_smul] using congrArg (dφ z) hsum
    have hCoordMeas (j : Fin 4) : Measurable (fun q : O => coord q.val j) := by
      let U₀ := tr.source
      let value (q : O) : TangentBundle (𝓡 4) P := ⟨q.val, axis q.val j⟩
      have hBase (q : O) : q.val ∈ tr.baseSet := by
        change q.val ∈ (trivializationAt E4 Tg a).baseSet
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡 4)]
        exact q.property.1
      let into (q : O) : U₀ := ⟨value q, tr.mem_source.mpr (hBase q)⟩
      let extract (x : U₀) : E4 := (tr x.val).2
      have hInto : Measurable into := ((hAxis j).comp measurable_subtype_coe).subtype_mk
      letI : BorelSpace U₀ := Subtype.borelSpace (· ∈ U₀)
      have hCont : Continuous extract := tr.continuousOn.domRestrict.snd
      have hEq (q : O) : coord q.val j = extract (into q) :=
        tr.continuousLinearMapAt_apply_of_mem ℝ (hBase q) _
      rw [show (fun q : O => coord q.val j) = extract ∘ into from funext hEq]
      exact hCont.measurable.comp hInto
    let D (b : Fin p → Fin 4) (z : E4) :=
      T (e.symm z) (fun i => chartFrame a z (b i))
    have hD (b : Fin p → Fin 4) : ContDiffOn ℝ ∞ (D b) e.target :=
      (original_smooth_iff_chart ℝ T).mp hT a b
    let term (k : ι) (b : Fin p → Fin 4) (q : P) :=
      (∏ i, (coord q (idx k i)) (b i)) * D b (e q)
    have hEval (q : P) (hq : q ∈ O) (k : ι) : read q k = ∑ b, term k b q := by
      have hLeft : e.symm (e q) = q := e.left_inv hq.1
      have hr (i : Fin p) : axis q (idx k i) =
          ∑ j, (coord q (idx k i)) j • chartFrame a (e q) j :=
        ((hRep (e q) (coord q (idx k i))).trans (hInv q hq (idx k i))).symm
      have hDq (b : Fin p → Fin 4) :
          D b (e q) = T q (fun i => chartFrame a (e q) (b i)) :=
        congrArg (fun x : P => T x (fun i => chartFrame a (e q) (b i))) hLeft
      change T q (fun i => axis q (idx k i)) = _
      simpa only [term, hDq] using scalar_tensor_eval_expanded (T q)
        (chartFrame a (e q)) (fun i => axis q (idx k i))
        (fun i j => (coord q (idx k i)) j) hr
    choose A hA using fun b : Fin p → Fin 4 =>
      hClosed.exists_bound_of_continuousOn ((hD b).continuousOn.mono hTarget)
    let B := ∑ b, max (A b) 0
    have hB : 0 ≤ B := Finset.sum_nonneg (fun b _ => le_max_right _ _)
    let L := (Fintype.card ι : ℝ) * ((Fintype.card (Fin p → Fin 4) : ℝ) * (K ^ p * B))
    refine ⟨O, hO, ha, ?_, L, by positivity, ?_⟩
    · intro k
      have hMeas (b : Fin p → Fin 4) : Measurable (fun q : O => term k b q.val) := by
        have hMeasCoeff (i : Fin p) : Measurable (fun q : O => (coord q.val (idx k i)) (b i)) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (b i)).continuous.measurable.comp (hCoordMeas (idx k i))
        have hCont : ContinuousOn (fun q : P => D b (e q)) O :=
          (hD b).continuousOn.comp ((continuousOn_extChartAt a).mono inter_subset_left)
            (fun _ hq => hTarget (Metric.ball_subset_closedBall hq.2))
        exact (Finset.measurable_prod _ (fun i _ => hMeasCoeff i)).mul hCont.domRestrict.measurable
      rw [show (fun q : O => read q.val k) = fun q => ∑ b, term k b q.val from
        funext fun q => hEval q.val q.property k]
      exact Finset.measurable_sum _ (fun b _ => hMeas b)
    · intro q hq
      have hz : e q ∈ closed := Metric.ball_subset_closedBall hq.2
      have hCoordBound (j : Fin 4) : ‖coord q j‖ ≤ K := by
        apply hQuad (e q) hz (coord q j)
        let v := coord q j
        rw [ChartMetricCoefficients.chartMetric_bilinear g a (e q) (fun k => v k) (fun k => v k)]
        rw [hRep (e q) v, hInv q hq j, e.left_inv hq.1]
        exact (hUnit q j).le
      have hdb (b : Fin p → Fin 4) : ‖D b (e q)‖ ≤ B :=
        ((hA b (e q) hz).trans (le_max_left _ _)).trans
          (Finset.single_le_sum (fun b _ => le_max_right (A b) 0) (Finset.mem_univ b))
      have hTermBound (k : ι) (b : Fin p → Fin 4) : ‖term k b q‖ ≤ K ^ p * B := by
        have hp : (∏ i, ‖(coord q (idx k i)) (b i)‖) ≤ K ^ p := by
          calc
            _ ≤ ∏ _ : Fin p, K := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun i _ => (PiLp.norm_apply_le (coord q (idx k i)) (b i)).trans (hCoordBound (idx k i)))
            _ = K ^ p := by simp
        simpa only [term, norm_mul, norm_prod] using
          (mul_le_mul hp (hdb b) (norm_nonneg _) (pow_nonneg hK.le p))
      apply euclidean_read_norm_le_card
      intro k
      rw [hEval q hq k]
      calc
        ‖∑ b, term k b q‖ ≤ ∑ b, ‖term k b q‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin p → Fin 4, K ^ p * B := Finset.sum_le_sum (fun b _ => hTermBound k b)
        _ = (Fintype.card (Fin p → Fin 4) : ℝ) * (K ^ p * B) := by simp
  choose O hOpen hMem hOMeas L hL hOL using hLocal
  have hMeas : Measurable read := by
    have hEach (k : ι) : Measurable (fun q => read q k) :=
      measurable_of_open_cover O hOpen hMem (fun a => hOMeas a k)
    have hEq : read = fun q =>
        ∑ k, read q k • EuclideanSpace.basisFun ι ℝ k := by
      funext q
      simpa only [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun ι ℝ).sum_repr (read q)).symm
    rw [hEq]
    exact Finset.measurable_sum _ (fun k _ => (hEach k).smul measurable_const)
  obtain ⟨I, hCover⟩ := hC.elim_finite_subcover O hOpen
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hMem q⟩)
  let B := ∑ a ∈ I, L a
  have hB : 0 ≤ B := Finset.sum_nonneg (fun a _ => hL a)
  have hReadZero (q : P) (hq : q ∉ C) : read q = 0 := by
    ext k
    change T q (fun i => axis q (idx k i)) = 0
    rw [hZero q hq]
    rfl
  have hGlobal (q : P) : ‖read q‖ ≤ B := by
    by_cases hq : q ∈ C
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hCover hq)
      obtain ⟨haI, haq⟩ := Set.mem_iUnion.mp ha
      exact (hOL a q haq).trans (Finset.single_le_sum (fun x _ => hL x) haI)
    · rw [hReadZero q hq, norm_zero]
      exact hB
  letI : IsFiniteMeasure (μ.restrict C) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hR : MemLp read 2 (μ.restrict C) :=
    MemLp.of_bound hMeas.aestronglyMeasurable B (Eventually.of_forall hGlobal)
  have hInd := (memLp_indicator_iff_restrict hC.isClosed.measurableSet).mpr hR
  have hEq : C.indicator read = read := by
    funext q
    by_cases hq : q ∈ C
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq, hReadZero q hq]
  exact ⟨hReadZero, hMeas, ⟨B, hB, hGlobal⟩, hEq ▸ hInd⟩

end RegularRead

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2200000 in
set_option linter.style.haveILetI false in
/-- A compactly supported original scalar form has its exact degree-zero and
degree-one physical reads in the same L² space. -/
theorem the_original_scalar_regular_compact_forms_have_their_actual_first_l2_jets :
    ExpectedWholeB2295.{u} := by
  classical
  intro K disk ν omega S G P M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
  letI : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
  intro μ g F tensor Dref e readZero readOne hGeom hFrames C β hC hβ hβZero
  let into : P → M := Subtype.val
  let Q : Set M := into '' C
  have hQ : IsCompact Q := hC.image continuous_subtype_val
  have hPre : into ⁻¹' Q = C := by
    ext q
    constructor
    · rintro ⟨q', hq', heq⟩
      exact Subtype.val_injective heq ▸ hq'
    · intro hq
      exact ⟨q, hq, rfl⟩
  have hFinite : μ C < ⊤ := by
    rw [← hPre]
    exact (OriginalASDCompletedCompactsHaveTheirActualFiniteVolume.the_original_asd_completed_compacts_have_their_actual_finite_volume
      S hGeom).2 Q hQ
  have hAxis (j : Fin 4) : Measurable (fun q : P => (⟨q, e q j⟩ : TangentBundle (𝓡 4) P)) :=
    original_actual_preferred_CFC_metric_frame_measurable g
      (actual_inverse_tangent_transition_measurable S hFrames) j
  let T₀ : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 2 := tensor β
  let T₁ : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 3 :=
    fun q => firstTensor ℝ g Dref T₀ hβ q
  have hT₁ : SmoothTensor ℝ T₁ := smooth_scalar_first_tensor g T₀ hβ
  have hT₀Zero (q : P) (hq : q ∉ C) : T₀ q = 0 := by
    change (β q).toContinuousMultilinearMap = 0
    rw [hβZero q hq]
    rfl
  have hT₁Zero (q : P) (hq : q ∉ C) : T₁ q = 0 := by
    apply scalar_first_tensor_zero_of_zero_germ g T₀ hβ q
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with x hx using hT₀Zero x hx
  let i₀ (i : Fin 6) : Fin 2 → Fin 4 := ![ASDGeometry.pairFirst i, ASDGeometry.pairSecond i]
  let i₁ (i : Fin 4 × Fin 4 × Fin 4) : Fin 3 → Fin 4 := ![i.1,i.2.1,i.2.2]
  let r₀ (q : P) := (WithLp.toLp 2 (fun i : Fin 6 => T₀ q (fun j => e q (i₀ i j))) :
    EuclideanSpace ℝ (Fin 6))
  let r₁ (q : P) := (WithLp.toLp 2 (fun i : Fin 4 × Fin 4 × Fin 4 =>
    T₁ q (fun j => e q (i₁ i j))) : EuclideanSpace ℝ (Fin 4 × Fin 4 × Fin 4))
  have hReadZero : readZero β = r₀ := by
    funext q
    ext i
    change β q ![e q (ASDGeometry.pairFirst i), e q (ASDGeometry.pairSecond i)] =
      β q (fun j => e q (i₀ i j))
    congr 1
    funext j
    fin_cases j <;> rfl
  have hReadOne : readOne β = r₁ := by
    funext q
    ext i
    have hEval :
        ![e q i.1, e q i.2.1, e q i.2.2] = fun j => e q (i₁ i j) := by
      funext j
      fin_cases j <;> rfl
    change jetAt ℝ g Dref T₀ 1 q ![e q i.1, e q i.2.1, e q i.2.2] =
      T₁ q (fun j => e q (i₁ i j))
    rw [hEval]
    exact (congrFun (firstTensor_full_value ℝ g Dref T₀ hβ q) _).symm
  obtain ⟨hZ₀, hm₀, ⟨B₀, hB₀, hb₀⟩, hLp₀⟩ :=
    regular_metric_tensor_read_memLp g hAxis T₀ hβ i₀ C hC hT₀Zero μ hFinite
  obtain ⟨hZ₁, hm₁, ⟨B₁, hB₁, hb₁⟩, hLp₁⟩ :=
    regular_metric_tensor_read_memLp g hAxis T₁ hT₁ i₁ C hC hT₁Zero μ hFinite
  rw [hReadZero, hReadOne]
  refine ⟨hQ, hFinite, ?_, hm₀, hm₁, ?_, hLp₀, hLp₁⟩
  · exact fun q hq => ⟨hZ₀ q hq, hZ₁ q hq⟩
  · exact ⟨B₀+B₁, add_nonneg hB₀ hB₁, fun q => add_le_add (hb₀ q) (hb₁ q)⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarRegularCompactFormsHaveTheirActualFirstL2Jets
