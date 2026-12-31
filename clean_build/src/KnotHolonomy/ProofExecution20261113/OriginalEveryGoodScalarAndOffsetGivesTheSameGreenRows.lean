import KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGapIsFixedBeforeBothActualWeights
import KnotHolonomy.ProofExecution20261113.OriginalBothActualCoulombRowsUseTheirSameHighScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open CovariantSobolev
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open private pointTensorOfReadout readout_pointTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private smooth_add smooth_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows

universe u

theorem smooth_green :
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
  let ad := ASDAdjoint.AdjointModel;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (V q);
  let One := fun q : P =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b;
  ∀ (β : Tensor 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j cR : Tensor 0),
  let iso := originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension;
  let grad := fun (V : Tensor 0) (q : P) =>
    iso (weightedJet ad g DA.val b (fun _ => 1) V 1 q);
  let firstA := fun (V : Tensor 0) (hV : SmoothTensor ad V) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val V hV q;
  let d := fun (V : Tensor 0) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i);
  let energy := fun (V : Tensor 0) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2;
  let Fit := fun (V : Tensor 0) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ;
  let row := fun (a : Tensor 1) (V : Tensor 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i);
  ∀ m : ℕ,
  let U := X 0 (m+1);
  let Ah := X 1 m;
  let F := X 1 (m-1);
  let sliced := fun (a : Tensor 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q;
  ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ → (∀ q : P, 0 < φ q ∧ φ q ≤ 1) →
  SmoothTensor ad cR → (∀ q : P, ‖cR q 0‖ ≤ 1) →
  ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
    (T : Ah →L[ℝ] Y) (q : Y →L[ℝ] X 0 (m-1))
    (ι : Ah →L[ℝ] F) (dA : (U × ℝ) →L[ℝ] Ah),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah Y T →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ x, ∀ᵐ p ∂μ, (ι x).val 0 p = φ p • x.val 0 p) →
    (∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ c : ℝ, let V := (fun p => φ p • a.val.val p) + c • cR;
        ∀ hV : SmoothTensor ad V, WPhys 1 m (dA (x,c)) (firstA V hV)) →
    ∀ H : ℝ, (∀ V : Tensor 0, Fit V →
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖V p 0 - s • j p 0‖^2) μ ∧
        (∫ p, φ p^2 * ‖V p 0 - s • j p 0‖^2 ∂μ) ≤ H * (∫ p, energy V p ∂μ)) ∧
      ∀ a : Tensor 1, sliced a → Integrable (row a V) μ ∧ (∫ p, row a V p ∂μ) = 0) →
    ∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ R : ℝ, (∀ p : P, p.val ∉ originalCompletionCompactBody disk R → a.val.val p = 0) →
      ∀ c : ℝ,
      let V := (fun p => φ p • a.val.val p) + c • cR;
      let D := (ι (dA (x,c))).val 0;
      (grad V =ᵐ[μ] fun p => iso (D p)) ∧
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖coef V p - s • coef j p‖^2) μ ∧
        (∫ p, φ p^2 * ‖coef V p - s • coef j p‖^2 ∂μ) ≤ H * ‖D‖^2) ∧
      (∀ z : Ah, q (T z) = 0 → inner ℝ ((ι z).val 0) D = 0) := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    φ b Adj coef One β A DA j cR iso grad firstA d energy Fit row m U Ah F sliced
    hφ hp hcR hb Y T q ι dA hT hq hι hdA H hGreen
  have hRank (p : P) (W : Tan p [×1]→L[ℝ] Adj p) :
      ‖One p W‖^2 = ∑ i : Fin 4, ‖W ![metricFrame g p i]‖^2 := by
    have hs := CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj)
      ad g p b (CFCMetricReadout.originalMetricONB g p) W
    simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply] at hs
    refine hs.trans ?_
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
    intro t
    have he : (fun i : Fin 1 => metricFrame g p (t i)) =
        ![metricFrame g p ((Equiv.funUnique (Fin 1) (Fin 4)) t)] := by
      funext i
      fin_cases i
      rfl
    exact congrArg (fun v : Fin 1 → Tan p => ‖W v‖^2) he
  have hOne (p : P) (L W : Tan p [×1]→L[ℝ] Adj p) :
      inner ℝ (One p L) (One p W) =
        ∑ i : Fin 4, inner ℝ (L ![metricFrame g p i]) (W ![metricFrame g p i]) := by
    have h := hRank p (L+W)
    rw [map_add,norm_add_sq_real,hRank,hRank] at h
    simp only [_root_.add_apply,norm_add_sq_real,
      Finset.sum_add_distrib,← Finset.mul_sum] at h
    linarith only [h]
  have hzero (U : Tensor 0) (p : P) :
      weightedJet ad g Dref.val b (fun _ => 1) U 0 p = coef U p := by
    rw [original_zero_weighted_jet_eq_weighted_tensor E J g Aref Dref U]
    apply PiLp.ext
    intro idx
    exact one_mul _
  have hnorm (U : Tensor 0) (p : P) : ‖coef U p‖ = ‖U p 0‖ :=
    original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g p (U p)
  have hread (x : Ah) (t : Tensor 1) : WPhys 1 m x t ↔
      (fun p => One p (t p)) =ᵐ[μ] (fun p => φ p • x.val 0 p) := by
    let raw := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) t
    have he : raw = fun p => One p (t p) := by
      funext p
      apply PiLp.ext
      intro i
      simp [raw,One,CovariantWeakSobolev.weightedTensor,
        CFCMetricReadout.originalTensorReadout_full_value]
      rfl
    change (raw =ᵐ[μ] (fun p => φ p • x.val 0 p)) ↔ _
    rw [he]
  intro a x hx R hR c V D
  have hV : SmoothTensor ad V := smooth_add E J _ _
    (original_smooth_scalar_mul_tensor E J _ hφ 0 _ a.val.property.1) (smooth_smul E J cR hcR c)
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : P, ‖V p 0‖ ≤ B := by
    obtain ⟨B,_,hB⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 0 a.val.val a.val.property.1 a.property R 0
    refine ⟨|B| + ‖c‖,by positivity,?_⟩
    intro p
    have hu : ‖a.val.val p 0‖ ≤ |B| := by
      by_cases h : p.val ∈ originalCompletionCompactBody disk R
      · rw [← hnorm,← hzero]
        exact (hB p h).1.trans (le_abs_self B)
      rw [hR p h]
      simpa only [_root_.zero_apply,norm_zero] using abs_nonneg B
    change ‖φ p • a.val.val p 0 + c • cR p 0‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg (hp p).1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp p).2).trans hu
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb p)
  let U₁ := firstA V hV
  have hD : (fun p => One p (U₁ p)) =ᵐ[μ] D := by
    filter_upwards [(hread (dA (x,c)) U₁).1 (hdA a x hx c hV), hι (dA (x,c))] with p hreadp hιp
    exact hreadp.trans hιp.symm
  have hDiff (p : P) (i : Fin 4) : U₁ p ![metricFrame g p i] = d V p i := by
    refine (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g DA.val V hV p)
      ![metricFrame g p i]).trans ?_
    rw [actual_scalar_first_jet_is_native_derivative E J g A DA V p]
    rfl
  have hGrad (p : P) : grad V p = iso (One p (U₁ p)) :=
    congrArg iso (original_unweighted_native_smooth_jet_is_original_CFC_readout
      E J g A DA 0 V hV 1 p)
  have he : energy V =ᵐ[μ] fun p => ‖D p‖^2 := by
    filter_upwards [hD] with p hp
    rw [← hp,hRank]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun v => ‖v‖^2) (hDiff p i).symm)
  have hFit : Fit V := ⟨hV,hbound,((Lp.memLp D).norm.integrable_sq).congr he.symm⟩
  have hei : (∫ p, energy V p ∂μ) = ‖D‖^2 := by
    calc
      _ = ∫ p, inner ℝ (D p) (D p) ∂μ := integral_congr_ae
        (he.mono fun p h => h.trans (real_inner_self_eq_norm_sq (D p)).symm)
      _ = inner ℝ D D := (L2.inner_def _ _).symm
      _ = _ := real_inner_self_eq_norm_sq D
  obtain ⟨⟨s,hsi,hse⟩,hz⟩ := hGreen V hFit
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hD] with p hp
    exact (hGrad p).trans (congrArg iso hp)
  · have hval (p : P) : ‖coef V p - s • coef j p‖ = ‖V p 0 - s • j p 0‖ := by
      have hd : coef (V - s • j) p = coef V p - s • coef j p := by
        let C := CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b
        change C (V p - s • j p) = C (V p) - s • C (j p)
        rw [map_sub,map_smul]
      rw [← hd]
      exact hnorm (V - s • j) p
    rw [hei] at hse
    refine ⟨s,?_⟩
    simp_rw [hval]
    exact ⟨hsi,hse⟩
  · intro z htz
    let t : Tensor 1 := fun p => pointTensorOfReadout E J g p 1 (φ p • z.val 0 p)
    have ht (p : P) : One p (t p) = φ p • z.val 0 p := readout_pointTensor E J g p 1 _
    have hs : sliced t := by
      refine ⟨(z.val,(T z).val),?_,?_,ae_of_all μ ht⟩
      · rw [← hT.2.2.2.2]
        exact ⟨z,rfl⟩
      change (WithLp.ofLp (T z).val).1 0 = 0
      rw [← hq]
      exact congrArg (fun y : X 0 (m-1) => y.val 0) htz
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (hz t hs).2
    filter_upwards [hD,hι z] with p hp hp'
    rw [← hp,hp',← ht,hOne]
    exact Finset.sum_congr rfl (fun i _ => congrArg (inner ℝ _) (hDiff p i))

private theorem dense_le.{u₁} {U : Type u₁} [TopologicalSpace U]
    (good : Set U) (hgood : Dense good)
    (f g : U → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ good, f x ≤ g x) : ∀ x, f x ≤ g x :=
  fun x => closure_minimal (show good ⊆ {y | f y ≤ g y} from fun y hy => h y hy)
    (isClosed_le hf hg) (hgood x)

private theorem extension_and_contraction.{u₁, u₂, u₃, u₄}
    {U : Type u₁} {E : Type u₂} {V : Type u₃} {H : Type u₄}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (good : Set U) (hgood : Dense good)
    (M : E →L[ℝ] H) (dA : (U × ℝ) →L[ℝ] E) (N : E →L[ℝ] V)
    (h : ∀ u ∈ good, ∀ c : ℝ, ∀ z, N z = 0 →
      inner ℝ (M z) (M (dA (u,c))) = 0) :
    (∀ z, N z = 0 → ∀ w, inner ℝ (M z) (M (dA w)) = 0) ∧
    ∀ x w, N (dA w) = N x → ‖M (dA w)‖ ≤ ‖M x‖ := by
  have hc (z : E) (hz : N z = 0) (w : U × ℝ) :
      inner ℝ (M z) (M (dA w)) = 0 := by
    let f := fun u => inner ℝ (M z) (M (dA (u,w.2)))
    have hf : Continuous f := continuous_const.inner
      (M.continuous.comp (dA.continuous.comp (continuous_id.prodMk continuous_const)))
    exact closure_minimal (show good ⊆ {u | f u = 0} from fun u hu => h u hu w.2 z hz)
      (isClosed_eq hf continuous_const) (hgood w.1)
  refine ⟨hc,?_⟩
  intro x w hx
  have hh := hc (x - dA w) (by rw [map_sub,hx,sub_self]) w
  have hn := norm_add_sq_real (M (x - dA w)) (M (dA w))
  rw [← map_add,sub_add_cancel,hh,mul_zero] at hn
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [hn,sq_nonneg ‖M (x - dA w)‖]

private theorem checkedExpected :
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
  let ad := ASDAdjoint.AdjointModel;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let φ := S.weight;
  let b := ASDDomains.coefficientBasis;
  let Adj := ASDAdjoint.Fiber E;
  let coef := fun (V : Tensor 0) (q : P) =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (V q);
  let One := fun q : P =>
    CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g q b;
  ∀ (β : Tensor 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j cR : Tensor 0),
  let iso := originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension;
  let grad := fun (V : Tensor 0) (q : P) =>
    iso (weightedJet ad g DA.val b (fun _ => 1) V 1 q);
  let firstA := fun (V : Tensor 0) (hV : SmoothTensor ad V) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val V hV q;
  let d := fun (V : Tensor 0) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i);
  let energy := fun (V : Tensor 0) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2;
  let Fit := fun (V : Tensor 0) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ;
  let row := fun (a : Tensor 1) (V : Tensor 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i);
  ∀ m : ℕ,
  let U := X 0 (m+1);
  let Ah := X 1 m;
  let F := X 1 (m-1);
  let sliced := fun (a : Tensor 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref m φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q;
  ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ → (∀ q : P, 0 < φ q ∧ φ q ≤ 1) →
  SmoothTensor ad cR → (∀ q : P, ‖cR q 0‖ ≤ 1) →
  ∀ (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
    (T : Ah →L[ℝ] Y) (q : Y →L[ℝ] X 0 (m-1))
    (ι : Ah →L[ℝ] F) (dA : (U × ℝ) →L[ℝ] Ah),
    ASDLinearization.Realizes E J S.atlas g μ S.reference Dref m φ β Ah Y T →
    (∀ y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ x, ∀ᵐ p ∂μ, (ι x).val 0 p = φ p • x.val 0 p) →
    (∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ c : ℝ, let V := (fun p => φ p • a.val.val p) + c • cR;
        ∀ hV : SmoothTensor ad V, WPhys 1 m (dA (x,c)) (firstA V hV)) →
    ∀ H : ℝ, (∀ V : Tensor 0, Fit V →
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖V p 0 - s • j p 0‖^2) μ ∧
        (∫ p, φ p^2 * ‖V p 0 - s • j p 0‖^2 ∂μ) ≤ H * (∫ p, energy V p ∂μ)) ∧
      ∀ a : Tensor 1, sliced a → Integrable (row a V) μ ∧ (∫ p, row a V p ∂μ) = 0) →
    ∀ (a : Core 0 (m+1)) (x : U), x.val = jet 0 (m+1) a →
      ∀ R : ℝ, (∀ p : P, p.val ∉ originalCompletionCompactBody disk R → a.val.val p = 0) →
      ∀ c : ℝ,
      let V := (fun p => φ p • a.val.val p) + c • cR;
      let D := (ι (dA (x,c))).val 0;
      (grad V =ᵐ[μ] fun p => iso (D p)) ∧
      (∃ s : ℝ,
        Integrable (fun p : P => φ p^2 * ‖coef V p - s • coef j p‖^2) μ ∧
        (∫ p, φ p^2 * ‖coef V p - s • coef j p‖^2 ∂μ) ≤ H * ‖D‖^2) ∧
      (∀ z : Ah, q (T z) = 0 → inner ℝ ((ι z).val 0) D = 0) := smooth_green.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryGoodScalarAndOffsetGivesTheSameGreenRows
