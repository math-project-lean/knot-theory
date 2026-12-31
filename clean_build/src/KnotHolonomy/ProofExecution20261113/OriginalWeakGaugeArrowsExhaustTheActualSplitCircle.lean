import KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalIntertwiningGaugeHasItsBothReducibleEndLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open ASDSectors KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualGaugeExhaust148
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured coreArrow ArrowCore ConnCore connRead arrowRead the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure)
open private unitary_inverse_is_adjoint from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private smooth_end_affine from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private gauge_eigen_data from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private end_trace_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private gauge_zero_tensor_gives_smooth_end_section from KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
open private smooth_gauge_first_tensor_is_literal_native_connection from KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
open private adjointSection_contMDiffAt_iff_endSection from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private adjoint_end_nativeDerivative_eq from KnotHolonomy.ProofExecution20261113.OriginalASDNativeStabilizerActsOnItsWeightedHighChart
open private originalNativeEndCovariantDerivative_product from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private originalSmoothEnd_product from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private originalNativeAdjoint_difference_on_smoothSection from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private nativeBracketHasFixedCFCValue from KnotHolonomy.ProofExecution20261113.OriginalASDActualHighWeightedCommutatorProducts
open private gauge_section_continuous from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private continuous_gauge_ext from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
open private originalMetricVolume_hasFinitePositiveNeighborhoods from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private equal_tensor_of_native_readout from KnotHolonomy.ProofExecution20261113.OriginalASDWeakStabilizerRecoversItsSmoothParallelLine
namespace KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeArrowsExhaustTheActualSplitCircle
universe u

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [CompleteSpace F]
local notation "D" => ASDAdjoint.FrobeniusEnd F
local notation "D₀" => ASDAdjoint.AdjointFiber F

private def eid (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] :
    ASDAdjoint.FrobeniusEnd F := ContinuousLinearMap.id ℂ F

private def prod (a b : D) : D :=
  (ASDAdjoint.FrobeniusEnd.toEnd _ a).comp (ASDAdjoint.FrobeniusEnd.toEnd _ b)

private theorem prodLeft (a b c : D) :
    inner ℝ (prod a b) c = inner ℝ b (prod (star a) c) := by
  change (inner ℂ (prod a b) c).re = (inner ℂ b (prod (star a) c)).re
  rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  unfold prod ASDAdjoint.FrobeniusEnd.toEnd
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

private theorem prodRight (a b c : D) :
    inner ℝ (prod a b) c = inner ℝ a (prod c (star b)) := by
  change (inner ℂ (prod a b) c).re = (inner ℂ a (prod c (star b))).re
  rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace, ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  let A := ASDAdjoint.FrobeniusEnd.toEnd _ a
  let B := ASDAdjoint.FrobeniusEnd.toEnd _ b
  let C := ASDAdjoint.FrobeniusEnd.toEnd _ c
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ F
    (((A.comp B).adjoint.comp C).toLinearMap)).re = _
  rw [ContinuousLinearMap.adjoint_comp]
  have h := LinearMap.trace_mul_comm ℂ B.adjoint.toLinearMap (A.adjoint.comp C).toLinearMap
  exact congrArg (fun z : ℂ => ((1 / 2 : ℂ) * z).re) h

private theorem leftIso (u a : D) (hu : prod (star u) u = eid F) :
    ‖prod u a‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,prodLeft,
    show prod (star u) (prod u a) = prod (prod (star u) u) a from rfl,hu]
  rfl

private theorem rightIso (u a : D) (hu : prod u (star u) = eid F) :
    ‖prod a u‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,prodRight,
    show prod (prod a u) (star u) = prod a (prod u (star u)) from rfl,hu]
  rfl

private theorem eid_norm (hd : Module.finrank ℂ F = 2) : ‖eid F‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  change (inner ℂ (eid F) (eid F)).re = _
  rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ F
    (((ContinuousLinearMap.id ℂ F).adjoint.comp (ContinuousLinearMap.id ℂ F)).toLinearMap)).re = _
  rw [ContinuousLinearMap.adjoint_id]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ F LinearMap.id).re = _
  rw [LinearMap.trace_id,hd]
  norm_num

private theorem eid_zero (v : D₀) : inner ℝ (eid F) v.val = 0 := by
  change (inner ℂ (eid F) v.val).re = _
  rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace]
  change ((1 / 2 : ℂ) * LinearMap.trace ℂ F
    (((ContinuousLinearMap.id ℂ F).adjoint.comp (ASDAdjoint.AdjointFiber.toEnd _ v)).toLinearMap)).re = _
  rw [ContinuousLinearMap.adjoint_id]
  change ((1 / 2 : ℂ) * ASDAdjoint.FrobeniusEnd.trace F v.val).re = _
  have hv : ASDAdjoint.FrobeniusEnd.trace F v.val = 0 := v.property.2
  rw [hv,mul_zero];rfl

private theorem qsq (hd : Module.finrank ℂ F = 2) (t : ℝ) (v : D₀) :
    ‖t • eid F + v.val‖^2 = t^2 + ‖v‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,eid_zero,norm_smul,eid_norm hd,
    Real.norm_eq_abs,mul_one,sq_abs,mul_zero,mul_zero,add_zero];rfl

private theorem actBound (a : D) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ v, ‖ASDAdjoint.FrobeniusEnd.toEnd F a v‖ ≤ c * ‖v‖) (b : D) :
    ‖prod a b‖ ≤ c * ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  change ‖ASDAdjoint.FrobeniusEnd.evaluation F (prod a b)‖^2 ≤
    (c * ‖ASDAdjoint.FrobeniusEnd.evaluation F b‖)^2
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let y := ASDAdjoint.FrobeniusEnd.evaluation F b i
  have he : ASDAdjoint.FrobeniusEnd.evaluation F (prod a b) i =
      ASDAdjoint.FrobeniusEnd.toEnd F a y := by
    let w := stdOrthonormalBasis ℂ F i
    change (Real.sqrt (1/2) : ℂ) • ASDAdjoint.FrobeniusEnd.toEnd F a
        (ASDAdjoint.FrobeniusEnd.toEnd F b w) =
      ASDAdjoint.FrobeniusEnd.toEnd F a ((Real.sqrt (1/2) : ℂ) • ASDAdjoint.FrobeniusEnd.toEnd F b w)
    rw [map_smul]
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (ha y) _

private theorem actBoundRight (a : D₀) (c : ℝ) (hc : 0 ≤ c)
    (ha : ∀ v, ‖ASDAdjoint.AdjointFiber.toEnd F a v‖ ≤ c * ‖v‖) (b : D) :
    ‖prod b a.val‖ ≤ c * ‖b‖ := by
  have hs (w : D) : ‖star w‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    calc
      _ = inner ℝ (prod (eid F) (star w)) (star w) := rfl
      _ = inner ℝ (eid F) (prod (star w) w) := by
        rw [prodRight,show star (star w) = w from ContinuousLinearMap.adjoint_adjoint _]
      _ = inner ℝ w w := by
        rw [← prodLeft w (eid F) w];rfl
  have he : star (prod b a.val) = prod (star a.val) (star b) :=
    ContinuousLinearMap.adjoint_comp _ _
  rw [← hs (prod b a.val),he,show star a.val = -a.val from a.property.1,← hs b]
  refine actBound _ _ hc ?_ _
  intro v
  change ‖- ASDAdjoint.AdjointFiber.toEnd F a v‖ ≤ _
  rw [norm_neg];exact ha v

private theorem skewRow (l s t : ℝ) (v j a b z : D₀)
    (hz : z.val = prod v.val j.val - prod j.val v.val) :
    inner ℝ (l • eid F + v.val)
      (prod (t • eid F + s • j.val) a.val - prod b.val (t • eid F + s • j.val)) =
    t * (inner ℝ a v - inner ℝ b v) - s * (inner ℝ a (l • j) - inner ℝ b (l • j)) +
      (s/2) * (inner ℝ a z + inner ℝ b z) := by
  have ha (x : D₀) : star x.val = -x.val := x.property.1
  have hnL (w : D) (x : D) : prod (-w) x = -prod w x := by
    apply ContinuousLinearMap.ext;intro y;rfl
  have hnR (w : D) (x : D) : prod w (-x) = -prod w x := by
    apply ContinuousLinearMap.ext;intro y;exact map_neg (ASDAdjoint.FrobeniusEnd.toEnd _ w) _
  have hcyc (x : D₀) : inner ℝ (prod v.val j.val) x.val =
      -inner ℝ (prod j.val v.val) x.val := by
    rw [prodRight,ha,hnR,inner_neg_right]
    have eq : inner ℝ (prod j.val v.val) x.val = inner ℝ v.val (prod x.val j.val) := by
      rw [prodRight,ha,hnR,inner_neg_right,real_inner_comm (prod x.val j.val) v.val,
        prodLeft,ha,hnL,inner_neg_right]
    rw [eq]
  have hi (x y : D₀) : inner ℝ (eid F) (prod x.val y.val) = - inner ℝ y x := by
    rw [real_inner_comm,prodLeft,ha,hnL,inner_neg_right]
    rfl
  have hjL (x : D₀) : inner ℝ v.val (prod j.val x.val) = (1/2 : ℝ) * inner ℝ x z := by
    rw [real_inner_comm,prodLeft,ha,hnL,inner_neg_right]
    change _ = (1/2 : ℝ) * inner ℝ x.val z.val
    rw [hz,inner_sub_right,real_inner_comm (prod v.val j.val) x.val,
      real_inner_comm (prod j.val v.val) x.val,hcyc]
    ring
  have hjR (x : D₀) : inner ℝ v.val (prod x.val j.val) = -(1/2 : ℝ) * inner ℝ x z := by
    rw [real_inner_comm,prodRight,ha,hnR,inner_neg_right]
    change _ = -(1/2 : ℝ) * inner ℝ x.val z.val
    rw [hz,inner_sub_right,real_inner_comm (prod v.val j.val) x.val,
      real_inner_comm (prod j.val v.val) x.val,hcyc]
    ring
  have sL : prod (t • eid F + s • j.val) a.val = t • a.val + s • prod j.val a.val := by
    apply ContinuousLinearMap.ext;intro x;rfl
  have sR : prod b.val (t • eid F + s • j.val) = t • b.val + s • prod b.val j.val := by
    apply ContinuousLinearMap.ext;intro x
    let B := (ASDAdjoint.AdjointFiber.toEnd _ b).restrictScalars ℝ
    change B (t • x + s • (ASDAdjoint.AdjointFiber.toEnd _ j x)) =
      t • B x + s • B (ASDAdjoint.AdjointFiber.toEnd _ j x)
    rw [map_add,map_smul,map_smul]
  rw [sL,sR]
  simp only [inner_add_left,inner_sub_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,eid_zero,hi,hjL,hjR]
  have he (x : D₀) : inner ℝ v.val x.val = inner ℝ x v := real_inner_comm _ _
  rw [he,he,real_inner_comm j b]
  ring

end

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [CompleteSpace F]
local notation "D" => ASDAdjoint.FrobeniusEnd F
local notation "D₀" => ASDAdjoint.AdjointFiber F

private theorem rot (v : D₀) (x l t : ℝ) (j : D₀)
    (hd : Module.finrank ℂ F = 2) (hj : ‖j‖ = 1) :
    ‖(l • eid F + v.val) - (t • eid F + x • j.val)‖^2 =
    ‖v-x•j‖^2 + ‖l•j-t•j‖^2 := by
  rw [add_sub_add_comm,← sub_smul,← sub_smul]
  change ‖(l-t) • eid F + (v-x•j).val‖^2 = _
  rw [qsq hd,norm_smul,hj,mul_one,Real.norm_eq_abs,sq_abs,add_comm]

private theorem driftCost (A B : D₀) (u : D) (hu : prod (star u) u = eid F)
    (hu' : prod u (star u) = eid F) :
    ‖prod u A.val - prod B.val u‖ ^ 2 ≤ 2*(‖A‖^2+‖B‖^2) := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (prod u A.val) (prod B.val u)) 2
  rw [leftIso _ _ hu,rightIso _ _ hu'] at ht
  exact ht.trans (show (‖A‖+‖B‖)^2 ≤ _ from by nlinarith [sq_nonneg (‖A‖-‖B‖)])

private theorem driftRow (A B a b : D₀) (u h Q : D) (m x y ε φ δ : ℝ)
    (hu : prod (star u) u = eid F) (hu' : prod u (star u) = eid F)
    (hQ : Q = prod u A.val - prod B.val u)
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hφ : 0 ≤ φ) (hxy : x+y ≤ ε)
    (hδ : m*ε = δ)
    (ha : ∀ v, ‖ASDAdjoint.AdjointFiber.toEnd F a v‖ ≤ m*φ*x*‖v‖)
    (hb : ∀ v, ‖ASDAdjoint.AdjointFiber.toEnd F b v‖ ≤ m*φ*y*‖v‖) :
    3/4 * ‖Q‖^2 ≤ 2*(‖A-a‖^2+‖B-b‖^2) +
      inner ℝ Q (prod h a.val - prod b.val h) +
      δ/2 * (‖Q‖^2 + φ^2 * ‖u-h‖^2) := by
  let T := prod (u-h) a.val - prod b.val (u-h)
  let R := prod u (A-a).val - prod (B-b).val u
  have hT : ‖T‖ ≤ δ * (φ*‖u-h‖) := by
    refine (norm_sub_le _ _).trans ((add_le_add
      (actBoundRight a _ (by positivity) ha (u-h))
      (actBound b.val _ (by positivity) hb (u-h))).trans ?_)
    rw [← hδ]
    calc
      _ = m * (x+y) * (φ*‖u-h‖) := by ring
      _ ≤ _ := by gcongr
  have eQ : Q = R + (prod h a.val - prod b.val h) + T := by
    rw [hQ]
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [T,R,prod,ASDAdjoint.FrobeniusEnd.toEnd]
    simp only [Submodule.coe_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hR : ‖R‖^2 ≤ 2*(‖A-a‖^2+‖B-b‖^2) := driftCost _ _ u hu hu'
  have hQR := real_inner_le_norm Q R
  have hQT := (real_inner_le_norm Q T).trans (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
  have hδ0 : 0 ≤ δ := hδ ▸ mul_nonneg hm (le_trans (add_nonneg hx hy) hxy)
  have hQT' : inner ℝ Q T ≤ δ/2 * (‖Q‖^2 + φ^2*‖u-h‖^2) := by
    nlinarith only [hQT,mul_nonneg hδ0 (sq_nonneg (‖Q‖-φ*‖u-h‖))]
  have hqq := congrArg (fun z => inner ℝ Q z) eQ
  change inner ℝ Q Q = inner ℝ Q (R + (prod h a.val - prod b.val h) + T) at hqq
  rw [real_inner_self_eq_norm_sq,inner_add_right,inner_add_right] at hqq
  nlinarith only [hqq,hQT',hQR,hR,sq_nonneg (‖Q‖ - 2*‖R‖)]

private theorem readLimits (j : D₀) (hd : Module.finrank ℂ F = 2) (hj : ‖j‖=1)
    (f : ℕ → D) (g : D) (s t : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 g))
    (ha : Tendsto (fun n => ‖f n - (t n • eid F + s n • j.val)‖^2) atTop (𝓝 0)) :
    Tendsto t atTop (𝓝 (inner ℝ (eid F) g)) ∧
    Tendsto s atTop (𝓝 (inner ℝ j.val g)) ∧
    g = (inner ℝ (eid F) g) • eid F + (inner ℝ j.val g) • j.val := by
  let a n := t n • eid F + s n • j.val
  have hr : Tendsto (fun n => f n - a n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ha.sqrt
  have hu : Tendsto a atTop (𝓝 g) := by
    simpa only [sub_sub_cancel,sub_zero] using hf.sub hr
  have ht : Tendsto t atTop (𝓝 (inner ℝ (eid F) g)) := by
    refine (tendsto_const_nhds.inner hu).congr' (Eventually.of_forall fun n => ?_)
    simp only [a,inner_add_right,real_inner_smul_right,eid_zero,real_inner_self_eq_norm_sq,
      eid_norm hd,one_pow,mul_one,mul_zero,add_zero]
  have hs : Tendsto s atTop (𝓝 (inner ℝ j.val g)) := by
    refine (tendsto_const_nhds.inner hu).congr' (Eventually.of_forall fun n => ?_)
    simp only [a,inner_add_right,real_inner_smul_right,real_inner_comm (eid F) j.val,
      eid_zero,real_inner_self_eq_norm_sq,show ‖j.val‖=1 from hj,one_pow,mul_one,mul_zero,zero_add]
  exact ⟨ht,hs,tendsto_nhds_unique hu ((ht.smul tendsto_const_nhds).add
    (hs.smul tendsto_const_nhds))⟩

private theorem prodSubL (a b c : D) : prod (a-b) c = prod a c - prod b c := by
  apply ContinuousLinearMap.ext;intro y;rfl
private theorem prodSubR (a b c : D) : prod a (b-c) = prod a b - prod a c := by
  apply ContinuousLinearMap.ext;intro y;exact map_sub (ASDAdjoint.FrobeniusEnd.toEnd _ a) _ _
private theorem commRows (B V K DV : D) :
    prod DV K + prod V (prod K B - prod B K) -
       (prod (prod K B - prod B K) V + prod K DV) +
       (prod B (prod V K - prod K V) - prod (prod V K - prod K V) B) =
    prod (DV + (prod B V - prod V B)) K - prod K (DV + (prod B V - prod V B)) := by
  have addL (a b c : D) : prod (a+b) c = prod a c + prod b c := by
    apply ContinuousLinearMap.ext;intro y;rfl
  have addR (a b c : D) : prod a (b+c) = prod a b + prod a c := by
    apply ContinuousLinearMap.ext;intro y;exact map_add (ASDAdjoint.FrobeniusEnd.toEnd _ a) _ _
  have assoc (a b c : D) : prod (prod a b) c = prod a (prod b c) := rfl
  simp only [addL,addR,prodSubL,prodSubR,assoc]
  abel
private theorem corrRows (B U V F₀ Z₀ M : D) (r : ℝ) (he : U = r • eid F + V)
    (ht : M + prod Z₀ U = prod U F₀) :
    M + (prod B V - prod V B) = prod U (F₀ - B) - prod (Z₀ - B) U := by
  have central : prod B (r • eid F) = prod (r • eid F) B := by
    apply ContinuousLinearMap.ext
    intro t
    exact map_smul ((ASDAdjoint.FrobeniusEnd.toEnd _ B).restrictScalars ℝ) r t
  have hv : V = U-r • eid F := by rw [he,add_sub_cancel_left]
  rw [hv,prodSubR,prodSubL,prodSubR,prodSubL,central,eq_sub_of_add_eq ht]
  abel

end

private theorem smallDistance {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (Y : ℕ → P → ℝ) (hY : ∀ n, Integrable (Y n) μ)
    (hp : ∀ n q, 0 ≤ Y n q)
    (h0 : Tendsto (fun n => ∫ q, Y n q ∂μ) atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ᵐ q ∂μ, Tendsto (fun n => Y (i n) q) atTop (𝓝 0) := by
  let f (n : ℕ) := (hY n).toL1 (Y n)
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine h0.congr' (Eventually.of_forall fun n => ?_)
    change _ = ‖(hY n).toL1 (Y n)‖
    rw [L1.norm_of_fun_eq_integral_norm]
    simp only [Real.norm_of_nonneg (hp n _)]
  obtain ⟨i,hi,h⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  refine ⟨i,hi,?_⟩
  have hh : ∀ᵐ q ∂μ, ∀ n, f n q = Y n q := ae_all_iff.mpr fun n => (hY n).coeFn_toL1
  filter_upwards [hh,h,Lp.coeFn_zero ℝ 1 μ] with q hq hq' hq''
  change (0 : Lp ℝ 1 μ) q = 0 at hq''
  rw [hq''] at hq'
  exact hq'.congr' (Eventually.of_forall fun n => hq _)

section
open ASDWeightedGauge
variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (H : ASDWeightedGauge.EndGeometry E)
local notation "P" => ASDGeometry.Complement G

private theorem unitaryProducts (u : ASDConfiguration.SmoothGauge E) (q : P) :
    let T : ASDAdjoint.FrobeniusEnd (E.Fiber q) := (u.map q).toContinuousLinearMap
    prod (star T) T = eid (E.Fiber q) ∧ prod T (star T) = eid (E.Fiber q) := by
  let T : ASDAdjoint.FrobeniusEnd (E.Fiber q) := (u.map q).toContinuousLinearMap
  have hi : star T = (show ASDAdjoint.FrobeniusEnd (E.Fiber q) from
      (u.map q).symm.toContinuousLinearMap) :=
    (unitary_inverse_is_adjoint (u.map q) (u.hermitian q)).symm
  change prod (star T) T = _ ∧ prod T (star T) = _
  rw [hi]
  exact ⟨ContinuousLinearMap.ext fun v => (u.map q).symm_apply_apply v,
    ContinuousLinearMap.ext fun v => (u.map q).apply_symm_apply v⟩

private theorem splitGauge (u : ASDConfiguration.SmoothGauge E)
    (hU : SmoothEndSection E H (fun q => (u.map q).toContinuousLinearMap)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∃ r : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ r ∧ ∃ v : ASDAdjoint.Section E,
      SmoothEndSection E H (fun q => (v q).val) ∧
      ∀ q, (show ASDAdjoint.FrobeniusEnd (E.Fiber q) from (u.map q).toContinuousLinearMap) =
         r q • eid (E.Fiber q) + (v q).val := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let T : EndSection E := fun q => (u.map q).toContinuousLinearMap
  let I₀ : EndSection E := fun q => eid (E.Fiber q)
  let τ (q : P) := LinearMap.trace ℂ (E.Fiber q) (u.map q).toContinuousLinearMap.toLinearMap
  have hτ := end_trace_smooth E H _ hU
  have hSum (q : P) (v : E.Fiber q) : u.map q v + (u.map q).symm v = τ q • v := by
    obtain ⟨b,lam,μ,hlam,hμ,hprod,htrace⟩ := gauge_eigen_data E H u q
    have hilam : (u.map q).symm (b 0) = μ • b 0 := by
      apply (u.map q).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, hlam, smul_smul, mul_comm μ lam, hprod, one_smul]
    have hiμ : (u.map q).symm (b 1) = lam • b 1 := by
      apply (u.map q).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, hμ, smul_smul, hprod, one_smul]
    let L : E.Fiber q →L[ℂ] E.Fiber q :=
      (u.map q).toContinuousLinearMap + (u.map q).symm.toContinuousLinearMap
    let R : E.Fiber q →L[ℂ] E.Fiber q := τ q • ContinuousLinearMap.id ℂ _
    have he : L.toLinearMap = R.toLinearMap := by
      apply b.toBasis.ext
      intro i
      fin_cases i
      · change u.map q (b 0) + (u.map q).symm (b 0) = τ q • b 0
        rw [hlam,hilam,← add_smul]
        exact congrArg (· • b 0) htrace.symm
      · change u.map q (b 1) + (u.map q).symm (b 1) = τ q • b 1
        rw [hμ,hiμ,← add_smul,add_comm μ lam]
        exact congrArg (· • b 1) htrace.symm
    exact DFunLike.congr_fun he v
  let r (q : P) := (τ q).re / 2
  have hr : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ r := by
    have hreal : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (τ q).re) :=
      Complex.reCLM.contDiff.contMDiff.comp hτ
    simp only [r,div_eq_mul_inv]
    exact hreal.mul (contMDiff_const (c := (2:ℝ)⁻¹))
  have ht (q : P) : τ q = (2:ℂ) * ↑(r q) := by
    obtain ⟨b,lam,μ,hlam,_,hprod,htrace⟩ := gauge_eigen_data E H u q
    have hnorm : inner ℂ (u.map q (b 0)) (u.map q (b 0)) = inner ℂ (b 0) (b 0) :=
      u.hermitian q (b 0) (b 0)
    rw [hlam,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one] at hnorm
    have hunit : starRingEnd ℂ lam * lam = 1 := by simpa using hnorm
    have hc : starRingEnd ℂ lam = μ := by rw [← one_mul μ,← hunit,mul_assoc,hprod,mul_one]
    change τ q = lam + μ at htrace
    unfold r
    rw [htrace,← hc]
    apply Complex.ext <;> simp <;> ring
  have hI : SmoothEndSection E H I₀ := by
    have hh := smooth_end_affine E H T hU 0 1
    simp only [zero_smul,one_smul,zero_add] at hh
    exact hh
  have hm (q : P) : T q - r q • I₀ q ∈ ASDAdjoint.adjointSubmodule (E.Fiber q) := by
    have hi : star (T q) = (show ASDAdjoint.FrobeniusEnd (E.Fiber q) from
        (u.map q).symm.toContinuousLinearMap) :=
      (unitary_inverse_is_adjoint (u.map q) (u.hermitian q)).symm
    have he : T q + star (T q) = r q • I₀ q + r q • I₀ q := by
      rw [hi,← IsScalarTower.algebraMap_smul ℂ (r q) (I₀ q)]
      apply ContinuousLinearMap.ext
      intro v
      change u.map q v + (u.map q).symm v = (r q : ℂ) • v + (r q : ℂ) • v
      rw [hSum,ht,mul_smul,two_smul]
    constructor
    · change star (T q - r q • I₀ q) = -(T q - r q • I₀ q)
      rw [star_sub,star_smul,show star (r q) = r q from star_trivial _,
        show star (I₀ q) = I₀ q from ContinuousLinearMap.adjoint_id]
      rw [show star (T q) = r q • I₀ q + r q • I₀ q - T q from eq_sub_of_add_eq (by rw [add_comm,he])]
      abel
    · change ASDAdjoint.FrobeniusEnd.trace _ (T q - r q • I₀ q) = 0
      have hd : Module.finrank ℂ (E.Fiber q) = 2 := by
        have hq := FiberBundle.mem_baseSet_trivializationAt EndModel (EndFiber E) q
        simpa [SU2Model] using (H.unitaryFrame q q hq).toLinearEquiv.finrank_eq
      have htr : ASDAdjoint.FrobeniusEnd.trace _ (I₀ q) = (2 : ℂ) := by
        change LinearMap.trace ℂ (E.Fiber q) LinearMap.id = 2
        rw [LinearMap.trace_id,hd];norm_num
      rw [map_sub,map_smul,htr]
      change τ q - r q • (2:ℂ) = 0
      rw [ht,Complex.real_smul,mul_comm,sub_self]
  let v : ASDAdjoint.Section E := fun q => ⟨_,hm q⟩
  refine ⟨r,hr,v,?_,fun q => (show T q = r q • I₀ q + (T q - r q • I₀ q) by abel)⟩
  intro q
  exact (hU q).sub_section ((hr q).smul_section (hI q))

end

private theorem differentialRows :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let Tan := TangentSpace (𝓡 4) (M := P)
  let T := ASDAdjoint.CovariantTensor E 0
  let Adj := ASDAdjoint.Fiber E
  let Tensor := ASDAdjoint.CovariantTensor E 1
  ∀ β : Tensor, ∀ DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β),
  ∀ j : T, SmoothTensor ad j → (∀ q v, DA.val (fun p => j p 0) q v = 0) →
  ∀ (x : ArrowCore S) (f z : ConnCore S), coreArrow S x f z →
  let U₀ : ASDWeightedGauge.EndSection E := fun q => (x.val.map q).toContinuousLinearMap
  let d := fun (V : T) (q : P) (i : Fin 4) =>
     DA.val (fun p => V p 0) q (metricFrame g q i)
  let a : Tensor := f.val.val - β
  let b' : Tensor := z.val.val - β
  ∃ (r : P → ℝ) (V W U : T),
    SmoothTensor ad V ∧ SmoothTensor ad W ∧ SmoothTensor ad U ∧
    (∀ q, U₀ q = r q • eid (E.Fiber q) + (V q 0).val) ∧
    (∀ q, W q 0 = r q • j q 0) ∧
    (∀ q, U q 0 = originalAdjointCommutator (E.Fiber q) (V q 0) (j q 0)) ∧
    ∀ q i,
      let v := metricFrame g q i
      let l := mvfderiv (𝓡 4) r q v
      d U q i = originalAdjointCommutator (E.Fiber q) (d V q i) (j q 0) ∧
      d W q i = l • j q 0 ∧
      l • eid (E.Fiber q) + (d V q i).val =
        prod (U₀ q) (a q ![v]).val - prod (b' q ![v]).val (U₀ q) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro Tan T Adj Tensor β DA
  intro j hj hpar x f z hx U₀ d a b'
  let DE := S.nativeEnd
  let ES := ASDWeightedGauge.EndSection E
  let SE := ASDWeightedGauge.SmoothEndSection E H
  let Asect := ASDAdjoint.Section E
  let SA := ASDAdjoint.SmoothSection E J
  let inc (t : Asect) : ES := fun p => (t p).val
  let asTensor (t : Asect) : T := fun p =>
    ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => Tan p) (t p)
  have hT (t : Asect) (ht : SA t) : SmoothTensor ad (asTensor t) := by
    apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J _).mpr
    intro U _ X _ p _
    exact (ht p).contMDiffWithinAt
  have hU : SE U₀ :=
    gauge_zero_tensor_gives_smooth_end_section S
      (ASDWeightedGauge.gaugeTensor E (ASDWeightedGauge.ContinuousGauge.ofSmooth E x.val)) x.property.2.1
  obtain ⟨r,hr,v,hv,hu⟩ := splitGauge E H x.val hU
  let I₀ : ES := fun p => eid (E.Fiber p)
  let k : Asect := fun p => j p 0
  have hk : SA k := original_smooth_scalar_tensor_has_smooth_native_section E J j hj
  have hke : SE (inc k) := fun p =>
    (adjointSection_contMDiffAt_iff_endSection E J H k p).mp (hk p)
  have hva : SA v := fun p =>
    (adjointSection_contMDiffAt_iff_endSection E J H v p).mpr (hv p)
  let w : Asect := r • k
  have hw : SA w := fun p => (hr p).smul_section (hk p)
  let vk : ES := fun p => prod (inc v p) (inc k p)
  let kv : ES := fun p => prod (inc k p) (inc v p)
  let aU : Asect := fun p => originalAdjointCommutator (E.Fiber p) (v p) (k p)
  have hvk : SE vk := originalSmoothEnd_product S _ _ hv hke
  have hkv : SE kv := originalSmoothEnd_product S _ _ hke hv
  have hbr (p : P) (m n : Adj p) :
      (originalAdjointCommutator (E.Fiber p) m n).val = prod m.val n.val - prod n.val m.val := by
    apply ContinuousLinearMap.ext
    intro t
    exact original_adjoint_commutator_toEnd_apply _ _ _ _
  have heU : inc aU = vk - kv := funext fun p => hbr p _ _
  have hsu : SE (inc aU) := by
    rw [heU]
    exact fun p => (hvk p).sub_section (hkv p)
  have hau : SA aU := fun p => (adjointSection_contMDiffAt_iff_endSection E J H aU p).mpr (hsu p)
  have hI : SE I₀ := by
    have hh := smooth_end_affine E H U₀ hU 0 1
    simp only [zero_smul,one_smul,zero_add] at hh
    exact hh
  let cI : ES := r • I₀
  have hc : SE cI := fun p => (hr p).smul_section (hI p)
  refine ⟨r,asTensor v,asTensor w,asTensor aU,hT v hva,hT w hw,hT aU hau,hu,
    fun _ => rfl,fun _ => rfl,?_⟩
  intro q i p l
  let Z := ASDWeightedGauge.EndFiber E q
  let B := (β q (fun _ => p)).val
  have hadd (t s : ES) (ht : SE t) (hs : SE s) :
      DE.val (t+s) q p = DE.val t q p + DE.val s q p := by
    have he := DE.val.isCovariantDerivativeOnUniv.add
      ((ht q).mdifferentiableAt (by simp)) ((hs q).mdifferentiableAt (by simp))
    rw [he,ContinuousLinearMap.add_apply]
  have hadj (t : Asect) (ht : SA t) :
      (DA.val t q p).val = DE.val (inc t) q p + (prod B (inc t q) - prod (inc t q) B) := by
    have h₁ : (DA.val t q p).val - (Dref.val t q p).val =
        prod B (inc t q) - prod (inc t q) B :=
      originalNativeAdjoint_difference_on_smoothSection S β DA t ht q p
    rw [adjoint_end_nativeDerivative_eq E J H Aref Dref DE t ht q p] at h₁
    exact (sub_eq_iff_eq_add.mp h₁).trans (add_comm _ _)
  refine ⟨?_,?_,?_⟩
  · have h₀ := hadd _ _ hsu hkv
    rw [heU,sub_add_cancel] at h₀
    have h₁ : DE.val vk q p =
        prod (DE.val (inc v) q p) (inc k q) + prod (inc v q) (DE.val (inc k) q p) :=
      originalNativeEndCovariantDerivative_product S (inc v) (inc k) hv hke hvk q p
    have h₂ : DE.val kv q p =
        prod (DE.val (inc k) q p) (inc v q) + prod (inc k q) (DE.val (inc v) q p) :=
      originalNativeEndCovariantDerivative_product S (inc k) (inc v) hke hv hkv q p
    have hk₀ := hadj k hk
    rw [show DA.val k q p = 0 from hpar q p] at hk₀
    have hk' : DE.val (inc k) q p = prod (inc k q) B - prod B (inc k q) := by
      change (0 : Z) = _ at hk₀
      exact (eq_neg_of_add_eq_zero_left hk₀.symm).trans (neg_sub _ _)
    have hs₀ : DE.val (inc aU) q p = DE.val vk q p - DE.val kv q p := by
      rw [heU]; exact eq_sub_of_add_eq h₀.symm
    apply Subtype.ext
    change (DA.val aU q p).val =
      (originalAdjointCommutator (E.Fiber q) (DA.val v q p) (k q)).val
    rw [hbr,hadj aU hau,hadj v hva,hs₀,h₁,h₂,hk',heU]
    exact commRows B (inc v q) (inc k q) (DE.val (inc v) q p)
  · have hl := DA.val.isCovariantDerivativeOnUniv.leibniz (σ := k) (g := r)
      ((hk q).mdifferentiableAt (by simp)) ((hr q).mdifferentiableAt (by simp))
    have hh := congrArg (fun F : Tan q →L[ℝ] Adj q => F p) hl
    change DA.val w q p = r q • DA.val k q p + l • k q at hh
    rw [show DA.val k q p = 0 from hpar q p,smul_zero,zero_add] at hh
    exact hh
  · have hid : DE.val I₀ q p = 0 := by
      have hz : DE.val I₀ q p = DE.val I₀ q p + DE.val I₀ q p :=
        originalNativeEndCovariantDerivative_product S I₀ I₀ hI hI hI q p
      exact (add_left_cancel (show DE.val I₀ q p + 0 = DE.val I₀ q p + DE.val I₀ q p by
        rw [add_zero];exact hz)).symm
    have h₁ := DE.val.isCovariantDerivativeOnUniv.leibniz (σ := I₀) (g := r)
      ((hI q).mdifferentiableAt (by simp)) ((hr q).mdifferentiableAt (by simp))
    have hh := congrArg (fun F : Tan q →L[ℝ] Z => F p) h₁
    change DE.val cI q p = r q • DE.val I₀ q p + l • I₀ q at hh
    rw [hid,smul_zero,zero_add] at hh
    have hde : DE.val U₀ q p = l • I₀ q + DE.val (inc v) q p := by
      rw [show U₀ = cI + inc v from funext hu,hadd _ _ hc hv,hh]
    have hcore (t : E.Fiber q) := hx q p t
    dsimp only at hcore
    simp only [smooth_gauge_first_tensor_is_literal_native_connection] at hcore
    change l • I₀ q + (DA.val v q p).val = _
    rw [hadj _ hva,← add_assoc,← hde,
      show (![p] : Fin 1 → Tan q) = fun _ => p by funext j; fin_cases j; rfl]
    refine corrRows B (U₀ q) (inc v q) (f.val.val q (fun _ => p)).val
      (z.val.val q (fun _ => p)).val (DE.val U₀ q p) (r q) (hu q) ?_
    apply ContinuousLinearMap.ext
    intro t
    exact hcore t

private theorem discrepancy {P Z : Type*} [MeasurableSpace P] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {μ : Measure P} (u v : Lp Z 2 μ) :
    Integrable (fun p => ‖u p - v p‖^2) μ ∧
    (∫ p, ‖u p - v p‖^2 ∂μ) = ‖u-v‖^2 := by
  have h := (Lp.memLp u).sub (Lp.memLp v)
  refine ⟨(memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h,?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with p hp
  simp only [hp,real_inner_self_eq_norm_sq,Pi.sub_apply]

private theorem oneApproximation :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let Tan := TangentSpace (𝓡 4) (M := P)
  let T := ASDAdjoint.CovariantTensor E 0
  let Adj := ASDAdjoint.Fiber E
  let Tensor := ASDAdjoint.CovariantTensor E 1
  ∀ β : Tensor, ∀ DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β),
  let A := ASDAdjoint.addToConnection E Aref β
  let μ := S.measure
  let φ := S.weight
  Measured S →
  ∀ j : T, SmoothTensor ad j → (∀ q, ‖j q 0‖ = 1) →
    (∀ q v, DA.val (fun p => j p 0) q v = 0) →
  let One := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
  let d := fun (V : T) (q : P) (i : Fin 4) =>
    DA.val (fun p => V p 0) q (metricFrame g q i)
  let energy := fun (V : T) (q : P) => ∑ i : Fin 4, ‖d V q i‖^2
  let Fit := fun (V : T) => SmoothTensor ad V ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ‖V q 0‖ ≤ B) ∧ Integrable (energy V) μ
  let row := fun (a : ASDAdjoint.CovariantTensor E 1) (V : T) (q : P) =>
    ∑ i : Fin 4, inner ℝ (a q ![metricFrame g q i]) (d V q i)
  let sliced := fun (a : ASDAdjoint.CovariantTensor E 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref S.order φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q
  ∀ H₀ : ℝ, 0 < H₀ →
    (∀ V : T, Fit V →
      (∃ s : ℝ,
        Integrable (fun q : P => φ q^2 * ‖V q 0 - s • j q 0‖^2) μ ∧
        (∫ q, φ q^2 * ‖V q 0 - s • j q 0‖^2 ∂μ) ≤ H₀ * (∫ q, energy V q ∂μ)) ∧
      ∀ A₀ : S.Configuration, ASDLinearization.RepresentsBackground
        E J S.atlas g μ S.reference Dref S.order A₀ β →
      ∀ a : ASDAdjoint.CovariantTensor E 1, sliced a →
        Integrable (row a V) μ ∧ (∫ q, row a V q ∂μ) = 0) →
  ∀ A₀ : S.Configuration, ASDLinearization.RepresentsBackground
      E J S.atlas g μ S.reference Dref S.order A₀ β →
  ∀ (a b' : Tensor) (l r : S.Configuration),
    ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order l (β+a) →
    ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order r (β+b') →
    sliced a → sliced b' →
  ∀ c x y ε : ℝ, 0 < c → 0 ≤ x → 0 ≤ y → x+y ≤ ε →
    (∀ q, 0 < φ q) → c*ε = (4*(1+H₀))⁻¹/2 →
    (∀ᵐ q ∂μ, ∀ i : Fin 4, ∀ v : E.Fiber q,
      ‖ASDAdjoint.AdjointFiber.toEnd _ (a q ![metricFrame g q i]) v‖ ≤ c*φ q*x*‖v‖) →
    (∀ᵐ q ∂μ, ∀ i : Fin 4, ∀ v : E.Fiber q,
      ‖ASDAdjoint.AdjointFiber.toEnd _ (b' q ![metricFrame g q i]) v‖ ≤ c*φ q*y*‖v‖) →
  ∀ (u : ArrowCore S) (f z : ConnCore S), coreArrow S u f z →
    ∃ s t : ℝ, ∃ cost : P → ℝ,
      (∀ q, cost q = φ q^2 * ‖(show ASDAdjoint.FrobeniusEnd (E.Fiber q) from
        (u.val.map q).toContinuousLinearMap) - (t • eid (E.Fiber q) + s • (j q 0).val)‖^2) ∧
      Integrable cost μ ∧ (∫ q, cost q ∂μ) ≤
       8*H₀*(‖(connRead S f).ofLp 0 - l.val.ofLp 0‖^2 +
              ‖(connRead S z).ofLp 0 - r.val.ofLp 0‖^2) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro Tan T Adj Tensor β DA
  intro A μ φ hm j hj hj0 hpar One d energy Fit row sliced H₀ hH htest
  intro A₀ hback a b' l r₀ ha hb hsa hsb c x y ε hc hx hy hxy hp heps hma hmb u f z har
  letI : BorelSpace P := ⟨rfl⟩
  let δ := (4*(1+H₀))⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  let U₀ : ASDWeightedGauge.EndSection E := fun q => (u.val.map q).toContinuousLinearMap
  let aₙ : Tensor := f.val.val - β
  let bₙ : Tensor := z.val.val - β
  have hAdj := fun q => (hm.1 q).1
  have hTan := fun q => (hm.1 q).2.2.2
  have hdim (q : P) : Module.finrank ℂ (E.Fiber q) = 2 := by
    have hq := FiberBundle.mem_baseSet_trivializationAt ASDWeightedGauge.EndModel
      (ASDWeightedGauge.EndFiber E) q
    simpa [SU2Model] using (H.unitaryFrame q q hq).toLinearEquiv.finrank_eq
  obtain ⟨r,V,W,U,hsV₀,hsW₀,hsU₀,hv₀,hw₀,hu₀,hder⟩ :=
    differentialRows S β DA j hj hpar u f z har
  have hv₁ (q : P) : U₀ q = r q • eid (E.Fiber q) + (V q 0).val := hv₀ q
  have hw₁ (q : P) (i : Fin 4) :
      d W q i = mvfderiv (𝓡 4) r q (metricFrame g q i) • j q 0 := (hder q i).2.1
  have hu₁ (q : P) (i : Fin 4) :
      d U q i = originalAdjointCommutator (E.Fiber q) (d V q i) (j q 0) := (hder q i).1
  have hOneSub (q : P) (F₀ F₁ : Tan q [×1]→L[ℝ] Adj q) :
      One q F₀ - One q F₁ = One q (F₀-F₁) := (map_sub (One q) _ _).symm
  have hunit (q : P) : ‖U₀ q‖ = 1 := by
    have h := leftIso _ (eid (E.Fiber q)) (unitaryProducts E u.val q).1
    exact h.trans (eid_norm (hdim q))
  have hnorm (q : P) : r q ^ 2 + ‖V q 0‖ ^ 2 = 1 := by
    rw [← qsq (hdim q),← hv₀,show ‖(show ASDAdjoint.FrobeniusEnd (E.Fiber q) from
      (u.val.map q).toContinuousLinearMap)‖ = 1 from hunit q,one_pow]
  have hvB (q : P) : ‖V q 0‖ ≤ 1 := by nlinarith [hnorm q,sq_nonneg (r q)]
  have hwB (q : P) : ‖W q 0‖ ≤ 1 := by
    rw [hw₀,norm_smul,hj0,mul_one,Real.norm_eq_abs]
    nlinarith [hnorm q,sq_nonneg ‖V q 0‖,sq_abs (r q)]
  let ζ := fun q => CFCMetricReadout.originalFiberIsometry (V := Adj) ad q b
  let br := originalModelCFCCommutator ASDDomains.coefficientDimension b
  have hbr (q : P) (m : Adj q) :
      ‖originalAdjointCommutator (E.Fiber q) m (j q 0)‖ ≤ ‖br‖ * ‖m‖ := by
    rw [← (ζ q).norm_map,show ζ q (originalAdjointCommutator (E.Fiber q) m (j q 0)) =
      br (ζ q m) (ζ q (j q 0)) from nativeBracketHasFixedCFCValue E J _ b q m (j q 0)]
    refine ((br (ζ q m)).le_opNorm _).trans ?_
    rw [LinearIsometry.norm_map,hj0,mul_one]
    exact (br.le_opNorm _).trans_eq (by rw [LinearIsometry.norm_map])
  have hRank (q : P) (U : Tan q [×1]→L[ℝ] Adj q) :
      ‖One q U‖^2 = ∑ i : Fin 4, ‖U ![metricFrame g q i]‖^2 := by
    have hs₁ := CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj)
      ad g q b (CFCMetricReadout.originalMetricONB g q) U
    simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply] at hs₁
    refine hs₁.trans ?_
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4))
    intro t
    have he₁ : (fun i : Fin 1 => metricFrame g q (t i)) =
        ![metricFrame g q ((Equiv.funUnique (Fin 1) (Fin 4)) t)] := by
      funext i
      fin_cases i
      rfl
    exact congrArg (fun v : Fin 1 → Tan q => ‖U v‖ ^ 2) he₁
  let diff (U : T) (hU : SmoothTensor ad U) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g A DA U hU 1
  have hDiff (U : T) (hU : SmoothTensor ad U) (q : P) (i : Fin 4) :
      diff U hU q ![metricFrame g q i] = d U q i := by
    refine (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA U hU 1 q)
      ![metricFrame g q i]).trans ?_
    rw [show (![metricFrame g q i] : Fin 1 → Tan q) = fun _ => metricFrame g q i by
      funext k;fin_cases k;rfl]
    exact original_adjoint_scalar_first_native_jet_value E J g DA.val U q _
  have one_read (R : ASDAdjoint.CovariantTensor E 1) (q : P) :
      weightedJet ad g Dref.val b (fun _ => 1) R 0 q = One q (R q) := by
    apply WithLp.ofLp_injective 2
    funext t
    change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val R 0 q
      (fun l => metricFrame g q (t.1 l))) t.2 = metricFiberCoefficient ad b q
      (R q (fun l => metricFrame g q (t.1 l))) t.2
    simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self] <;> rfl
  have hDG (V : T) (hv : SmoothTensor ad V) : Measurable (energy V) := by
    have hd : SmoothTensor ad (diff V hv) :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A DA V hv 1
    let Z₁ := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
    have hM₁ : @Measurable P Z₁ (borel P) (borel Z₁)
        (weightedJet ad g Dref.val b (fun _ => 1) (diff V hv) 0) :=
     OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 1 (diff V hv) hd (fun _ => 1) measurable_const 0
    rw [← BorelSpace.measurable_eq (α := Z₁)] at hM₁
    have he : energy V = (fun q => ‖weightedJet ad g Dref.val b (fun _ => 1) (diff V hv) 0 q‖^2) := by
      funext q
      rw [one_read,hRank]
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun v => ‖v‖^2) (hDiff V hv q i).symm)
    rw [he]
    exact hM₁.norm.pow_const _
  let Z₁ := JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0
  have hconn (k : ConnCore S) :
      ∀ᵐ q ∂μ, (connRead S k).ofLp 0 q = One q (k.val.val q) := by
    filter_upwards [(k.val.property.2 0).coeFn_toLp] with q hq
    exact hq.trans (one_read _ q)
  have hread (l : S.Configuration) (a : Tensor) (h : ASDLinearization.RepresentsBackground
      E J S.atlas g μ S.reference Dref S.order l a) :
      ∀ᵐ q ∂μ, l.val.ofLp 0 q = One q (a q) := by
    filter_upwards [h] with q hq
    rw [one_smul] at hq
    refine hq.symm.trans ?_
    apply PiLp.ext
    intro i
    change 1 * metricFiberCoefficient ad b q (a q (fun x => metricFrame g q (i.1 x))) i.2 = _
    exact one_mul _
  let e (q : P) := energy V q + energy W q
  let Q (q : P) (i : Fin 4) : ASDWeightedGauge.EndFiber E q :=
    (mvfderiv (𝓡 4) r q (metricFrame g q i) : ℝ) • eid (E.Fiber q) + (d V q i).val
  have hQ (q : P) (i : Fin 4) :
      Q q i = prod (U₀ q) (aₙ q ![metricFrame g q i]).val -
        prod (bₙ q ![metricFrame g q i]).val (U₀ q) := (hder q i).2.2
  have heQ (q : P) : e q = ∑ i, ‖Q q i‖^2 := by
    unfold e energy
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Q
    rw [qsq (hdim q),hw₁,norm_smul,hj0,mul_one,Real.norm_eq_abs,sq_abs,add_comm]
  have he0 (T₀ : T) (q : P) : 0 ≤ energy T₀ q :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hnon (q : P) : 0 ≤ e q := add_nonneg (he0 V q) (he0 W q)
  have hei : Integrable e μ := by
    have hfg := (discrepancy (connRead S f |>.ofLp 0) (A₀.val.ofLp 0)).1
    have hzg := (discrepancy (connRead S z |>.ofLp 0) (A₀.val.ofLp 0)).1
    refine ((hfg.add hzg).const_mul 2).mono' ((hDG V hsV₀).add (hDG W hsW₀)).aestronglyMeasurable ?_
    filter_upwards [hconn f,hconn z,hread _ _ hback] with q hf hz h₀
    rw [Real.norm_of_nonneg (hnon q),heQ,Pi.add_apply,hf,hz,h₀,hOneSub,hOneSub,hRank,hRank,
      ← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hQ]
    exact driftCost _ _ _ (unitaryProducts E u.val q).1 (unitaryProducts E u.val q).2
  have hv : Fit V := ⟨hsV₀,⟨1,zero_le_one,hvB⟩,hei.mono'
    (hDG V hsV₀).aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (he0 V q)];exact le_add_of_nonneg_right (he0 W q))⟩
  have hw : Fit W := ⟨hsW₀,⟨1,zero_le_one,hwB⟩,hei.mono'
    (hDG W hsW₀).aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (he0 W q)];exact le_add_of_nonneg_left (he0 V q))⟩
  have hu' : Fit U := by
    refine ⟨hsU₀,⟨‖br‖,norm_nonneg br,fun q => ?_⟩,
      (hv.2.2.const_mul (‖br‖^2)).mono' (hDG U hsU₀).aestronglyMeasurable ?_⟩
    · rw [hu₀]
      exact (hbr _ _).trans (mul_le_of_le_one_right (norm_nonneg br) (hvB _))
    · refine Eventually.of_forall fun q => ?_
      rw [Real.norm_of_nonneg (he0 U q)]
      unfold energy
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hu₁,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbr _ _) _
  have htestV := htest V hv
  have htestW := htest W hw
  have htestU := htest U hu'
  obtain ⟨s,hsI,hsV⟩ := htestV.1
  obtain ⟨t,htI,htW⟩ := htestW.1
  let Dv (q : P) := φ q^2 * ‖V q 0 - s • j q 0‖^2
  let Dw (q : P) := φ q^2 * ‖W q 0 - t • j q 0‖^2
  let Y₀ (q : P) := t * (row a V q - row b' V q) - s * (row a W q - row b' W q) +
      s/2 * (row a U q + row b' U q)
  have hav := htestV.2 A₀ hback a hsa
  have hbv := htestV.2 A₀ hback b' hsb
  have haw := htestW.2 A₀ hback a hsa
  have hbw := htestW.2 A₀ hback b' hsb
  have hau := htestU.2 A₀ hback a hsa
  have hbu := htestU.2 A₀ hback b' hsb
  have htv : Integrable (fun q => t * (row a V q - row b' V q)) μ :=
    (hav.1.sub hbv.1).const_mul t
  have hsw : Integrable (fun q => s * (row a W q - row b' W q)) μ :=
    (haw.1.sub hbw.1).const_mul s
  have hsu : Integrable (fun q => s/2 * (row a U q + row b' U q)) μ :=
    (hau.1.add hbu.1).const_mul (s/2)
  have hdiff : Integrable (fun q => t * (row a V q - row b' V q) -
      s * (row a W q - row b' W q)) μ := htv.sub hsw
  have hYI : Integrable Y₀ μ := hdiff.add hsu
  have hY0 : (∫ q, Y₀ q ∂μ) = 0 := by
    unfold Y₀
    rw [integral_add hdiff hsu, integral_sub htv hsw,
      integral_const_mul,integral_const_mul,integral_const_mul,
      integral_sub hav.1 hbv.1,integral_sub haw.1 hbw.1,integral_add hau.1 hbu.1,
      hav.2,hbv.2,haw.2,hbw.2,hau.2,hbu.2]
    ring
  let B (q : P) := 2 * (‖(connRead S f).ofLp 0 q - l.val.ofLp 0 q‖^2 +
     ‖(connRead S z).ofLp 0 q - r₀.val.ofLp 0 q‖^2)
  have hfa := discrepancy ((connRead S f).ofLp 0) (l.val.ofLp 0)
  have hzb := discrepancy ((connRead S z).ofLp 0) (r₀.val.ofLp 0)
  have hB : Integrable B μ := (hfa.1.add hzb.1).const_mul 2
  have hB₀ : ∀ᵐ q ∂μ, 0 ≤ B q := Eventually.of_forall fun q => by unfold B; positivity
  have hlt : ∀ᵐ q ∂μ, 3/4 * e q ≤ B q + Y₀ q + δ * (e q + Dv q + Dw q) := by
    filter_upwards [hconn f,hconn z,hread _ _ ha,hread _ _ hb,hma,hmb] with q hf hz hl hr hmq hnq
    let h := t • eid (E.Fiber q) + s • (j q 0).val
    have hrot : φ q ^ 2 * ‖U₀ q - h‖^2 = Dv q + Dw q := by
      unfold h
      rw [hv₁,rot _ _ _ _ _ (hdim q) (hj0 q),mul_add]
      unfold Dv Dw
      rw [hw₀]
    let err (i : Fin 4) := 2*(‖aₙ q ![metricFrame g q i] - a q ![metricFrame g q i]‖^2 +
      ‖bₙ q ![metricFrame g q i] - b' q ![metricFrame g q i]‖^2)
    have heB : B q = ∑ i, err i := by
      have hae : f.val.val q - (β+a) q = aₙ q - a q := (sub_add_eq_sub_sub _ _ _)
      have hbe : z.val.val q - (β+b') q = bₙ q - b' q := (sub_add_eq_sub_sub _ _ _)
      unfold B err
      rw [hf,hz,hl,hr,hOneSub,hOneSub,hae,hbe,hRank,hRank,
        ← Finset.sum_add_distrib,Finset.mul_sum]
      rfl
    let flux (i : Fin 4) := inner ℝ (Q q i)
      (prod h (a q ![metricFrame g q i]).val - prod (b' q ![metricFrame g q i]).val h)
    have heY : Y₀ q = ∑ i, flux i := by
      unfold Y₀ row
      rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
        Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hw₁,hu₁]
      exact (skewRow _ _ _ _ _ _ _ _ (by
        apply ContinuousLinearMap.ext;intro v; exact original_adjoint_commutator_toEnd_apply _ _ _ _)).symm
    have hi (i : Fin 4) : 3/4 * ‖Q q i‖^2 ≤ err i + flux i +
        δ/2/2 * (‖Q q i‖^2 + (Dv q + Dw q)) := by
      rw [← hrot]
      exact driftRow _ _ _ _ _ _ _ _ _ _ _ _ _ (unitaryProducts E u.val q).1
        (unitaryProducts E u.val q).2 (hQ q i) hc.le hx hy (hp q).le hxy heps (hmq i) (hnq i)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← heB,← heY,← heQ,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
    have he₀ := mul_nonneg hδ.le (hnon q)
    have hV₀ : 0 ≤ δ * Dv q := mul_nonneg hδ.le (by unfold Dv;positivity)
    have hW₀ : 0 ≤ δ * Dw q := mul_nonneg hδ.le (by unfold Dw;positivity)
    linarith only [hs,he₀,hV₀,hW₀]
  have hcost : Integrable (fun q => e q + Dv q + Dw q) μ := (hei.add hsI).add htI
  have htot : (∫ q, 3/4 * e q ∂μ) ≤
      (∫ q, B q + Y₀ q + δ * (e q + Dv q + Dw q) ∂μ) :=
    integral_mono_ae (hei.const_mul (3/4)) ((hB.add hYI).add (hcost.const_mul δ)) hlt
  have hBY : Integrable (fun q => B q + Y₀ q) μ := hB.add hYI
  have heD : Integrable (fun q => e q + Dv q) μ := hei.add hsI
  rw [integral_const_mul,integral_add hBY (hcost.const_mul δ),
    integral_add hB hYI,hY0,add_zero,integral_const_mul δ,
    integral_add heD htI,integral_add hei hsI] at htot
  have hred : (∫ q, Dv q ∂μ) + (∫ q, Dw q ∂μ) ≤ H₀ * ∫ q, e q ∂μ := by
    unfold e
    rw [integral_add hv.2.2 hw.2.2,mul_add]
    exact add_le_add hsV htW
  have hpush := mul_le_mul_of_nonneg_left hred hδ.le
  have hnum : 4 * (1 + H₀) * δ = 1 := mul_inv_cancel₀ (by positivity)
  have hnum' := congrArg (fun a : ℝ => a * ∫ q, e q ∂μ) hnum
  have hnz : 0 ≤ ∫ q, B q ∂μ := integral_nonneg_of_ae hB₀
  have hfin : (∫ q, e q ∂μ) ≤ 4 * ∫ q, B q ∂μ := by
    linarith only [htot,hpush,hnum',hnz]
  refine ⟨s,t,fun q => Dv q + Dw q,?_,hsI.add htI,?_⟩
  · intro q
    change Dv q + Dw q = φ q ^ 2 * ‖U₀ q - (t • eid (E.Fiber q) + s • (j q 0).val)‖^2
    rw [hv₁,rot _ _ _ _ _ (hdim q) (hj0 q),mul_add]
    unfold Dv Dw
    rw [hw₀]
  · rw [integral_add hsI htI]
    refine hred.trans ((mul_le_mul_of_nonneg_left hfin hH.le).trans ?_)
    unfold B
    rw [integral_const_mul,integral_add hfa.1 hzb.1,hfa.2,hzb.2]
    exact le_of_eq (by ring)

private theorem identifyLimit :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let H := S.endGeometry
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  let Tan := TangentSpace (𝓡 4) (M := P)
  let T := ASDAdjoint.CovariantTensor E 0
  let Adj := ASDAdjoint.Fiber E
  let Tensor := ASDAdjoint.CovariantTensor E 1
  S.GeometryConditions → Measured S →
  let μ := S.measure
  let φ := S.weight
  ∀ (j : T), (∀ q, ‖j q 0‖ = 1) → (∀ q, 0 < φ q) →
  ∀ (circle : ℂ → S.Gauge),
    (∀ w : ℂ, ‖w‖ = 1 → ∀ (q : P) (v : E.Fiber q), (circle w).val.1.map q v =
      w.re • v + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) v) →
  P → ∀ (u : S.Gauge) (un : ℕ → ArrowCore S), Tendsto (arrowRead S ∘ un) atTop (𝓝 u.val) →
  ∀ (s t : ℕ → ℝ) (cost : ℕ → P → ℝ),
    (∀ n q, cost n q = φ q^2 * ‖(show ASDAdjoint.FrobeniusEnd (E.Fiber q) from
        ((un n).val.map q).toContinuousLinearMap) - (t n • eid (E.Fiber q) + s n • (j q 0).val)‖^2) →
    (∀ n, Integrable (cost n) μ) → Tendsto (fun n => ∫ q, cost n q ∂μ) atTop (𝓝 0) →
    ∃ w : ℂ, ‖w‖ = 1 ∧ u = circle w := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad H
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro Tan T Adj Tensor hS hm μ φ j hj0 hp circle hcircle q₀ u un hlim s t cost hcost hi hzero
  letI : Measure.IsOpenPosMeasure μ := (originalMetricVolume_hasFinitePositiveNeighborhoods S hS).2
  letI : Nonempty P := ⟨q₀⟩
  have hpos (n : ℕ) (q : P) : 0 ≤ cost n q := by rw [hcost];positivity
  obtain ⟨ι,hι,hae⟩ := smallDistance cost hi hpos hzero
  let F := ASDWeightedGauge.EndModel
  let B := ASDWeightedGauge.EndFiber E
  let W (q : P) : B q := (u.val.1.map q).toContinuousLinearMap
  let Wₙ (q : P) (n : ℕ) : B q := ((un (ι n)).val.map q).toContinuousLinearMap
  let re (q : P) := inner ℝ (eid (E.Fiber q)) (W q)
  let im (q : P) := inner ℝ (j q 0).val (W q)
  have hdim (q : P) : Module.finrank ℂ (E.Fiber q) = 2 := by
    have hq := FiberBundle.mem_baseSet_trivializationAt F B q
    simpa [SU2Model] using (H.unitaryFrame q q hq).toLinearEquiv.finrank_eq
  have heval (q : P) : Tendsto (Wₙ q) atTop (𝓝 (W q)) :=
    (GaugeZeroJetCompactLimit.core_frobenius_evaluation E H S.atlas g μ Aref S.nativeEnd S.order
      u un hlim q).comp hι.tendsto_atTop
  have hread : ∀ᵐ q ∂μ, Tendsto (t ∘ ι) atTop (𝓝 (re q)) ∧
      Tendsto (s ∘ ι) atTop (𝓝 (im q)) ∧
      W q = re q • eid (E.Fiber q) + im q • (j q 0).val := by
    filter_upwards [hae] with q hq
    apply readLimits (j q 0) (hdim q) (hj0 q) (Wₙ q) (W q) (s ∘ ι) (t ∘ ι) (heval q)
    have hd := hq.div_const (φ q^2)
    rw [zero_div] at hd
    refine hd.congr' (Eventually.of_forall fun n => ?_)
    rw [hcost,mul_div_cancel_left₀ _ (pow_ne_zero 2 (hp q).ne')]
    rfl
  obtain ⟨p,hp'⟩ := hread.exists
  have hw : ‖W p‖ = 1 := by
    have hh (n : ℕ) : ‖Wₙ p n‖ = 1 :=
      (leftIso _ (eid _) (unitaryProducts E (un (ι n)).val p).1).trans (eid_norm (hdim p))
    exact tendsto_nhds_unique (heval p).norm (tendsto_const_nhds.congr (fun n => (hh n).symm))
  let w : ℂ := ⟨re p,im p⟩
  have hw1 : ‖w‖ = 1 := by
    have he := congrArg (fun z : B p => ‖z‖^2) hp'.2.2
    rw [hw] at he
    change 1^2 = ‖re p • eid (E.Fiber p) + (im p • j p 0).val‖^2 at he
    rw [qsq (hdim p),norm_smul,hj0,mul_one,Real.norm_eq_abs,sq_abs] at he
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa only [w,pow_two] using he.symm
  have he : ∀ᵐ q ∂μ, W q =
      (show B q from ((circle w).val.1.map q).toContinuousLinearMap) := by
    filter_upwards [hread] with q hq
    rw [hq.2.2,tendsto_nhds_unique hq.1 hp'.1,tendsto_nhds_unique hq.2.1 hp'.2.1]
    rw [← IsScalarTower.algebraMap_smul ℂ (re p) (eid (E.Fiber q)),
      ← IsScalarTower.algebraMap_smul ℂ (im p) (j q 0).val]
    apply ContinuousLinearMap.ext
    intro v
    have hw' := (hcircle w hw1 q v).symm
    rw [← IsScalarTower.algebraMap_smul ℂ w.re v,
      ← IsScalarTower.algebraMap_smul ℂ w.im (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) v)] at hw'
    exact hw'
  refine ⟨w,hw1,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,hFaith⟩ :=
    OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations
      S hS (fun q => (hm.1 q).2.2.2) hm.2
  change Function.Injective (fun g : S.Gauge => g.val.1) at hFaith
  apply hFaith
  apply continuous_gauge_ext E
  funext q
  let V (p : P) : B p := ((circle w).val.1.map p).toContinuousLinearMap
  let e := trivializationAt F B q
  have hq := FiberBundle.mem_baseSet_trivializationAt F B q
  let f (p : P) := (e (⟨p,W p⟩ : TotalSpace F B)).2
  let f' (p : P) := (e (⟨p,V p⟩ : TotalSpace F B)).2
  have hf : ContinuousOn f e.baseSet :=
    (e.continuousOn.comp (gauge_section_continuous E u.val.1).continuousOn
      (fun _ hp => e.mem_source.mpr hp)).snd
  have hf' : ContinuousOn f' e.baseSet :=
    (e.continuousOn.comp (gauge_section_continuous E (circle w).val.1).continuousOn
      (fun _ hp => e.mem_source.mpr hp)).snd
  have hae' : f =ᵐ[μ.restrict e.baseSet] f' := ae_restrict_of_ae (by
    filter_upwards [he] with p hp
    exact congrArg (fun z : B p => (e (⟨p,z⟩ : TotalSpace F B)).2) hp)
  have hEq := Measure.eqOn_open_of_ae_eq hae' e.open_baseSet hf hf' hq
  change (e (⟨q,W q⟩ : TotalSpace F B)).2 = (e (⟨q,V q⟩ : TotalSpace F B)).2 at hEq
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hq,
    ← e.continuousLinearMapAt_apply_of_mem ℝ hq,
    ← Bundle.Trivialization.coe_continuousLinearEquivAt_eq' _ hq] at hEq
  have heq : W q = V q := (e.continuousLinearEquivAt ℝ q hq).injective hEq
  ext v
  exact congrArg (fun z => ASDAdjoint.FrobeniusEnd.toEnd _ z v) heq

def ExpectedActualWeakGaugeExhaustion : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
  ∃ C M : ℝ, 0 < C ∧ 0 < M ∧
  ∀ (S : ASDSetup.Raw.{u} disk ν omega), S.boundary = S₀.boundary →
  (∀ e, 8 * S.delta e * C < 1) → (∀ e, 2 * S.delta e ^ 2 * M ^ 2 ≤ 1) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest.Measured S →
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
    (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
  let zeroY := fun (y : Y) => y.val.ofLp 0;
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A)
    (aH : ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order),
  ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ aH β →
  ∀ j : T,
    CovariantSobolev.SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let Δ := scalarNativeDeltaCore E J g A DA;
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  ∀ L : X →L[ℝ] Y,
    (∀ (a : Core) (x : X), x.val = coreJet a → ∀ᵐ q : P ∂μ,
      zeroY (L x) q = (φ q)⁻¹ • coef (Δ (fun p => φ p • a.val.val p)) q) →
  let One := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
  let sliced := fun (a : ASDAdjoint.CovariantTensor E 1) =>
    ∃ w ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference Dref S.order φ β,
      (WithLp.ofLp w.2).1.ofLp 0 = 0 ∧ ∀ᵐ q ∂μ, One q (a q) = φ q • w.1.ofLp 0 q
  let Tensor := ASDAdjoint.CovariantTensor E 1
  ∀ A₀ : S.Configuration, ASDLinearization.RepresentsBackground
        E J S.atlas g μ S.reference Dref S.order A₀ β →
  ∀ (X₁ : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order))
    (hX₁ : (X₁ : Set (ASDDomains.JetSpace μ 1 S.order)) =
      ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order),
  ∀ (enc : X₁ ≃ₜ ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order)
    (readAh : X₁ → Tensor) (incl : X₁ → S.Configuration),
    (∀ x, (enc x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order φ (enc x) (readAh x)) →
    (∀ x, ASDLinearization.RepresentsBackground E J S.atlas g μ S.reference Dref S.order
      (incl x) (β + readAh x)) →
  ∀ δ : ℂ → S.Gauge,
    (∀ w : ℂ, ‖w‖ = 1 → ∀ (q : P) (v : E.Fiber q), (δ w).val.1.map q v =
      w.re • v + w.im • ASDAdjoint.AdjointFiber.toEnd _ (j q 0) v) →
  let inter := ASDWeightedGauge.Intertwines E S.endGeometry S.atlas g μ
      S.order J S.reference Dref S.nativeEnd (fun _ => 1)
  ∀ q₀ : P, ∃ ε : ℝ, 0 < ε ∧
    ∀ x y : X₁, ‖x‖ + ‖y‖ ≤ ε → sliced (readAh x) → sliced (readAh y) →
    ∀ u : S.Gauge, inter u (incl x) (incl y) →
      ∃ w : ℂ, ‖w‖ = 1 ∧ u = δ w

theorem the_same_original_weak_arrows_on_small_coulomb_data_are_exactly_split_circle_elements : ExpectedActualWeakGaugeExhaustion.{u} := by
  classical
  intro K disk ν omega S₀ ell z₀ hν he ho hu hflat hcollar
  refine Exists.elim (OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests.the_same_physical_inverse_controls_both_actual_decaying_slice_tests
    S₀ ell z₀ hν he ho hu hflat hcollar) ?_
  intro C hC
  refine Exists.elim hC ?_
  intro M hM
  refine ⟨C,M,hM.1,hM.2.1,?_⟩
  intro S hs hgap hsmall G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref b ad hS Adj Tan hm μ Z
  letI : BorelSpace P := ⟨rfl⟩
  intro endMap height domain R χ T coef φ Core coreJet Native Jet hWeight X Y hX hY zeroY β A DA aH hAWeighted j hj hOrb hj0 hCom Δ
  intro c₀ hc₀ L hL
  intro One sliced Tensor A₀ hback X₁ hX₁ enc readAh incl henc hreal hincl circle hcircle inter q₀
  have hAdj := fun q => (hm.1 q).1
  have hTan := fun q => (hm.1 q).2.2.2
  refine Exists.elim (hM.2.2 S hs hgap hsmall hS hAdj hTan hWeight X Y hX hY β DA aH hAWeighted
    j hj hOrb hj0 hCom c₀ hc₀ L hL) ?_
  intro H₀ hTest
  have hH := hTest.1
  have hW : S.EndWeightConditions (fun _ => True) :=
    (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight).1
  have hp (q : P) : 0 < φ q := (hW.1.2.1 q).1
  refine Exists.elim
    (OriginalIntertwiningGaugeHasItsBothReducibleEndLimits.the_same_intertwining_gauge_has_both_reducible_limits_and_its_corrected_derivative
       S hS hW X₁ hX₁ q₀) ?_
  intro rep hrep
  refine Exists.elim hrep ?_
  intro c hc
  have hc0 := hc.1
  have hbound := hc.2.2.2.1
  let atFrame := fun (a : Tensor) (q : P) (i : Fin 4) => a q ![metricFrame g q i]
  let ε := (4*(1+H₀))⁻¹/2/c
  have hε : 0 < ε := by unfold ε; positivity
  have heps : c*ε=(4*(1+H₀))⁻¹/2 := by unfold ε;field_simp
  refine ⟨ε,hε,?_⟩
  intro x y hxy hsa hsb u hu₀
  have hsame (v : X₁) :
      enc v = (⟨v.val,by rw [← hX₁];exact v.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order) := Subtype.ext (henc v)
  have hphys (v : X₁) : ∀ᵐ q ∂μ, readAh v q = rep v q := by
    have h₀ := hreal v
    rw [hsame] at h₀
    have hh : CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (readAh v) =ᵐ[μ]
        CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) (rep v) :=
      h₀.trans (hc.2.1 v).symm
    filter_upwards [hh] with q hq
    exact equal_tensor_of_native_readout ad g b (readAh v) (rep v) q hq
  have hrepBound (v : X₁) :
      ∀ᵐ q ∂μ, ∀ i : Fin 4, ∀ z : E.Fiber q,
        ‖ASDAdjoint.AdjointFiber.toEnd _ (atFrame (readAh v) q i) z‖ ≤ c*φ q*‖v‖*‖z‖ := by
    filter_upwards [hphys v] with q hq
    intro i w
    have hframe : g.tensor q (metricFrame g q i) (metricFrame g q i) = 1 := by
      let onb := CFCMetricReadout.originalMetricONB g q
      have hs' : inner ℝ (onb i) (onb i) = 1 := by
        rw [real_inner_self_eq_norm_sq,onb.orthonormal.norm_eq_one i,one_pow]
      dsimp only [onb] at hs'
      rw [CFCMetricReadout.originalMetricONB_full_value] at hs'
      exact hs'
    have he := hbound v q (metricFrame g q i) w
    rw [hframe, Real.sqrt_one, mul_one] at he
    have hvq : (![metricFrame g q i] : Fin 1 → Tan q) = fun _ => metricFrame g q i := by
      funext l; fin_cases l; rfl
    dsimp only [atFrame]
    rw [hq,hvq]
    exact he
  let α : ASDAdjoint.Section E := fun q => j q 0
  have hα := original_smooth_scalar_tensor_has_smooth_native_section E J j hj
  have hpar (q : P) (v : Tan q) : DA.val α q v = 0 := by
    have hdiff := originalNativeAdjoint_difference_on_smoothSection S β DA α hα q v
    have hvec : (![v] : Fin 1 → Tan q) = fun _ => v := by funext n; fin_cases n; rfl
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    have hcj := hCom q v z
    rw [hvec] at hcj
    have hq' := congrArg (fun L : E.Fiber q →L[ℂ] E.Fiber q => L z) hdiff
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val α q v) z -
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) z =
      ASDAdjoint.AdjointFiber.toEnd _ (β q (fun _ => v)) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) z) -
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q (fun _ => v)) z) at hq'
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val α q v) z = 0
    rw [hcj] at hq'
    rw [sub_eq_iff_eq_add.mp hq']
    abel
  obtain ⟨un,an,bn,heq,hlim,ha,hb⟩ :=
    (the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure
      S hS hm).2.1 u (incl x) (incl y) |>.mp hu₀
  have happrox (n : ℕ) :=
    oneApproximation S β DA hm j hj hj0 hpar H₀ hH hTest.2 A₀ hback
      (readAh x) (readAh y) (incl x) (incl y) (hincl x) (hincl y) hsa hsb
      c ‖x‖ ‖y‖ ε hc0 (norm_nonneg _) (norm_nonneg _) hxy hp heps
      (hrepBound x) (hrepBound y) (un n) (an n) (bn n) (heq n)
  choose s t cost hcost using happrox
  refine identifyLimit S hS hm j hj0 hp circle hcircle q₀ u un hlim s t cost
    (fun n => (hcost n).1) (fun n => (hcost n).2.1) ?_
  let k := S.order-1
  have ha0 : Tendsto (fun n => (connRead S (an n)).ofLp 0) atTop
      (𝓝 ((incl x).val.ofLp 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto (incl x).val).comp ha
  have hb0 : Tendsto (fun n => (connRead S (bn n)).ofLp 0) atTop
      (𝓝 ((incl y).val.ofLp 0)) :=
    ((PiLp.continuous_apply 2 _ (0 : Fin (k+1))).tendsto (incl y).val).comp hb
  refine squeeze_zero ?_ (fun n => (hcost n).2.2) ?_
  · intro n
    apply integral_nonneg
    intro q
    rw [(hcost n).1]
    positivity
  · have h₁ := (ha0.sub (tendsto_const_nhds (x := (incl x).val.ofLp 0))).norm.pow 2
    have h₂ := (hb0.sub (tendsto_const_nhds (x := (incl y).val.ofLp 0))).norm.pow 2
    simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero] using
      (h₁.add h₂).const_mul (8*H₀)

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``unitaryProducts, [(``unitary_inverse_is_adjoint, 2)]),
    (``splitGauge, [(``unitary_inverse_is_adjoint, 2),
      (``smooth_end_affine, 6),
      (``gauge_eigen_data, 4),
      (``end_trace_smooth, 4)]),
    (``differentialRows, [(``KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations, 3),
      (``gauge_zero_tensor_gives_smooth_end_section, 3),
      (``smooth_gauge_first_tensor_is_literal_native_connection, 5),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_has_smooth_native_section, 4),
      (``adjointSection_contMDiffAt_iff_endSection, 5),
      (``adjoint_end_nativeDerivative_eq, 10),
      (``originalNativeEndCovariantDerivative_product, 8),
      (``originalSmoothEnd_product, 5),
      (``smooth_end_affine, 6),
      (``originalNativeAdjoint_difference_on_smoothSection, 11)]),
    (``oneApproximation, [(``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_adjoint_scalar_first_native_jet_value, 7),
      (``nativeBracketHasFixedCFCValue, 10),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets, 13)]),
    (``identifyLimit, [(``gauge_section_continuous, 2),
      (``continuous_gauge_ext, 2),
      (``originalMetricVolume_hasFinitePositiveNeighborhoods, 2),
      (``KnotHolonomy.ProofExecution20261113.GaugeZeroJetCompactLimit.core_frobenius_evaluation, 12),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets.the_original_gauge_has_its_positive_jet_products_and_literal_group_operations, 4)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeArrowsExhaustTheActualSplitCircle.the_same_original_weak_arrows_on_small_coulomb_data_are_exactly_split_circle_elements, [(``KnotHolonomy.ProofExecution20261113.OriginalBothWeakSlicesAdmitTheirActualWeightedGreenTests.the_same_physical_inverse_controls_both_actual_decaying_slice_tests, 13),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets, 8),
      (``KnotHolonomy.ProofExecution20261113.OriginalIntertwiningGaugeHasItsBothReducibleEndLimits.the_same_intertwining_gauge_has_both_reducible_limits_and_its_corrected_derivative, 10),
      (``equal_tensor_of_native_readout, 6),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.original_smooth_scalar_tensor_has_smooth_native_section, 4),
      (``originalNativeAdjoint_difference_on_smoothSection, 11),
      (``KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest.the_same_original_weak_gauge_arrows_give_the_exact_smooth_pair_closure, 7)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3148 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3148 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3148_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3148 unexpected axioms {decl} {axs}"
    logInfo m!"B3148_STD3 {decl} {axs}"

#print axioms the_same_original_weak_arrows_on_small_coulomb_data_are_exactly_split_circle_elements
end KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeArrowsExhaustTheActualSplitCircle
