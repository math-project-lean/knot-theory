import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMetricDeck001
import KnotHolonomy.ContractRevision20261109.SourceFiniteDeckMetricAverage
import KnotHolonomy.ContractRevision20261110.SourceSmoothMetricFromQuadratic001

/-!
The incoming full-axis metric is now an internally supplied tensor on the
original ball: the actual nu-term average of the approved radial blend
under the literal positive incoming deck generator. Existing finite-average
lemmas prove positivity, smoothness and generator invariance. Integer deck
invariance uses the already proved actual deck group law.

Physical matching is proved by C_n o D = C_n on the SAME original off-axis
collar, its actual derivatives, and the same S.metricData.metric. Dense
extension then identifies the averaged tensor with every full-axis root
tensor on the uniform outer collar. No geometry supplier is an extra
argument. This file does not claim the physical-volume or global-X gluing
callers have yet been implemented.

NEW_UNBUILT: same-source kernel build and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingGlobalMetric001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261109.SourceOpenMetricEquality
open KnotHolonomy.ContractRevision20261109.SourceOpenMetricSmooth
open KnotHolonomy.ContractRevision20261109.SourceFiniteDeckMetricAverage
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingAttachmentSmooth001
open SourceActualIncomingBallNative001 SourceActualIncomingRootCollar001
open SourceActualIncomingMetricWindows001 SourceActualIncomingOriginalMeasure001
open SourceActualIncomingMetricPhysical001 SourceActualIncomingMetricRootTransport001
open SourceActualIncomingCoherentMetric001 SourceActualIncomingRadialMetric001
open SourceActualIncomingMetricDeck001 SourceOpenMetricGlue001

/-- Small opaque tensor naturality step. The concrete physical map, chart
and deck definitions do not enter this equality proof. -/
private theorem bilinearTensor_value_congr
    {X E F : Type*} (g : X → F → F → ℝ)
    {p q : X} (hp : p = q) {A B : E → F} (hA : A = B)
    (u v : E) : g p (A u) (A v) = g q (B u) (B v) := by
  cases hp
  cases hA
  rfl

/-- Tensor naturality with the differential calculation kept abstract.
The two tensor readbacks are pointwise on the same physical map. -/
private theorem tensorPullback_fixed_of_germ
    {E H M E' H' N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [TopologicalSpace N] [ChartedSpace H' N]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (D : M → M) (F : M → N)
    (g : ∀ z : N, TangentSpace J z →L[ℝ] TangentSpace J z →L[ℝ] ℝ)
    (T : ∀ z : M, TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (y : M) (hD : MDifferentiableAt I I D y)
    (hF : MDifferentiableAt I J F (D y)) (he : F ∘ D =ᶠ[𝓝 y] F)
    (hTy : ∀ u v : TangentSpace I y,
      T y u v = g (F y) (mfderiv I J F y u) (mfderiv I J F y v))
    (hTD : ∀ u v : TangentSpace I (D y),
      T (D y) u v = g (F (D y)) (mfderiv I J F (D y) u) (mfderiv I J F (D y) v)) :
    smoothTensorPullback I I D T y = T y := by
  have hcomp : (mfderiv I J F (D y)).comp (mfderiv I I D y) = mfderiv I J F y :=
    (mfderiv_comp y hF hD).symm.trans he.mfderiv_eq
  ext u v
  exact (hTD (mfderiv I I D y u) (mfderiv I I D y v)).trans
    ((bilinearTensor_value_congr (fun z a b => g z a b) he.eq_of_nhds
      (congrArg (fun L => fun w => L w) hcomp) u v).trans (hTy u v).symm)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega)
  (hS : S.GeometryConditions) (hnu : 0 < nu)

def incomingGlobalTensor : ∀ y : incomingCapBall,
    TangentSpace (𝓡 4) y →L[ℝ] TangentSpace (𝓡 4) y →L[ℝ] ℝ :=
  finiteDeckMetricAverage (𝓡 4) (incomingMetricDeck nu 1) nu (incomingRadialTensor x d S hnu)

theorem incomingGlobalTensor_average_formula (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingGlobalTensor x d S hnu y u v =
      (nu : ℝ)⁻¹ * ∑ j ∈ Finset.range nu,
        incomingMetricDeckPull nu (j : ℤ) (incomingRadialTensor x d S hnu) y u v := by
  rw [incomingGlobalTensor, finiteDeckMetricAverage_apply]
  apply congrArg (fun r : ℝ => (nu : ℝ)⁻¹ * r)
  apply Finset.sum_congr rfl
  intro j _
  rw [incomingMetricDeck_iterate]
  rfl

theorem incomingGlobalTensor_symmetric (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingGlobalTensor x d S hnu y u v = incomingGlobalTensor x d S hnu y v u :=
  finiteDeckMetricAverage_symmetric (𝓡 4) (incomingMetricDeck nu 1) nu
    (incomingRadialTensor x d S hnu) (incomingRadialTensor_symmetric x d S hnu) y u v

theorem incomingGlobalTensor_positive (y : incomingCapBall)
    (u : TangentSpace (𝓡 4) y) (hu : u ≠ 0) :
    0 < incomingGlobalTensor x d S hnu y u u :=
  finiteDeckMetricAverage_positive (𝓡 4) (incomingMetricDeck nu 1) nu hnu
    (incomingRadialTensor x d S hnu) (incomingRadialTensor_positive x d S hnu) y u hu

include hS in
theorem incomingGlobalTensor_quadratic_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) incomingCapBall =>
        incomingGlobalTensor x d S hnu z.proj z.2 z.2) :=
  finiteDeckMetricAverage_quadratic_smooth (𝓡 4) (incomingMetricDeck nu 1)
    (incomingMetricDeck nu 1).contMDiff nu (incomingRadialTensor x d S hnu)
    (incomingRadialTensor_quadratic_smooth x d S hS hnu)

theorem incomingGlobalTensor_generator :
    incomingMetricDeckPull nu 1 (incomingGlobalTensor x d S hnu) =
      incomingGlobalTensor x d S hnu := by
  funext y
  ext u v
  exact finiteDeckMetricAverage_invariant (𝓡 4) (incomingMetricDeck nu 1)
    (incomingMetricDeck nu 1).contMDiff nu (incomingMetricDeck_period nu hnu)
    (incomingRadialTensor x d S hnu) y u v

theorem incomingGlobalTensor_nat_deck (j : ℕ) :
    incomingMetricDeckPull nu (j : ℤ) (incomingGlobalTensor x d S hnu) =
      incomingGlobalTensor x d S hnu := by
  induction j with
  | zero => rw [Nat.cast_zero, incomingMetricDeckPull_zero]
  | succ j ih =>
    rw [Nat.cast_succ, ←incomingMetricDeckPull_add, incomingGlobalTensor_generator, ih]

theorem incomingGlobalTensor_deck (k : ℤ) :
    incomingMetricDeckPull nu k (incomingGlobalTensor x d S hnu) =
      incomingGlobalTensor x d S hnu := by
  cases k with
  | ofNat j => exact incomingGlobalTensor_nat_deck x d S hnu j
  | negSucc j =>
    have h := incomingMetricDeckPull_add nu (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ)
      (incomingGlobalTensor x d S hnu)
    rw [incomingGlobalTensor_nat_deck, neg_add_cancel, incomingMetricDeckPull_zero] at h
    exact h

theorem incomingGlobalTensor_deck_metric (k : ℤ) (y : incomingCapBall)
    (u v : TangentSpace (𝓡 4) y) :
    incomingGlobalTensor x d S hnu (incomingMetricDeck nu k y)
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck nu k) y u)
      (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck nu k) y v) =
      incomingGlobalTensor x d S hnu y u v :=
  congrArg (fun T => T y u v) (incomingGlobalTensor_deck x d S hnu k)

def incomingGlobalMetric : SmoothMetric (n := 4) incomingCapBall :=
  SourceSmoothMetricFromQuadratic001.smoothMetricOfQuadratic
    (incomingGlobalTensor x d S hnu)
    (incomingGlobalTensor_symmetric x d S hnu)
    (incomingGlobalTensor_positive x d S hnu)
    (incomingGlobalTensor_quadratic_smooth x d S hS hnu)

theorem incomingGlobalMetric_tensor :
    (incomingGlobalMetric x d S hS hnu).tensor = incomingGlobalTensor x d S hnu := rfl

theorem incomingMetricDeck_mem_physicalCollar (n : ℕ) (k : ℤ) (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d) :
    incomingMetricDeck n k y ∈ incomingOriginalMeasureCollarOpen x d := by
  have h := (incomingOriginalMeasureCollarOpen_iff x d y).mp hy
  apply (incomingOriginalMeasureCollarOpen_iff x d _).mpr
  constructor
  · simpa only [incomingMetricDeck, incomingMetricBallRotation_norm] using h.1
  · intro hz
    exact h.2 ((incomingMetricBallRotation_divisor_iff _ y).mp hz)

include hnu in
theorem incomingMetricPhysicalTotal_deck_on (k : ℤ) (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d) :
    incomingMetricPhysicalTotal x d S (incomingMetricDeck nu k y) =
      incomingMetricPhysicalTotal x d S y := by
  apply Subtype.ext
  rw [incomingMetricPhysicalTotal_readback x d S _
    (incomingMetricDeck_mem_physicalCollar x d nu k y hy),
    incomingMetricPhysicalTotal_readback x d S y hy,
    incomingMetricDeck_cover nu hnu k y]

include hnu in
theorem incomingMetricPhysicalTensor_deck_on (k : ℤ) (y : incomingCapBall)
    (hy : y ∈ incomingOriginalMeasureCollarOpen x d) :
    incomingMetricDeckPull nu k (incomingMetricPhysicalTensor x d S) y =
      incomingMetricPhysicalTensor x d S y := by
  let D := incomingMetricDeck nu k
  let F := incomingMetricPhysicalTotal x d S
  have hDy := incomingMetricDeck_mem_physicalCollar x d nu k y hy
  have he : F ∘ D =ᶠ[𝓝 y] F := by
    filter_upwards [(incomingOriginalMeasureCollarOpen x d).isOpen.mem_nhds hy] with z hz
    exact incomingMetricPhysicalTotal_deck_on x d S hnu k z hz
  have hF := ((incomingMetricPhysicalTotal_smoothOn x d S hnu) (D y) hDy).contMDiffAt
    ((incomingOriginalMeasureCollarOpen x d).isOpen.mem_nhds hDy)
  exact tensorPullback_fixed_of_germ (𝓡 4) (𝓡 4) D F S.metricData.metric.tensor
    (incomingMetricPhysicalTensor x d S) y
    (D.contMDiff.mdifferentiable (by simp) y) (hF.mdifferentiableAt (by simp)) he
    (incomingMetricPhysicalTensor_actual_pullback x d S hnu y hy)
    (incomingMetricPhysicalTensor_actual_pullback x d S hnu (D y) hDy)

include hS in
theorem incomingRadialTensor_deck_physical (k : ℤ) (y : incomingCapBall)
    (hy : (3 / 4 : ℝ) ≤ ‖y.val‖) (ho : y ∉ incomingCapDivisor) :
    incomingMetricDeckPull nu k (incomingRadialTensor x d S hnu) y =
      incomingMetricPhysicalTensor x d S y := by
  have hc : y ∈ incomingOriginalMeasureCollarOpen x d :=
    (incomingOriginalMeasureCollarOpen_iff x d y).mpr ⟨by linarith, ho⟩
  have hDy : (3 / 4 : ℝ) ≤ ‖(incomingMetricDeck nu k y).val‖ := by
    simpa only [incomingMetricDeck, incomingMetricBallRotation_norm] using hy
  have hDo : incomingMetricDeck nu k y ∉ incomingCapDivisor :=
    fun hz => ho ((incomingMetricBallRotation_divisor_iff _ y).mp hz)
  have h := incomingRadialTensor_physical x d S hS hnu (incomingMetricDeck nu k y) hDy hDo
  calc
    _ = incomingMetricDeckPull nu k (incomingMetricPhysicalTensor x d S) y := by
      ext u v
      exact congrArg (fun T => T
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck nu k) y u)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricDeck nu k) y v)) h
    _ = _ := incomingMetricPhysicalTensor_deck_on x d S hnu k y hc

include hS in
theorem incomingGlobalTensor_physical (y : incomingCapBall)
    (hy : (3 / 4 : ℝ) ≤ ‖y.val‖) (ho : y ∉ incomingCapDivisor) :
    incomingGlobalTensor x d S hnu y = incomingMetricPhysicalTensor x d S y := by
  ext u v
  rw [incomingGlobalTensor_average_formula]
  have hsum : (∑ j ∈ Finset.range nu,
      incomingMetricDeckPull nu (j : ℤ) (incomingRadialTensor x d S hnu) y u v) =
      ∑ _j ∈ Finset.range nu, incomingMetricPhysicalTensor x d S y u v := by
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun T => T u v) (incomingRadialTensor_deck_physical x d S hS hnu j y hy ho)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu.ne'
  rw [←mul_assoc, inv_mul_cancel₀ hn, one_mul]

include hS in
theorem incomingGlobalTensor_outer (y : incomingCapBall) (hy : y ∈ incomingMetricOuterCollar) :
    incomingGlobalTensor x d S hnu y = incomingRadialTensor x d S hnu y := by
  let U := incomingMetricOuterCollar
  have hA : Continuous (openMetricQuadratic (𝓡 4) U (incomingGlobalTensor x d S hnu)) :=
    (open_metric_quadratic_smooth (𝓡 4) (incomingGlobalTensor x d S hnu) univ
      (incomingGlobalTensor_quadratic_smooth x d S hS hnu).contMDiffOn U
      (fun _ => mem_univ _)).continuous
  have hB : Continuous (openMetricQuadratic (𝓡 4) U (incomingRadialTensor x d S hnu)) :=
    (open_metric_quadratic_smooth (𝓡 4) (incomingRadialTensor x d S hnu) univ
      (incomingRadialTensor_quadratic_smooth x d S hS hnu).contMDiffOn U
      (fun _ => mem_univ _)).continuous
  apply open_metric_eq_of_dense (𝓡 4) U (incomingGlobalTensor x d S hnu)
    (incomingRadialTensor x d S hnu) (incomingGlobalTensor_symmetric x d S hnu)
    (incomingRadialTensor_symmetric x d S hnu) hA hB
    {p : incomingCapBall | p ∉ incomingCapDivisor} incomingOffAxis_dense ?_ y hy
  intro z hz ho u v
  have hnorm : (3 / 4 : ℝ) ≤ ‖z.val‖ := le_of_lt hz
  exact congrArg (fun T => T u v)
    ((incomingGlobalTensor_physical x d S hS hnu z hnorm ho).trans
      (incomingRadialTensor_physical x d S hS hnu z hnorm ho).symm)

include hS in
theorem incomingGlobalTensor_root (s : Circle) (y : incomingCapBall)
    (hy : y ∈ incomingMetricOuterCollar)
    (hs : y ∈ incomingRootMetricFullOpen x d nu hnu s) :
    incomingGlobalTensor x d S hnu y = incomingMetricRootTensor x d nu hnu s y := by
  rw [incomingGlobalTensor_outer x d S hS hnu y hy]
  exact incomingRadialTensor_root x d S hS hnu s y (le_of_lt hy) hs

include hS in
theorem incomingGlobalTensor_original_metric (y : incomingCapBall)
    (hy : (3 / 4 : ℝ) ≤ ‖y.val‖) (ho : y ∉ incomingCapDivisor)
    (u v : TangentSpace (𝓡 4) y) :
    incomingGlobalTensor x d S hnu y u v =
      S.metricData.metric.tensor (incomingMetricPhysicalTotal x d S y)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricPhysicalTotal x d S) y u)
        (mfderiv (𝓡 4) (𝓡 4) (incomingMetricPhysicalTotal x d S) y v) := by
  rw [incomingGlobalTensor_physical x d S hS hnu y hy ho]
  apply incomingMetricPhysicalTensor_actual_pullback x d S hnu y
  exact (incomingOriginalMeasureCollarOpen_iff x d y).mpr ⟨by linarith, ho⟩

include hS in
theorem incomingGlobalTensor_root_readback (s : Circle)
    (q : incomingRootCollarImage x d nu hnu s)
    (hy : q.val ∈ incomingMetricOuterCollar)
    (hq : q.val ∈ incomingRootMetricFullOpen x d nu hnu s)
    (u v : TangentSpace (𝓡 4) q) :
    incomingGlobalTensor x d S hnu q.val
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : incomingRootCollarImage x d nu hnu s → incomingCapBall) q u)
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : incomingRootCollarImage x d nu hnu s → incomingCapBall) q v) =
      SourceActualIncomingRootMetric001.incomingRootBallTensor x d s nu hnu q u v := by
  rw [incomingGlobalTensor_root x d S hS hnu s q.val hy hq]
  exact incomingMetricRootTensor_readback x d nu hnu s q u v

include hS in
theorem incomingGlobalTensor_smallTime_physical
    (p : UnitS3 × capAttachmentTimeOpen x d)
    (hp : p.2.val < incomingMetricUniformWidth x d)
    (ho : incomingAttachmentCapPoint x d p ∉ incomingCapDivisor) :
    incomingGlobalTensor x d S hnu (incomingAttachmentCapPoint x d p) =
      incomingMetricPhysicalTensor x d S (incomingAttachmentCapPoint x d p) :=
  incomingGlobalTensor_physical x d S hS hnu _
    (le_of_lt (incomingAttachment_smallTime_mem_outer x d p hp)) ho

#print axioms incomingGlobalTensor_average_formula
#print axioms incomingGlobalTensor_positive
#print axioms incomingGlobalTensor_quadratic_smooth
#print axioms incomingGlobalTensor_deck_metric
#print axioms incomingGlobalMetric
#print axioms incomingGlobalTensor_physical
#print axioms incomingGlobalTensor_root
#print axioms incomingGlobalTensor_original_metric
#print axioms incomingGlobalTensor_root_readback
#print axioms incomingGlobalTensor_smallTime_physical
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingGlobalMetric001
