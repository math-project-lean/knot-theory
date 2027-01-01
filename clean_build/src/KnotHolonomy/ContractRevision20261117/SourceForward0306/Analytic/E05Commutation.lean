import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05Derivatives
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifiers
open NativeCompactTestStages

theorem directional_smoothTest_commute (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (v : NativeE d) (f : NativeE d → NativeE r)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (x : NativeE d) :
    directionalTestValue d r v (smoothTest d r ε hε f) x =
      smoothTest d r ε hε (directionalTestValue d r v f) x := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold directionalTestValue
  rw [smoothTest_fderiv_right d r ε hε f hfc (hf.of_le (by simp)) x]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifier_smooth d ε hε).continuous.locallyIntegrable
    (hfc.fderiv ℝ) hd.continuous x v

theorem compactTest_hasCompactSupport (d r : ℕ) (f : compactTests d r) :
    HasCompactSupport f.val := by
  obtain ⟨K,hK,hf⟩ := f.property.2
  change IsCompact (closure (Function.support f.val))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hnot
  exact hx (hf x hnot)

def smoothCompactTest (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (f : compactTests d r) : compactTests d r := by
  have hc := smoothTest_compact d r ε hε f (compactTest_hasCompactSupport d r f)
  refine ⟨smoothTest d r ε hε f,
    smoothTest_contDiff d r ε hε f f.property.1.continuous.locallyIntegrable,
    tsupport (smoothTest d r ε hε f), hc, ?_⟩
  intro x hx
  change smoothTest d r ε hε f x = 0
  by_contra hnot
  exact hx (subset_closure hnot)

theorem directional_smoothCompactTest (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (v : NativeE d) (f : compactTests d r) :
    directionalCompactTest d r v (smoothCompactTest d r ε hε f) =
      smoothCompactTest d r ε hε (directionalCompactTest d r v f) := by
  apply Subtype.ext
  funext x
  exact directional_smoothTest_commute d r ε hε v f f.property.1
    (compactTest_hasCompactSupport d r f) x

/-- Even mollifier convolution in distribution/test duality. -/
def distributionConvolutionAction (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (T : ChartDistribution d r) (f : compactTests d r) : ℝ :=
  T.toLinearMap (smoothCompactTest d r ε hε f)

/-- The derivative/convolution identity is on actual E01 tests and the
constructed finite-order distribution derivative, with its required minus sign. -/
theorem distribution_derivative_convolution (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (v : NativeE d) (T : ChartDistribution d r) (f : compactTests d r) :
    distributionConvolutionAction d r ε hε (distributionDerivative d r v T) f =
      -distributionConvolutionAction d r ε hε T (directionalCompactTest d r v f) := by
  change -T.toLinearMap (directionalCompactTest d r v (smoothCompactTest d r ε hε f)) = _
  rw [directional_smoothCompactTest]
  rfl

def smoothCompactLinear (d r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    compactTests d r →ₗ[ℝ] compactTests d r where
  toFun := smoothCompactTest d r ε hε
  map_add' f g := by
    apply Subtype.ext
    funext x
    change (∫ y, mollifier d ε hε y • (f.val (x-y) + g.val (x-y))) = _
    simp_rw [smul_add]
    exact integral_add
      ((mollifier_compact d ε hε).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (mollifier_smooth d ε hε).continuous f.property.1.continuous.locallyIntegrable x)
      ((mollifier_compact d ε hε).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (mollifier_smooth d ε hε).continuous g.property.1.continuous.locallyIntegrable x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change (∫ y, mollifier d ε hε y • (c • f.val (x-y))) =
      c • ∫ y, mollifier d ε hε y • f.val (x-y)
    simp_rw [smul_comm (mollifier d ε hε _) c]
    exact integral_smul c _

def distributionConvolutionLinear (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (T : ChartDistribution d r) : compactTests d r →ₗ[ℝ] ℝ :=
  T.toLinearMap.comp (smoothCompactLinear d r ε hε)

theorem distributionConvolutionLinear_apply (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (T : ChartDistribution d r) (f : compactTests d r) :
    distributionConvolutionLinear d r ε hε T f = distributionConvolutionAction d r ε hε T f := rfl

/-- Finite repeated test derivative, always on the original compact-test carrier. -/
def repeatedDirectionalCompact (d r : ℕ) :
    List (NativeE d) → compactTests d r → compactTests d r
  | [], f => f
  | v :: vs, f => directionalCompactTest d r v (repeatedDirectionalCompact d r vs f)

theorem repeated_smoothCompactTest (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (vs : List (NativeE d)) (f : compactTests d r) :
    repeatedDirectionalCompact d r vs (smoothCompactTest d r ε hε f) =
      smoothCompactTest d r ε hε (repeatedDirectionalCompact d r vs f) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [repeatedDirectionalCompact, ih, directional_smoothCompactTest]

#print axioms directional_smoothTest_commute
#print axioms smoothCompactTest
#print axioms distribution_derivative_convolution
#print axioms smoothCompactLinear
#print axioms repeated_smoothCompactTest
end NativeMollifiers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
