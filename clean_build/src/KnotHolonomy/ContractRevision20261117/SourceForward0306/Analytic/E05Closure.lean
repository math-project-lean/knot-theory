import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05FiniteDistribution
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
open MeasureTheory
universe u
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeMollifiers
open NativeCompactTestStages

/-- Generic Banach coefficient readout is used only to induct through the
actual finite jet tensor codomains. No Hilbert carrier is substituted. -/
def coefficientConvolution (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : NativeE d → F) : NativeE d → F :=
  convolution (mollifier d ε hε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem coefficientConvolution_fderiv (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : NativeE d → F) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    fderiv ℝ (coefficientConvolution d ε hε f) =
      coefficientConvolution d ε hε (fderiv ℝ f) := by
  funext x
  have hh := (hc.hasFDerivAt_convolution_right (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifier_smooth d ε hε).continuous.locallyIntegrable (hf.of_le (by simp)) x).fderiv
  have hL : ContinuousLinearMap.precompR (NativeE d)
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NativeE d →L[ℝ] F) →L[ℝ] (NativeE d →L[ℝ] F)) := by
    ext c a v
    rfl
  change fderiv ℝ (convolution (mollifier d ε hε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume) x = _
  rw [hh,hL]
  rfl

theorem coefficientConvolution_bound (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : NativeE d → F) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (x : NativeE d) :
    ‖coefficientConvolution d ε hε f x‖ ≤ C := by
  have hi := (mollifier_compact d ε hε).convolutionExists_left (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier_smooth d ε hε).continuous hf.locallyIntegrable x
  have hm : Integrable (fun y : NativeE d => C * mollifier d ε hε y) volume :=
    ((mollifier_smooth d ε hε).continuous.const_mul C).integrable_of_hasCompactSupport
      (mollifier_compact d ε hε).mul_left
  change ‖∫ y, mollifier d ε hε y • f (x-y)‖ ≤ C
  calc
    _ ≤ ∫ y, ‖mollifier d ε hε y • f (x-y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * mollifier d ε hε y := by
      apply integral_mono hi.norm hm
      intro y
      change ‖mollifier d ε hε y • f (x-y)‖ ≤ C * mollifier d ε hε y
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mollifier_nonneg d ε hε y)]
      nlinarith [hb (x-y), mollifier_nonneg d ε hε y]
    _ = C := by rw [integral_const_mul, mollifier_integral, mul_one]

theorem coefficientConvolution_jet_bound (d : ℕ) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : NativeE d → F), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (C : ℝ), 0 ≤ C → (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) →
      ∀ x, ‖iteratedFDeriv ℝ n (coefficientConvolution d ε hε f) x‖ ≤ C := by
  induction n with
  | zero =>
    intro F _ _ f hf hc C hC hb x
    rw [norm_iteratedFDeriv_zero]
    apply coefficientConvolution_bound d ε hε f hf.continuous C hC _ x
    intro y
    simpa only [norm_iteratedFDeriv_zero] using hb y
  | succ n ih =>
    intro F _ _ f hf hc C hC hb x
    rw [← norm_iteratedFDeriv_fderiv, coefficientConvolution_fderiv d ε hε f hf hc]
    apply ih (NativeE d →L[ℝ] F) (fderiv ℝ f) (hf.fderiv_right (by simp)) (hc.fderiv ℝ) C hC _ x
    intro y
    simpa only [norm_iteratedFDeriv_fderiv] using hb y

theorem stage_global_jet_bound (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (f : testStage d r K) (N n : ℕ) (hn : n ≤ N) (x : NativeE d) :
    ‖iteratedFDeriv ℝ n f.val x‖ ≤ jetMax N f := by
  by_cases hx : x ∈ K
  · exact norm_iteratedFDeriv_le_jetMax hK N f n hn x hx
  · have hs : tsupport f.val ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro y hy
      by_contra hnot
      exact hy (f.property.2 y hnot)
    have hz : iteratedFDeriv ℝ n f.val x = 0 := by
      by_contra hnot
      exact hx (hs ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := f.val) n) (subset_closure hnot)))
    rw [hz, norm_zero]
    exact jetMax_nonneg hK N f

/-- Literal compact Minkowski support inflation in the SAME chart. -/
def inflatedSupport (d : ℕ) (K : Set (NativeE d)) (ε : ℝ) : Set (NativeE d) :=
  (fun p : NativeE d × NativeE d => p.1 + p.2) '' (K ×ˢ Metric.closedBall 0 ε)

theorem inflatedSupport_compact (d : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) (ε : ℝ) :
    IsCompact (inflatedSupport d K ε) :=
  (hK.prod (isCompact_closedBall (0 : NativeE d) ε)).image (continuous_fst.add continuous_snd)

theorem inflatedSupport_margin (d : ℕ) (K : Set (NativeE d)) (ε : ℝ) :
    ∀ x ∉ inflatedSupport d K ε, ∀ z ∈ K, ε ≤ ‖x-z‖ := by
  intro x hx z hz
  by_contra h
  have hh : ‖x-z‖ < ε := lt_of_not_ge h
  apply hx
  refine ⟨(z,x-z),⟨hz,?_⟩,?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using le_of_lt hh
  · simp

theorem smoothStage_jetMax_contraction (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (K L : Set (NativeE d)) (hK : IsCompact K) (f : testStage d r K)
    (hmargin : ∀ x ∉ L, ∀ z ∈ K, ε ≤ ‖x-z‖) (N : ℕ) :
    jetMax N (smoothStage d r ε hε K L f hmargin) ≤ jetMax N f := by
  apply jetMax_le N _ _ (jetMax_nonneg hK N f)
  intro n hn x hx
  exact coefficientConvolution_jet_bound d ε hε n (NativeE r) f f.property.1
    (compactTest_hasCompactSupport d r (stageInclusion hK f))
    (jetMax N f) (jetMax_nonneg hK N f)
    (stage_global_jet_bound d r K hK f N n hn) x

/-- The actual convolution action now closes as E01 ChartDistribution.
The original T's finite order N and constant C on inflated K are retained. -/
def distributionConvolution (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (T : ChartDistribution d r) : ChartDistribution d r where
  toLinearMap := distributionConvolutionLinear d r ε hε T
  stagewise K hK := by
    let L := inflatedSupport d K ε
    have hL : IsCompact L := inflatedSupport_compact d K hK ε
    let hmargin : ∀ x ∉ L, ∀ z ∈ K, ε ≤ ‖x-z‖ := inflatedSupport_margin d K ε
    obtain ⟨N,C,hC,hbound⟩ := T.stagewise L hL
    refine ⟨N,C,hC,?_⟩
    intro f
    let g := smoothStage d r ε hε K L f hmargin
    have heq : smoothCompactTest d r ε hε (stageInclusion hK f) = stageInclusion hL g := by
      apply Subtype.ext
      rfl
    change ‖T.toLinearMap (smoothCompactTest d r ε hε (stageInclusion hK f))‖ ≤ _
    rw [heq]
    exact (hbound g).trans (mul_le_mul_of_nonneg_left
      (smoothStage_jetMax_contraction d r ε hε K L hK f hmargin N) hC)

theorem distributionConvolution_derivative_action (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (v : NativeE d) (T : ChartDistribution d r) (f : compactTests d r) :
    (distributionConvolution d r ε hε (distributionDerivative d r v T)).toLinearMap f =
      (distributionDerivative d r v (distributionConvolution d r ε hε T)).toLinearMap f :=
  distribution_derivative_convolution d r ε hε v T f

#print axioms coefficientConvolution_fderiv
#print axioms coefficientConvolution_bound
#print axioms coefficientConvolution_jet_bound
#print axioms stage_global_jet_bound
#print axioms smoothStage_jetMax_contraction
#print axioms distributionConvolution
#print axioms distributionConvolution_derivative_action
end NativeMollifiers
end KnotHolonomy.ContractRevision20261117.SourceForward0306
