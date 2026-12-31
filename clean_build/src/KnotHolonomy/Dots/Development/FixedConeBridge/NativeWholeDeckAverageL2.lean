import KnotHolonomy.Dots.Development.FixedConeBridge.NativeDeckAverageL2Representative

/-!
# Whole-source continuity of the actual native finite deck average

The pre-existing isometric whole/open L2 equivalence removes the null axis.
Conjugating the genuine native finite average therefore acts on the original
whole regular measure, and its restriction is exactly the native average used
by the pre-existing smooth compact test descent.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis
open SingularAnalysis.FixedCone SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual native average on the unchanged whole regular-source L2 carrier. -/
def nativeWholeDeckAverageL2 (K : Representative) {n : ℕ} (hn : n ≠ 0) (ell : ℕ)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    WholeRegularSourceL2 K R →L[ℝ] WholeRegularSourceL2 K R :=
  (regularSourceL2Equiv K hR).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((nativeRegularDeckAverageL2 K hn ell hR).comp
      (regularSourceL2Equiv K hR).toContinuousLinearEquiv.toContinuousLinearMap)

theorem nativeWholeDeckAverageL2_apply_norm_le (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : WholeRegularSourceL2 K R) : ‖nativeWholeDeckAverageL2 K hn ell hR u‖ ≤ ‖u‖ := by
  change ‖(regularSourceL2Equiv K hR).symm
    (nativeRegularDeckAverageL2 K hn ell hR (regularSourceL2Equiv K hR u))‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using!
    nativeRegularDeckAverageL2_apply_norm_le K hn ell hR (regularSourceL2Equiv K hR u)

theorem nativeWholeDeckAverageL2_norm_le (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K) :
    ‖nativeWholeDeckAverageL2 K hn ell hR‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [one_mul] using nativeWholeDeckAverageL2_apply_norm_le K hn ell hR u

/-- The original whole/open restriction intertwines the two actual averages. -/
theorem nativeWholeDeckAverageL2_restrict (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : WholeRegularSourceL2 K R) :
    regularSourceL2Equiv K hR (nativeWholeDeckAverageL2 K hn ell hR u) =
      nativeRegularDeckAverageL2 K hn ell hR (regularSourceL2Equiv K hR u) :=
  (regularSourceL2Equiv K hR).apply_symm_apply _

/-- Direct consumer for the original native smooth-test descent interface:
average the actual native test and then take its same whole-source class. -/
theorem nativeWholeDeckAverageL2_symm_toLp (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : nativeTubeSourceOpen K → RealForm)
    (hF : MemLp F 2 (regularOpenSourceMeasure K R)) :
    nativeWholeDeckAverageL2 K hn ell hR ((regularSourceL2Equiv K hR).symm (hF.toLp F)) =
      (regularSourceL2Equiv K hR).symm
        ((regularDeckAverage_memLp K hn ell hR F hF).toLp (regularDeckAverage K hn ell F)) := by
  apply (regularSourceL2Equiv K hR).injective
  rw [nativeWholeDeckAverageL2_restrict,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact nativeRegularDeckAverageL2_toLp K hn ell hR F hF

/-- A whole-source MemLp function is sent to the exact native average of its
literal punctured restriction, then to its original whole-source L2 class. -/
theorem nativeWholeDeckAverageL2_toLp (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : Source → RealForm) (hF : MemLp F 2 (regularTubeSourceMeasure K R)) :
    nativeWholeDeckAverageL2 K hn ell hR (hF.toLp F) =
      (regularSourceL2Equiv K hR).symm
        ((regularDeckAverage_memLp K hn ell hR
          (F ∘ (Subtype.val : nativeTubeSourceOpen K → Source))
          (hF.comp_measurePreserving (regularSourceInclusionMeasurePreserving K hR))).toLp
            (regularDeckAverage K hn ell (F ∘ (Subtype.val : nativeTubeSourceOpen K → Source)))) := by
  apply (regularSourceL2Equiv K hR).injective
  rw [nativeWholeDeckAverageL2_restrict,LinearIsometryEquiv.apply_symm_apply]
  have hr : regularSourceL2Equiv K hR (hF.toLp F) =
      (hF.comp_measurePreserving (regularSourceInclusionMeasurePreserving K hR)).toLp
        (F ∘ (Subtype.val : nativeTubeSourceOpen K → Source)) := rfl
  rw [hr]
  exact nativeRegularDeckAverageL2_toLp K hn ell hR _ _

theorem nativeWholeDeckAverageL2_idempotent (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : WholeRegularSourceL2 K R) :
    nativeWholeDeckAverageL2 K hn ell hR (nativeWholeDeckAverageL2 K hn ell hR u) =
      nativeWholeDeckAverageL2 K hn ell hR u := by
  apply (regularSourceL2Equiv K hR).injective
  simp only [nativeWholeDeckAverageL2_restrict]
  exact nativeRegularDeckAverageL2_idempotent K hn ell hR _

/-- Simultaneous value/output convergence survives the actual finite average
in the unchanged whole-source product L2 norm. -/
theorem nativeWholeDeckAverageL2_graph_tendsto (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) {R : ℝ} (hR : R ≤ innerRadius K)
    {ι : Type*} {l : Filter ι}
    {f : ι → WholeRegularSourceL2 K R × WholeRegularSourceL2 K R}
    {w : WholeRegularSourceL2 K R × WholeRegularSourceL2 K R}
    (hf : Tendsto f l (𝓝 w)) :
    Tendsto (fun j => (nativeWholeDeckAverageL2 K hn ell hR (f j).1,
      nativeWholeDeckAverageL2 K hn ell hR (f j).2)) l
      (𝓝 (nativeWholeDeckAverageL2 K hn ell hR w.1,
        nativeWholeDeckAverageL2 K hn ell hR w.2)) := by
  have hc : Continuous (fun v : WholeRegularSourceL2 K R × WholeRegularSourceL2 K R =>
      (nativeWholeDeckAverageL2 K hn ell hR v.1,nativeWholeDeckAverageL2 K hn ell hR v.2)) := by
    fun_prop
  exact (hc.tendsto w).comp hf

/-- The genuine full lift of any original native H element is fixed by the
whole-source average, with equivariance supplied by the actual cover formula. -/
theorem nativeWholeDeckAverageL2_wholeCover (K : Representative) {n : ℕ}
    (hn : n ≠ 0) (ell : ℕ) (z₀ : Circle) (b : Complement K)
    {R : ℝ} (hR : R ≤ innerRadius K) (u : H K (n : ℝ)) :
    nativeWholeDeckAverageL2 K hn ell hR (wholeRegularCoverL2Map K hn ell z₀ b hR u) =
      wholeRegularCoverL2Map K hn ell z₀ b hR u := by
  apply (regularSourceL2Equiv K hR).injective
  rw [nativeWholeDeckAverageL2_restrict]
  change nativeRegularDeckAverageL2 K hn ell hR
    (regularSourceL2Equiv K hR ((regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR u))) =
    regularSourceL2Equiv K hR ((regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR u))
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact nativeRegularDeckAverageL2_fixed K hn ell hR (regularCoverFunction K n ell z₀ u)
    (regularCoverFunction_memLp K hn ell z₀ b hR (Lp.memLp u))
    (regularCoverFunction_equivariant K hn ell z₀ u)

end KnotHolonomy.Dots.Development.FixedConeBridge
