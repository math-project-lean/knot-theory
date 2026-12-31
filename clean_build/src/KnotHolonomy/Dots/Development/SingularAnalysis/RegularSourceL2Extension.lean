import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverL2

/-! Removing the null normal axis changes neither the actual L2 carrier nor its
norm. This is a measure-theoretic extension, with no pointwise Sobolev trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The same regular volume on the whole circle-times-normal-plane source. -/
abbrev WholeRegularSourceL2 (K : Representative) (R : ℝ) :=
  Lp RealForm 2 (regularTubeSourceMeasure K R)

/-- The actual punctured inclusion preserves the complete regular measure. -/
theorem regularSourceInclusionMeasurePreserving (K : Representative) {R : ℝ}
    (hR : R ≤ innerRadius K) : MeasurePreserving
      (fun x : nativeTubeSourceOpen K => (x : Source))
      (regularOpenSourceMeasure K R) (regularTubeSourceMeasure K R) :=
  ⟨measurable_subtype_coe, regularOpenSourceMeasure_map_inclusion K hR⟩

/-- Literal restriction of L2 classes along the genuine native source inclusion. -/
def regularSourceRestriction (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    WholeRegularSourceL2 K R →ₗᵢ[ℝ] RegularSourceL2 K R :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (regularSourceInclusionMeasurePreserving K hR)

/-- Zero extension is only used to construct the inverse a.e. class; it does not
assert continuity at the axis. -/
def regularSourceZeroExtend (K : Representative) (f : nativeTubeSourceOpen K → RealForm) :
    Source → RealForm :=
  Function.extend (fun x : nativeTubeSourceOpen K => (x : Source)) f (fun _ => 0)

theorem regularSourceZeroExtend_apply (K : Representative) (f : nativeTubeSourceOpen K → RealForm)
    (x : nativeTubeSourceOpen K) : regularSourceZeroExtend K f (x : Source) = f x :=
  Subtype.val_injective.extend_apply _ _ _

theorem regularSourceZeroExtend_memLp (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    {f : nativeTubeSourceOpen K → RealForm} (hf : MemLp f 2 (regularOpenSourceMeasure K R)) :
    MemLp (regularSourceZeroExtend K f) 2 (regularTubeSourceMeasure K R) := by
  rw [← regularOpenSourceMeasure_map_inclusion K hR]
  apply (MeasurableEmbedding.subtype_coe (nativeTubeSourceOpen K).isOpen.measurableSet).memLp_map_measure_iff.mpr
  have he : regularSourceZeroExtend K f ∘ (fun x : nativeTubeSourceOpen K => (x : Source)) = f :=
    funext (regularSourceZeroExtend_apply K f)
  exact he.symm ▸ hf

/-- Actual surjectivity, supplied by the measurable zero extension across the null omitted set. -/
theorem regularSourceRestriction_surjective (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    Function.Surjective (regularSourceRestriction K hR) := by
  intro u
  let he := regularSourceZeroExtend_memLp K hR (Lp.memLp u)
  let w : WholeRegularSourceL2 K R := he.toLp (regularSourceZeroExtend K u)
  refine ⟨w, ?_⟩
  apply Lp.ext
  have hw : (w : Source → RealForm) =ᵐ[regularTubeSourceMeasure K R] regularSourceZeroExtend K u :=
    he.coeFn_toLp
  have hp : ∀ᵐ x : nativeTubeSourceOpen K ∂regularOpenSourceMeasure K R, w (x : Source) = regularSourceZeroExtend K u (x : Source) := by
    have hw' : ∀ᵐ y ∂Measure.map (Subtype.val : nativeTubeSourceOpen K → Source)
        (regularOpenSourceMeasure K R), (w : Source → RealForm) y = regularSourceZeroExtend K u y := by
      rw [regularOpenSourceMeasure_map_inclusion K hR]
      exact hw
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hw' 
  filter_upwards [Lp.coeFn_compMeasurePreserving w (regularSourceInclusionMeasurePreserving K hR), hp]
    with x hx hy
  change Lp.compMeasurePreserving _ (regularSourceInclusionMeasurePreserving K hR) w x = u x
  rw [hx]
  exact hy.trans (regularSourceZeroExtend_apply K u x)

/-- Genuine linear isometric equivalence of whole and punctured regular-source L2 spaces. -/
def regularSourceL2Equiv (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    WholeRegularSourceL2 K R ≃ₗᵢ[ℝ] RegularSourceL2 K R :=
  LinearIsometryEquiv.ofSurjective (regularSourceRestriction K hR)
    (regularSourceRestriction_surjective K hR)

/-- The inverse class restricts a.e. to the original punctured class, without choosing an axis trace. -/
theorem regularSourceL2Equiv_symm_ae (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : RegularSourceL2 K R) :
    (fun x : nativeTubeSourceOpen K => ((regularSourceL2Equiv K hR).symm u : Source → RealForm) (x : Source)) =ᵐ[
      regularOpenSourceMeasure K R] u := by
  have h := Lp.coeFn_compMeasurePreserving ((regularSourceL2Equiv K hR).symm u)
    (regularSourceInclusionMeasurePreserving K hR)
  change (regularSourceL2Equiv K hR ((regularSourceL2Equiv K hR).symm u) :
    nativeTubeSourceOpen K → RealForm) =ᵐ[regularOpenSourceMeasure K R] _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- Actual global native H lift into a whole regular-source L2 class, ready for
subsequent weak-axis analysis but supplying no weak derivative by itself. -/
def wholeRegularCoverL2Map (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K) :
    H K (n : ℝ) →L[ℝ] WholeRegularSourceL2 K R :=
  (regularSourceL2Equiv K hR).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (regularCoverL2Map K hn ell z₀ b hR)

theorem wholeRegularCoverL2Map_norm_le (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u : H K (n : ℝ)) :
    ‖wholeRegularCoverL2Map K hn ell z₀ b hR u‖ ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
  change ‖(regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact regularCoverLift_norm_le K hn ell z₀ b hR u

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
