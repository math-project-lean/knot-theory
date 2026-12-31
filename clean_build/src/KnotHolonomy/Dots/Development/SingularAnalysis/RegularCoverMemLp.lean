import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoveredMeasure
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceMeasureRadius
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverFiberMap

/-! Actual measurable physical coefficient pullback and exact L2 scaling on the
regular source. All fields use the existing real Hilbert four-component fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Literal regular-cover coefficient lift of a native physical coefficient function. -/
def regularCoverFunction (K : Representative) (n ell : ℕ) (z₀ : Circle)
    (f : Complement K → RealForm) (x : nativeTubeSourceOpen K) : RealForm :=
  regularCoverFiberMap K n ell z₀ x (f (nativeTubeCoveredParam K n x))

/-- Native a.e. properties pull back through the genuine parameter, with exact
measure transport supplying the null-set statement. -/
theorem nativeTubeCoveredParam_ae (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K) {P : Complement K → Prop}
    (hP : ∀ᵐ p ∂patchedConeMeasure K (n : ℝ), P p) :
    ∀ᵐ x ∂regularOpenSourceMeasure K R, P (nativeTubeCoveredParam K n x) := by
  apply ae_of_ae_map (nativeTubeCoveredParam_contMDiff K n).continuous.measurable.aemeasurable
  rw [nativeTubeCoveredParam_map K hn b hR]
  exact Measure.ae_smul_measure (hP.filter_mono (ae_mono Measure.restrict_le_self)) _

/-- The actual native L2 function remains L2 after composition with the genuine
covered parameter. The finite degree is derived from the map equality. -/
theorem nativeTubeCoveredParam_memLp (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    {f : Complement K → RealForm} (hf : MemLp f 2 (patchedConeMeasure K (n : ℝ))) :
    MemLp (f ∘ nativeTubeCoveredParam K n) 2 (regularOpenSourceMeasure K R) := by
  apply MemLp.comp_of_map _ (nativeTubeCoveredParam_contMDiff K n).continuous.measurable.aemeasurable
  rw [nativeTubeCoveredParam_map K hn b hR]
  exact (hf.restrict _).smul_measure (by simp)

/-- Genuine strong measurability of the full covector and color transformation. -/
theorem regularCoverFunction_aestronglyMeasurable (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    {f : Complement K → RealForm} (hf : MemLp f 2 (patchedConeMeasure K (n : ℝ))) :
    AEStronglyMeasurable (regularCoverFunction K n ell z₀ f) (regularOpenSourceMeasure K R) := by
  have hc : Continuous (fun p : (RealForm →L[ℝ] RealForm) × RealForm => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.comp_aestronglyMeasurable
    ((regularCoverFiberMap_continuous K hn ell z₀).aestronglyMeasurable.prodMk
      (nativeTubeCoveredParam_memLp K hn b hR hf).aestronglyMeasurable)

/-- Full physical fiber isometry holds almost everywhere for the actual smaller source volume. -/
theorem regularCoverFunction_norm_ae (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) {R : ℝ} (hR : R ≤ innerRadius K) (f : Complement K → RealForm) :
    ∀ᵐ x ∂regularOpenSourceMeasure K R,
      ‖regularCoverFunction K n ell z₀ f x‖ = ‖f (nativeTubeCoveredParam K n x)‖ := by
  filter_upwards [regularOpenSourceMeasure_ae_radius K hR] with x hx
  exact regularCoverFiberMap_norm K hn ell z₀ x (hx.le.trans hR) _

/-- Actual L2 membership of the full four-component covered and gauged field. -/
theorem regularCoverFunction_memLp (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    {f : Complement K → RealForm} (hf : MemLp f 2 (patchedConeMeasure K (n : ℝ))) :
    MemLp (regularCoverFunction K n ell z₀ f) 2 (regularOpenSourceMeasure K R) :=
  (nativeTubeCoveredParam_memLp K hn b hR hf).congr_norm
    (regularCoverFunction_aestronglyMeasurable K hn ell z₀ b hR hf)
    ((regularCoverFunction_norm_ae K hn ell z₀ hR f).mono fun _ hx => hx.symm)

/-- Exact seminorm degree factor, retaining the restriction to the actual native tube. -/
theorem regularCoverFunction_eLpNorm (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    {f : Complement K → RealForm} (hf : MemLp f 2 (patchedConeMeasure K (n : ℝ))) :
    eLpNorm (regularCoverFunction K n ell z₀ f) 2 (regularOpenSourceMeasure K R) =
      (n : ENNReal) ^ ((1 / (2 : ENNReal)).toReal) *
        eLpNorm f 2 ((patchedConeMeasure K (n : ℝ)).restrict (complementTubeBall K R)) := by
  rw [eLpNorm_congr_norm_ae
    (regularCoverFunction_aestronglyMeasurable K hn ell z₀ b hR hf)
    (nativeTubeCoveredParam_memLp K hn b hR hf).aestronglyMeasurable
    (regularCoverFunction_norm_ae K hn ell z₀ hR f)]
  have hm : AEStronglyMeasurable f
      (Measure.map (nativeTubeCoveredParam K n) (regularOpenSourceMeasure K R)) := by
    rw [nativeTubeCoveredParam_map K hn b hR]
    exact (hf.restrict _).aestronglyMeasurable.smul_measure _
  rw [← eLpNorm_map_measure hm
    (nativeTubeCoveredParam_contMDiff K n).continuous.measurable.aemeasurable,
    nativeTubeCoveredParam_map K hn b hR,
    eLpNorm_smul_measure_of_ne_top (by norm_num : (2 : ENNReal) ≠ (⊤ : ENNReal)) f _ (hf.restrict _).aestronglyMeasurable]
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
