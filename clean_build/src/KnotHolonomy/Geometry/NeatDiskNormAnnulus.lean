import KnotHolonomy.Geometry.NeatDiskNormCoordinates
import KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
import KnotHolonomy.Geometry.RadialDiskReparametrization

/-!
# Actual normalized norm-level annuli of neat immersed disks

The literal selected norm radius gives an actual smooth source annulus and an
actual sphere-valued normalized map. Embedding and immersion assertions for its
circle levels use only levels at most one, where the original closed-disk
regularity and boundary separation apply. No collar modification is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Geometry.NeatDiskNormAnnulus
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.NeatDiskBoundaryCollar
open KnotHolonomy.Geometry.NeatDiskNormCoordinates
open KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
open KnotHolonomy.Geometry.CollaredCrossingAttachment
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Literal source point of the selected norm-level radius. -/
def normSource (f : E2 → E4) (a b : ℝ) (x : ℝ × Circle) : E2 :=
  normLevelRadius f a b x • circlePoint x.2

/-- Literal ambient normalization of the actual norm level. -/
def normalizedLevel (f : E2 → E4) (a b : ℝ) (x : ℝ × Circle) : E4 :=
  x.1⁻¹ • f (normSource f a b x)

/-- The actual open target cylinder of norm levels. -/
def targetCylinder (c d : ℝ) : TopologicalSpace.Opens (ℝ × Circle) :=
  ⟨Ioo c d ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ⟩

/-- The inherited actual smooth target cylinder. -/
abbrev TargetCylinder (c d : ℝ) := targetCylinder c d

/-- Literal open source annulus described by actual source and image norms. -/
def sourceNormAnnulus (f : E2 → E4) (a b c d : ℝ) : Set E2 :=
  {p | ‖p‖ ∈ Ioo a b ∧ ‖f p‖ ∈ Ioo c d}

/-- The actual source norm radius is exactly the selected radius. -/
theorem normSource_norm (f : E2 → E4) {a b : ℝ} (x : ℝ × Circle)
    (ha : 0 < a) (hRoot : normLevelRadius f a b x ∈ Ioo a b) :
    ‖normSource f a b x‖ = normLevelRadius f a b x := by
  have hr : 0 < normLevelRadius f a b x := ha.trans hRoot.1
  simp only [normSource, norm_smul, Real.norm_eq_abs, abs_of_pos hr, circlePoint_norm, mul_one]

/-- The source circle direction is recovered literally, without an angle choice. -/
theorem normSource_polarCircle (f : E2 → E4) {a b : ℝ} (x : ℝ × Circle)
    (ha : 0 < a) (hRoot : normLevelRadius f a b x ∈ Ioo a b) :
    polarCircle (normSource f a b x) = x.2 :=
  polarCircle_radial (ha.trans hRoot.1) x.2

/-- Every actual selected target root normalizes to the unit sphere. -/
theorem normalizedLevel_norm (f : E2 → E4) {a b : ℝ} (x : ℝ × Circle)
    (hs : 0 < x.1) (hEq : radialNorm f (normLevelRadius f a b x, x.2) = x.1) :
    ‖normalizedLevel f a b x‖ = 1 := by
  change ‖x.1⁻¹ • f (normLevelRadius f a b x • circlePoint x.2)‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
  change x.1⁻¹ * radialNorm f (normLevelRadius f a b x, x.2) = 1
  rw [hEq, inv_mul_cancel₀ hs.ne']

/-- Source coordinates are actually jointly C∞ on the true target cylinder. -/
theorem normSource_contMDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (x : ℝ × Circle) (hx : x.1 ∈ Ioo c d) :
    ContMDiffAt cylinderModel 𝓘(ℝ, E2) ∞ (normSource f a b) x :=
  (normLevelRadius_contMDiffAt f hf ha hab hEnds hBound hMono x hx).smul
    (KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff.contMDiffAt.comp x
      contMDiffAt_snd)

/-- Actual ambient normalization is jointly C∞ at positive target levels. -/
theorem normalizedLevel_contMDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (x : ℝ × Circle) (hx : x.1 ∈ Ioo c d) (hs : 0 < x.1) :
    ContMDiffAt cylinderModel 𝓘(ℝ, E4) ∞ (normalizedLevel f a b) x := by
  have hInv : ContMDiffAt cylinderModel 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × Circle => y.1⁻¹) x :=
    (contDiffAt_id.inv hs.ne').contMDiffAt.comp x contMDiffAt_fst
  exact hInv.smul (hf.contMDiff.contMDiffAt.comp x
    (normSource_contMDiffAt f hf ha hab hEnds hBound hMono x hx))

/-- Literal sphere-valued joint norm-level map on its actual target cylinder. -/
def sphereLevel (f : E2 → E4) {a b c d : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (x : TargetCylinder c d) : S3 :=
  ⟨normalizedLevel f a b x, mem_sphere_zero_iff_norm.mpr
    (normalizedLevel_norm f x (hc.trans x.property.1.1)
      (by simpa only [Prod.mk.eta] using
        (normLevelRadius_spec_on_target f hf hab hEnds x.property.1 x.1.2).2))⟩

@[simp] theorem sphereLevel_coe (f : E2 → E4) {a b c d : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (x : TargetCylinder c d) :
    (sphereLevel f hf hab hc hEnds x : E4) = normalizedLevel f a b x := rfl

/-- The literal sphere-valued joint map is genuinely C∞. -/
theorem sphereLevel_contMDiff (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    ContMDiff cylinderModel (𝓡 3) ∞ (sphereLevel f hf.continuous hab hc hEnds) := by
  have hAmbient : ContMDiff cylinderModel 𝓘(ℝ, E4) ∞
      (fun x : TargetCylinder c d => normalizedLevel f a b x) := by
    intro x
    exact (normalizedLevel_contMDiffAt f hf ha hab hEnds hBound hMono x
      x.property.1 (hc.trans x.property.1.1)).comp x
      (contMDiff_subtype_val (U := targetCylinder c d) x)
  exact hAmbient.codRestrict_sphere (n := 3) _

/-- A fixed actual target level as a literal sphere-valued circle. -/
def sphereCircle (f : E2 → E4) {a b c d s : ℝ} (hf : Continuous f) (hab : a ≤ b)
    (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hs : s ∈ Ioo c d) (z : Circle) : S3 :=
  sphereLevel f hf hab hc hEnds ⟨(s, z), hs, mem_univ z⟩

@[simp] theorem sphereCircle_coe (f : E2 → E4) {a b c d s : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hs : s ∈ Ioo c d) (z : Circle) :
    (sphereCircle f hf hab hc hEnds hs z : E4) = normalizedLevel f a b (s, z) := rfl

/-- Each literal sphere circle is actually C∞. -/
theorem sphereCircle_contMDiff (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) :
    ContMDiff (𝓡 1) (𝓡 3) ∞ (sphereCircle f hf.continuous hab hc hEnds hs) := by
  have hSection : ContMDiff (𝓡 1) cylinderModel ∞
      (fun z : Circle => (⟨(s, z), hs, mem_univ z⟩ : TargetCylinder c d)) := by
    apply (ContMDiff.subtypeVal_comp_iff (targetCylinder c d) _).mp
    exact contMDiff_const.prodMk contMDiff_id
  exact (sphereLevel_contMDiff f hf ha hab hc hEnds hBound hMono).comp hSection

/-- Actual norm-level source points at levels at most one lie in closedD2. -/
theorem normSource_mem_closedD2 (K : Representative) (f : E2 → E4)
    (hf : Continuous f) {a b c d s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) (z : Circle) :
    normSource f a b (s, z) ∈ closedD2 := by
  have hab : a ≤ b := (ha1.trans hb1).le
  have hRoot := normLevelRadius_spec_on_target f hf hab hEnds hs z
  have hr : normLevelRadius f a b (s, z) ≤ 1 := by
    rcases eq_or_lt_of_le hs1 with rfl | hslt
    · rw [normLevelRadius_one K f ha1 hb1 hBoundary hMono]
    · exact ((normLevelRadius_lt_one_iff K f hf ha1 hb1 hBoundary hEnds hMono hs z).mpr hslt).le
  simpa only [closedD2, Metric.mem_closedBall, dist_zero_right,
    normSource_norm f (s, z) ha hRoot.1] using hr

/-- Literal angular normalization at boundary norm one is the original knot. -/
theorem normalizedLevel_one (K : Representative) (f : E2 → E4) {a b : ℝ}
    (ha1 : a < 1) (hb1 : 1 < b)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (z : Circle) : normalizedLevel f a b (1, z) = ambientKnot K z := by
  simp only [normalizedLevel, normSource, normLevelRadius_one K f ha1 hb1 hBoundary hMono,
    inv_one, one_smul, hBoundary]

def sourceDomain (f : E2 → E4) (hf : Continuous f) (a b c d : ℝ) :
    TopologicalSpace.Opens E2 :=
  ⟨sourceNormAnnulus f a b c d,
    (isOpen_Ioo.preimage continuous_norm).inter (isOpen_Ioo.preimage hf.norm)⟩

/-- Literal inverse coordinates of an actual source point. -/
def sourceCoordinates (f : E2 → E4) (p : E2) : ℝ × Circle := (‖f p‖, polarCircle p)

/-- Actual norm source points belong to the actual source annulus. -/
theorem normSource_mem_sourceDomain (f : E2 → E4) (hf : Continuous f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (x : TargetCylinder c d) : normSource f a b x ∈ sourceDomain f hf a b c d := by
  have hRoot := normLevelRadius_spec_on_target f hf hab hEnds x.property.1 x.1.2
  have hRoot' : normLevelRadius f a b x ∈ Ioo a b ∧
      radialNorm f (normLevelRadius f a b x, x.1.2) = x.1.1 := by
    simpa only [Prod.mk.eta] using hRoot
  exact ⟨by rw [normSource_norm f x ha hRoot'.1]; exact hRoot'.1,
    by change radialNorm f (normLevelRadius f a b x, x.1.2) ∈ Ioo c d
       rw [hRoot'.2]; exact x.property.1⟩

/-- Actual inverse norm/polar coordinates recover every actual target point. -/
theorem sourceCoordinates_normSource (f : E2 → E4) (hf : Continuous f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (x : ℝ × Circle) (hx : x.1 ∈ Ioo c d) :
    sourceCoordinates f (normSource f a b x) = x := by
  have hRoot := normLevelRadius_spec_on_target f hf hab hEnds hx x.2
  have hRoot' : normLevelRadius f a b x ∈ Ioo a b ∧
      radialNorm f (normLevelRadius f a b x, x.2) = x.1 := by
    simpa only [Prod.mk.eta] using hRoot
  apply Prod.ext
  · exact hRoot'.2
  · exact normSource_polarCircle f x ha hRoot'.1

/-- Literal selected source coordinates recover each actual source-annulus point. -/
theorem normSource_sourceCoordinates (f : E2 → E4) {a b c d : ℝ} (ha : 0 < a)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : E2) (hp : p ∈ sourceNormAnnulus f a b c d) :
    normSource f a b (sourceCoordinates f p) = p := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (ha.trans hp.1.1)
  have hEq : radialNorm f (‖p‖, polarCircle p) = ‖f p‖ := by
    change ‖f (‖p‖ • circlePoint (polarCircle p))‖ = ‖f p‖
    rw [norm_smul_circlePoint_polarCircle hp0]
  have hRoot := normLevelRadius_eq_of_root f a b ‖f p‖ (polarCircle p)
    (hMono (polarCircle p)) hp.1 hEq
  change normLevelRadius f a b (‖f p‖, polarCircle p) • circlePoint (polarCircle p) = p
  rw [hRoot, norm_smul_circlePoint_polarCircle hp0]

/-- Actual norm/polar inverse coordinates are jointly C∞ on the actual annulus. -/
theorem sourceCoordinates_contMDiffAt (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c) (p : E2)
    (hp : p ∈ sourceNormAnnulus f a b c d) :
    ContMDiffAt 𝓘(ℝ, E2) cylinderModel ∞ (sourceCoordinates f) p := by
  have hp0 : p ≠ 0 := norm_pos_iff.mp (ha.trans hp.1.1)
  have hfp0 : f p ≠ 0 := norm_pos_iff.mp (hc.trans hp.2.1)
  exact (hf.contDiffAt.norm ℝ hfp0).contMDiffAt.prodMk (polarCircle_contMDiffAt hp0)

/-- An actual C∞ diffeomorphism from the target norm cylinder onto the literal
source norm annulus, with actual norm/polar inverse and both proved inverse laws. -/
def normAnnulusDiffeomorph (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) :
    Diffeomorph cylinderModel 𝓘(ℝ, E2) (TargetCylinder c d)
      (sourceDomain f hf.continuous a b c d) ∞ where
  toEquiv :=
    { toFun := fun x => ⟨normSource f a b x, normSource_mem_sourceDomain f hf.continuous ha hab hEnds x⟩
      invFun := fun p => ⟨sourceCoordinates f p, p.property.2, mem_univ _⟩
      left_inv := fun x => Subtype.ext (sourceCoordinates_normSource f hf.continuous ha hab hEnds x x.property.1)
      right_inv := fun p => Subtype.ext (normSource_sourceCoordinates f ha hMono p p.property) }
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff (sourceDomain f hf.continuous a b c d) _).mp
    intro x
    exact (normSource_contMDiffAt f hf ha hab hEnds hBound hMono x x.property.1).comp x
      (contMDiff_subtype_val (U := targetCylinder c d) x)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (targetCylinder c d) _).mp
    intro p
    exact (sourceCoordinates_contMDiffAt f hf ha hc p p.property).comp p
      (contMDiff_subtype_val (U := sourceDomain f hf.continuous a b c d) p)

@[simp] theorem normAnnulusDiffeomorph_apply (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (x : TargetCylinder c d) :
    (normAnnulusDiffeomorph f hf ha hab hc hEnds hBound hMono x : E2) = normSource f a b x := rfl

@[simp] theorem normAnnulusDiffeomorph_symm_apply (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (p : sourceDomain f hf.continuous a b c d) :
    ((normAnnulusDiffeomorph f hf ha hab hc hEnds hBound hMono).symm p : ℝ × Circle) =
      sourceCoordinates f p := rfl



open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.LocalDiffeomorphImmersion
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact

private theorem circle_euclidean_isImmersionAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : Circle → E} (hg : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ g) (z : Circle)
    (hreg : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) g z) :
    IsImmersionAt (𝓡 1) 𝓘(ℝ, E) ∞ g z := by
  let A := EuclideanSpace ℝ (Fin 1)
  let c : OpenPartialHomeomorph Circle A := chartAt A z
  have hz : z ∈ c.source := mem_chart_source A z
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle :=
    IsManifold.chart_mem_maximalAtlas z
  have hct : c.target = univ := by
    change (stereographic' (E := ℂ) 1 (-z)).target = univ
    exact stereographic'_target _
  have hcs : ContMDiff (𝓡 1) (𝓡 1) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← hct]
    exact contMDiffOn_chart_symm
  have hq : ContDiff ℝ ∞ (g ∘ c.symm) := (hg.comp hcs).contDiff
  have hci : IsDiffImmersionAt (𝓡 1) (𝓡 1) c.symm (c z) :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      ((mdifferentiable_chart (I := 𝓡 1) z).symm.mfderiv_injective (c.map_source hz))
  have hgz : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E) g (c.symm (c z)) := by
    rw [c.left_inv hz]
    exact hreg
  have hqi : Injective (fderiv ℝ (g ∘ c.symm) (c z)) := by
    have hd := hgz.comp hci
    intro u v huv
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)).symm.injective
    apply hd.mfderiv_injective
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ c.symm) (c z))).symm
        (fderiv ℝ (g ∘ c.symm) (c z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)).symm u))) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ c.symm) (c z))).symm
        (fderiv ℝ (g ∘ c.symm) (c z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z))
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)).symm v)))
    rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)).apply_symm_apply,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c z)).apply_symm_apply]
    exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((g ∘ c.symm) (c z))).symm huv
  exact isImmersionAt_of_source_chart c hc hz (isImmersionAt_of_injective_fderiv hq (c z) hqi)

/-- Actual C∞ sphere circles with injective differentials possess genuine
chart-normal-form immersion witnesses; a real compact-neighborhood cutoff
extends their actual local chart coordinates before the finite-dimensional IFT. -/
theorem circle_sphere_isImmersion_of_mfderiv_injective {g : Circle → S3}
    (hg : ContMDiff (𝓡 1) (𝓡 3) ∞ g)
    (hreg : ∀ z : Circle, Injective (mfderiv (𝓡 1) (𝓡 3) g z)) :
    IsImmersion (𝓡 1) (𝓡 3) ∞ g := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro z
  let E3 := EuclideanSpace ℝ (Fin 3)
  let c : OpenPartialHomeomorph S3 E3 := chartAt E3 (g z)
  have hcz : g z ∈ c.source := mem_chart_source E3 (g z)
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
    IsManifold.chart_mem_maximalAtlas (g z)
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) S3 E3 ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  have hLocal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c (g z) :=
    ⟨Φ, hcz, fun _ _ => rfl⟩
  let U : Set Circle := g ⁻¹' c.source
  have hU : IsOpen U := c.open_source.preimage hg.continuous
  have hzU : z ∈ U := hcz
  let q : Circle → E3 := c ∘ g
  have hq : ContMDiffOn (𝓡 1) (𝓡 3) ∞ q U :=
    (contMDiffOn_of_mem_maximalAtlas hc).comp hg.contMDiffOn (fun _ hy => hy)
  obtain ⟨φ, hZero, hOne, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 1)
      hU.isClosed_compl (isClosed_singleton : IsClosed ({z} : Set Circle))
      (disjoint_left.mpr (fun y hy hyz => hy (by simpa only [mem_singleton_iff.mp hyz] using hzU)))
      (n := (⊤ : ℕ∞))
  obtain ⟨Z, hZopen, hUZ, hZzero⟩ := eventually_nhdsSet_iff_exists.mp hZero
  have hSupport : support (φ : Circle → ℝ) ⊆ Zᶜ := by
    intro y hy hyZ
    exact hy (hZzero y hyZ)
  have hTSupportZ : tsupport (φ : Circle → ℝ) ⊆ Zᶜ :=
    closure_minimal hSupport hZopen.isClosed_compl
  have hTSupportU : tsupport (φ : Circle → ℝ) ⊆ U := by
    intro y hy
    by_contra hyU
    exact hTSupportZ hy (hUZ hyU)
  let F : Circle → E3 := fun y => φ y • q y
  have hF : ContMDiff (𝓡 1) (𝓡 3) ∞ F := by
    intro y
    by_cases hy : y ∈ U
    · exact φ.contMDiff.contMDiffAt.smul (hq.contMDiffAt (hU.mem_nhds hy))
    · have hyS : y ∉ tsupport (φ : Circle → ℝ) := fun h => hy (hTSupportU h)
      apply contMDiffAt_const.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (φ : Circle → ℝ)).isOpen_compl.mem_nhds hyS] with w hw
      change φ w • q w = (0 : E3)
      rw [image_eq_zero_of_notMem_tsupport hw, zero_smul]
  obtain ⟨V, hVopen, hzV, hVone⟩ := eventually_nhdsSet_iff_exists.mp hOne
  have hFeq : F =ᶠ[𝓝 z] q := by
    filter_upwards [hVopen.mem_nhds (hzV (mem_singleton z))] with y hy
    change φ y • q y = q y
    rw [hVone y hy, one_smul]
  have hqreg : IsDiffImmersionAt (𝓡 1) (𝓡 3) q z :=
    (hLocal.isDiffImmersionAt (by simp)).comp
      (IsDiffImmersionAt.of_injective_of_finiteDimensional (hreg z))
  have hFreg : IsDiffImmersionAt (𝓡 1) (𝓡 3) F z := hqreg.congr hFeq
  have hFimm : IsImmersionAt (𝓡 1) (𝓡 3) ∞ F z :=
    circle_euclidean_isImmersionAt hF z hFreg
  have hFz : F z = c (g z) := hFeq.eq_of_nhds
  have hInv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ c.symm (F z) :=
    ⟨Φ.symm, by rw [hFz]; exact c.map_source hcz, fun _ _ => rfl⟩
  apply (immersionAt_comp_localDiffeomorphAt hFimm hInv).congr_of_eventuallyEq
  filter_upwards [hFeq, hg.continuous.continuousAt.eventually (c.open_source.mem_nhds hcz)] with y hy hyc
  change c.symm (F y) = g y
  rw [hy]
  exact c.left_inv hyc


def sourceCircle (f : E2 → E4) (a b s : ℝ) (z : Circle) : E2 := normSource f a b (s, z)

/-- Every actual source-level circle is globally C∞. -/
theorem sourceCircle_contMDiff (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (sourceCircle f a b s) :=
  (normLevelRadius_level_contMDiff f hf ha hab hEnds hBound hMono hs).smul
    KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_contMDiff

/-- The actual polar inverse proves injectivity of the actual source circle. -/
theorem sourceCircle_injective (f : E2 → E4) (hf : Continuous f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hs : s ∈ Ioo c d) : Injective (sourceCircle f a b s) := by
  intro z w h
  have hz := normSource_polarCircle f (s, z) ha
    (normLevelRadius_spec_on_target f hf hab hEnds hs z).1
  have hw := normSource_polarCircle f (s, w) ha
    (normLevelRadius_spec_on_target f hf hab hEnds hs w).1
  exact hz.symm.trans ((congrArg polarCircle h).trans hw)

/-- Differentiating the actual polar left inverse proves actual source-circle
regularity, including the angular derivative of the chosen radius. -/
theorem sourceCircle_mfderiv_injective (f : E2 → E4) (hf : ContDiff ℝ ∞ f)
    {a b c d s : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (z : Circle) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, E2) (sourceCircle f a b s) z) := by
  have hA := sourceCircle_contMDiff f hf ha hab hEnds hBound hMono hs
  have hRoot := normLevelRadius_spec_on_target f hf.continuous hab hEnds hs z
  have hA0 : sourceCircle f a b s z ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖normSource f a b (s, z)‖
    rw [normSource_norm f (s, z) ha hRoot.1]
    exact ha.trans hRoot.1.1
  have hLeft : polarCircle ∘ sourceCircle f a b s = id := by
    funext w
    exact normSource_polarCircle f (s, w) ha
      (normLevelRadius_spec_on_target f hf.continuous hab hEnds hs w).1
  have hComp := mfderiv_comp z ((polarCircle_contMDiffAt hA0).mdifferentiableAt (by simp))
    (hA z |>.mdifferentiableAt (by simp))
  intro u v huv
  have h := congrArg (mfderiv 𝓘(ℝ, E2) (𝓡 1) polarCircle (sourceCircle f a b s z)) huv
  change (mfderiv 𝓘(ℝ, E2) (𝓡 1) polarCircle (sourceCircle f a b s z) ∘L
      mfderiv (𝓡 1) 𝓘(ℝ, E2) (sourceCircle f a b s) z) u =
    (mfderiv 𝓘(ℝ, E2) (𝓡 1) polarCircle (sourceCircle f a b s z) ∘L
      mfderiv (𝓡 1) 𝓘(ℝ, E2) (sourceCircle f a b s) z) v at h
  rw [← hComp, hLeft, mfderiv_id] at h
  exact h

/-- Actual boundary separation makes each inside normalized circle injective. -/
theorem normalizedLevel_circle_injective (K : Representative) (f : E2 → E4)
    (hf : Continuous f) {a b c d s r₀ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hr₀a : r₀ ≤ a) (hc : 0 < c)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hSeparated : ∀ p ∈ closedOuterAnnulus r₀, ∀ q ∈ closedD2, f p = f q → p = q)
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) :
    Injective (fun z : Circle => normalizedLevel f a b (s, z)) := by
  have hab : a ≤ b := (ha1.trans hb1).le
  intro z w h
  have hZ := normSource_mem_closedD2 K f hf ha ha1 hb1 hBoundary hEnds hMono hs hs1 z
  have hW := normSource_mem_closedD2 K f hf ha ha1 hb1 hBoundary hEnds hMono hs hs1 w
  have hRoot := normLevelRadius_spec_on_target f hf hab hEnds hs z
  have hZouter : normSource f a b (s, z) ∈ closedOuterAnnulus r₀ :=
    ⟨hZ, by change r₀ ≤ ‖normSource f a b (s, z)‖; rw [normSource_norm f (s, z) ha hRoot.1]; exact hr₀a.trans hRoot.1.1.le⟩
  have hF : f (normSource f a b (s, z)) = f (normSource f a b (s, w)) :=
    smul_right_injective E4 (inv_ne_zero (hc.trans hs.1).ne') h
  exact sourceCircle_injective f hf ha hab hEnds hs (hSeparated _ hZouter _ hW hF)

/-- Actual source-circle regularity and closed-disk regularity prove the
normalized ambient circle is an actual differential immersion. -/
theorem normalizedLevel_circle_isDiffImmersionAt (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hc : 0 < c)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) (z : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E4) (fun z : Circle => normalizedLevel f a b (s, z)) z := by
  have hab : a ≤ b := (ha1.trans hb1).le
  have hAreg : IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, E2) (sourceCircle f a b s) z :=
    IsDiffImmersionAt.of_injective_of_finiteDimensional
      (sourceCircle_mfderiv_injective f hf ha hab hEnds hBound hMono hs z)
  let F : E2 → E4 := fun p => s⁻¹ • f p
  have hF : ContDiff ℝ ∞ F := by
    have hConst : ContDiff ℝ ∞ (fun _ : E2 => s⁻¹) := contDiff_const
    exact hConst.smul hf
  have hFDeriv : fderiv ℝ F (sourceCircle f a b s z) =
      s⁻¹ • fderiv ℝ f (sourceCircle f a b s z) := by
    exact ((hf.differentiable (by simp) _).hasFDerivAt.const_smul s⁻¹).fderiv
  have hFD : Injective (fderiv ℝ F (sourceCircle f a b s z)) := by
    rw [hFDeriv]
    exact (smul_right_injective E4 (inv_ne_zero (hc.trans hs.1).ne')).comp
      (hRegular _ (normSource_mem_closedD2 K f hf.continuous ha ha1 hb1 hBoundary hEnds hMono hs hs1 z))
  have hFM : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E4) F (sourceCircle f a b s z)) := by
    rw [mfderiv_eq_fderiv]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F (sourceCircle f a b s z))).symm.injective.comp
      (hFD.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) (sourceCircle f a b s z)).injective)
  exact (IsDiffImmersionAt.of_injective_of_finiteDimensional hFM).comp hAreg

/-- The actual sphere circle has injective actual manifold differential. -/
theorem sphereCircle_mfderiv_injective (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hc : 0 < c)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 3)
      (sphereCircle f hf.continuous (ha1.trans hb1).le hc hEnds hs) z) := by
  have hab : a ≤ b := (ha1.trans hb1).le
  have hG : MDifferentiableAt (𝓡 1) (𝓡 3)
      (sphereCircle f hf.continuous hab hc hEnds hs) z :=
    (sphereCircle_contMDiff f hf ha hab hc hEnds hBound hMono hs z).mdifferentiableAt (by simp)
  have hCo : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4)
      (sphereCircle f hf.continuous hab hc hEnds hs z) :=
    (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞) _).mdifferentiableAt (by simp)
  exact (IsDiffImmersionAt.of_comp hG hCo
    (normalizedLevel_circle_isDiffImmersionAt K f hf ha ha1 hb1 hc hRegular hBoundary
      hEnds hBound hMono hs hs1 z)).mfderiv_injective


/-- The literal inside sphere circle is an actual strong immersion. -/
theorem sphereCircle_isImmersion (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d s : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hc : 0 < c)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) :
    IsImmersion (𝓡 1) (𝓡 3) ∞
      (sphereCircle f hf.continuous (ha1.trans hb1).le hc hEnds hs) :=
  circle_sphere_isImmersion_of_mfderiv_injective
    (sphereCircle_contMDiff f hf ha (ha1.trans hb1).le hc hEnds hBound hMono hs)
    (sphereCircle_mfderiv_injective K f hf ha ha1 hb1 hc hRegular hBoundary hEnds hBound hMono hs hs1)

/-- Actual separation and compactness prove that an inside sphere circle is a
closed topological embedding of the actual source circle. -/
theorem sphereCircle_isClosedEmbedding (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d s r₀ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hr₀a : r₀ ≤ a) (hc : 0 < c)
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hSeparated : ∀ p ∈ closedOuterAnnulus r₀, ∀ q ∈ closedD2, f p = f q → p = q)
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) :
    _root_.Topology.IsClosedEmbedding
      (sphereCircle f hf.continuous (ha1.trans hb1).le hc hEnds hs) := by
  apply (sphereCircle_contMDiff f hf ha (ha1.trans hb1).le hc hEnds hBound hMono hs).continuous.isClosedEmbedding
  intro z w h
  exact normalizedLevel_circle_injective K f hf.continuous ha ha1 hb1 hr₀a hc
    hBoundary hEnds hMono hSeparated hs hs1 (congrArg Subtype.val h)

/-- Literal actual smooth knot representative at an inside norm level. -/
def levelRepresentative (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d s r₀ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hr₀a : r₀ ≤ a) (hc : 0 < c)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hSeparated : ∀ p ∈ closedOuterAnnulus r₀, ∀ q ∈ closedD2, f p = f q → p = q)
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) : Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding
    (sphereCircle f hf.continuous (ha1.trans hb1).le hc hEnds hs)
    ⟨sphereCircle_isImmersion K f hf ha ha1 hb1 hc hRegular hBoundary hEnds hBound hMono hs hs1,
      (sphereCircle_isClosedEmbedding K f hf ha ha1 hb1 hr₀a hc hBoundary hEnds hBound hMono
        hSeparated hs hs1).isEmbedding⟩

@[simp] theorem levelRepresentative_coe (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d s r₀ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hr₀a : r₀ ≤ a) (hc : 0 < c)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hSeparated : ∀ p ∈ closedOuterAnnulus r₀, ∀ q ∈ closedD2, f p = f q → p = q)
    (hs : s ∈ Ioo c d) (hs1 : s ≤ 1) (z : Circle) :
    (levelRepresentative K f hf ha ha1 hb1 hr₀a hc hRegular hBoundary hEnds hBound hMono
      hSeparated hs hs1 z : E4) = normalizedLevel f a b (s, z) := rfl

/-- Boundary level one is the original actual representative, with literal
parametrization; no image equivalence or orientation change is assumed. -/
theorem levelRepresentative_one (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f) {a b c d r₀ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : 1 < b)
    (hr₀a : r₀ ≤ a) (hc : 0 < c)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hBound : ∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
      0 < ‖f p‖ ∧ 0 < radialNormDerivative f p)
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hSeparated : ∀ p ∈ closedOuterAnnulus r₀, ∀ q ∈ closedD2, f p = f q → p = q)
    (hs : (1 : ℝ) ∈ Ioo c d) :
    levelRepresentative K f hf ha ha1 hb1 hr₀a hc hRegular hBoundary hEnds hBound hMono
      hSeparated hs (le_refl 1) = K := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  apply Subtype.ext
  exact normalizedLevel_one K f ha1 hb1 hBoundary hMono z

/-- Literal norm-level normal form of the original map in the actual source
coordinates. This is an equality of actual functions, not merely first jets. -/
theorem normSource_image_normal_form (f : E2 → E4) (a b : ℝ) (x : ℝ × Circle)
    (hs : x.1 ≠ 0) : f (normSource f a b x) = x.1 • normalizedLevel f a b x := by
  rw [normalizedLevel, smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- A real source-core bound together with actual radial monotonicity separates
the entire star-shaped interior below an actual norm level from that level. -/
theorem image_norm_lt_level_of_source_radius_lt (f : E2 → E4) (hf : Continuous f)
    {a b c d s C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hEnds : ∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z))
    (hMono : ∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b))
    (hCore : ∀ p : E2, ‖p‖ ≤ a → ‖f p‖ ≤ C) (hCs : C < s)
    (hs : s ∈ Ioo c d) (p : E2)
    (hp : ‖p‖ < normLevelRadius f a b (s, polarCircle p)) : ‖f p‖ < s := by
  by_cases hpa : ‖p‖ ≤ a
  · exact (hCore p hpa).trans_lt hCs
  have hpa' : a < ‖p‖ := lt_of_not_ge hpa
  have hp0 : p ≠ 0 := norm_pos_iff.mp (ha.trans hpa')
  have hRoot := normLevelRadius_spec_on_target f hf hab hEnds hs (polarCircle p)
  have hpt : ‖p‖ ∈ Icc a b := ⟨hpa'.le, hp.le.trans hRoot.1.2.le⟩
  have hr : normLevelRadius f a b (s, polarCircle p) ∈ Icc a b := Ioo_subset_Icc_self hRoot.1
  have hLess := hMono (polarCircle p) hpt hr hp
  change radialNorm f (‖p‖, polarCircle p) <
    radialNorm f (normLevelRadius f a b (s, polarCircle p), polarCircle p) at hLess
  rw [hRoot.2] at hLess
  change ‖f (‖p‖ • circlePoint (polarCircle p))‖ < s at hLess
  rwa [norm_smul_circlePoint_polarCircle hp0] at hLess

/-- All actual annulus inputs and the crucial source-core image bound follow
from geometric global neat-disk hypotheses and actual finite-pair separation. -/
theorem exists_normAnnulus_inputs (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hRegular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hBoundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hInterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (hNeat : ∀ z : Circle,
      0 < ⟪ambientKnot K z, fderiv ℝ f (circlePoint z) (circlePoint z)⟫_ℝ)
    (hTransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0) :
    ∃ r₀ a b c d ε C : ℝ,
      r₀ ∈ Ioo (0 : ℝ) 1 ∧ 0 < a ∧ r₀ ≤ a ∧ a < 1 ∧ 1 < b ∧
      0 < c ∧ c < 1 ∧ 1 < d ∧ 0 < ε ∧ C ∈ Ico (0 : ℝ) 1 ∧
      (∀ p : E2, a ≤ ‖p‖ → ‖p‖ ≤ b →
        0 < ‖f p‖ ∧ ε ≤ radialNormDerivative f p) ∧
      (∀ z : Circle, StrictMonoOn (fun t => radialNorm f (t, z)) (Icc a b)) ∧
      (∀ z : Circle, radialNorm f (a, z) < c ∧ d < radialNorm f (b, z)) ∧
      (∀ p ∈ closedOuterAnnulus r₀, ∀ q ∈ closedD2, f p = f q → p = q) ∧
      (∀ p : E2, ‖p‖ ≤ a → ‖f p‖ ≤ C) := by
  obtain ⟨r₀, hr₀, _, hSeparated, _, _⟩ :=
    exists_boundary_separation K f hf hRegular hBoundary hInterior hTransverse
  obtain ⟨a, b, c, d, ε, ha, hra, ha1, hb1, hc, hc1, hd1, hε, hBound, hMono, hEnds⟩ :=
    exists_normCoordinate_intervals_above K f hf hBoundary hNeat r₀ hr₀.2
  obtain ⟨C, hC, hCore⟩ := source_core_image_norm_bound f hf.continuous hInterior a ⟨ha, ha1⟩
  exact ⟨r₀, a, b, c, d, ε, C, hr₀, ha, hra, ha1, hb1, hc, hc1, hd1, hε, hC,
    hBound, hMono, hEnds, hSeparated, hCore⟩

end KnotHolonomy.Geometry.NeatDiskNormAnnulus

