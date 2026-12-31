import KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceFormRatio
import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceMeasure
import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedBoundaryMaps
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Topology.Instances.Matrix
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
Current C3 compatibility supplier, not a new proof of the legacy Stokes mathematics.
This port reuses the proof bodies from the original Task0701 scalar Stokes development.
It does not import or replace the old compiled declarations. Area, oriented ratio,
inclusion, source manifold, boundary maps and area measure are the actual current
KnotHolonomy native objects. The original proof/literal and port deltas are pinned.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 20000000
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Pointwise ENNReal
namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open private sourceInclOriginalEmbedding sourceAreaOriginalLiteralMap from KnotHolonomy.ProofExecution20261113.OriginalProperSourceAxisBoxesSupplyTheirActualPhysicalBulk
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
variable {K : Representative}
section PinnedOriginalTot
set_option backward.isDefEq.respectTransparency false

def properSourceAmbientChartAt (d : ImmersedDisk K) (p : PuncturedSource d) : AmbientHalfspaceChart (PuncturedSource d) :=
  annulusCharts (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball p

def properSourceTotalization (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (x : E2) : PuncturedSource d := by
  classical
  exact if hx : x ∈ PuncturedSource d then ⟨x,hx⟩ else p₀

theorem properSourceTotalization_coe (d : ImmersedDisk K) (p₀ p : PuncturedSource d) :
    properSourceTotalization d p₀ (p : E2) = p := by
  simp only [properSourceTotalization,dite_eq_left p.property]

theorem properSourceTotalization_contMDiffOn (d : ImmersedDisk K) (p₀ : PuncturedSource d) :
    ContMDiffOn 𝓘(ℝ,E2) (𝓡∂ 2) ∞ (properSourceTotalization d p₀) (PuncturedSource d) := by
  intro x hx
  let p : PuncturedSource d := ⟨x,hx⟩
  let c := properSourceAmbientChartAt d p
  have hc : x ∈ c.ambient.source :=
    annulusCharts_cover (punctureGeometry d).center (punctureGeometry d).radius_pos
      (punctureGeometry d).source_ball p
  have hchart (q : PuncturedSource d) (hq : (q : E2) ∈ c.ambient.source) :
      extChartAt (𝓡∂ 2) p q = c.ambient (q : E2) := by
    exact halfspaceChart_apply_val p c.ambient c.cut hq
  let B : Set E2 := PuncturedSource d ∩ c.ambient.source
  have hmaps : MapsTo c.ambient B (range (𝓡∂ 2)) := by
    intro y hy
    let q : PuncturedSource d := ⟨y,hy.1⟩
    refine ⟨(c.chart p) q,?_⟩
    exact hchart q hy.2
  have hrep : ContMDiffWithinAt 𝓘(ℝ,E2) (𝓡∂ 2) ∞
      (extChartAt (𝓡∂ 2) p).symm (range (𝓡∂ 2)) (c.ambient x) := by
    have h := contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓡∂ 2) (n := ∞) p
    rwa [hchart p hc] at h
  have hcomp := hrep.comp x
    (((c.smooth x hc).mono (show B ⊆ c.ambient.source from inter_subset_right)).contMDiffWithinAt)
    hmaps
  have heq (y : E2) (hy : y ∈ B) : properSourceTotalization d p₀ y =
      ((extChartAt (𝓡∂ 2) p).symm ∘ c.ambient) y := by
    let q : PuncturedSource d := ⟨y,hy.1⟩
    have hq : q ∈ (extChartAt (𝓡∂ 2) p).source := by
      rw [extChartAt_source]
      exact hy.2
    change properSourceTotalization d p₀ (q : E2) =
      (extChartAt (𝓡∂ 2) p).symm (c.ambient (q : E2))
    rw [← hchart q hy.2,(extChartAt (𝓡∂ 2) p).left_inv hq,properSourceTotalization_coe]
  have hF : ContMDiffWithinAt 𝓘(ℝ,E2) (𝓡∂ 2) ∞ (properSourceTotalization d p₀) B x :=
    hcomp.congr heq (heq x ⟨hx,hc⟩)
  exact (contMDiffWithinAt_inter (c.ambient.open_source.mem_nhds hc)).mp hF

end PinnedOriginalTot

section PinnedOriginalGeo
set_option backward.isDefEq.respectTransparency false

-- Original owner: SourceDiskPolarGeometry; literal declaration sourceDiskPolar.
def sourceDiskPolar (p : ℝ × ℝ) : E2 := p.1 • circlePoint (Circle.exp p.2)

-- Original owner: SourceDiskPolarGeometry; literal declaration sourceDiskPolarDerivative.
def sourceDiskPolarDerivative (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (circlePoint (Circle.exp p.2)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (p.1 • sourceAngularVelocity p.2)

-- Original owner: SourceDiskPolarGeometry; literal declaration sourceDiskPolar_norm.
theorem sourceDiskPolar_norm (p : ℝ × ℝ) : ‖sourceDiskPolar p‖ = |p.1| := by
  simp only [sourceDiskPolar, norm_smul, circlePoint_norm, mul_one, Real.norm_eq_abs]

-- Original owner: SourceDiskPolarGeometry; literal declaration sourceDiskPolar_hasFDerivAt.
theorem sourceDiskPolar_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt sourceDiskPolar (sourceDiskPolarDerivative p) p := by
  have hc := (circlePoint_exp_hasDerivAt p.2).hasFDerivAt.comp p
    (hasFDerivAt_snd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p)
  have h : HasFDerivAt sourceDiskPolar
      (p.1 • (ContinuousLinearMap.toSpanSingleton ℝ (sourceAngularVelocity p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (circlePoint (Circle.exp p.2))) p :=
    hasFDerivAt_fst.smul hc
  have he : p.1 • (ContinuousLinearMap.toSpanSingleton ℝ (sourceAngularVelocity p.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (circlePoint (Circle.exp p.2)) =
      sourceDiskPolarDerivative p := by
    apply ContinuousLinearMap.ext
    intro v
    change p.1 • (v.2 • sourceAngularVelocity p.2) + v.1 • circlePoint (Circle.exp p.2) =
      v.1 • circlePoint (Circle.exp p.2) + v.2 • (p.1 • sourceAngularVelocity p.2)
    simp only [smul_smul, mul_comm, add_comm]
  rwa [he] at h

-- Original owner: SourceDiskPolarGeometry; literal declaration sourceDiskPolar_eq_complexPolar.
theorem sourceDiskPolar_eq_complexPolar (p : ℝ × ℝ) :
    sourceDiskPolar p = Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm p) := by
  change p.1 • Complex.orthonormalBasisOneI.repr (Circle.exp p.2 : ℂ) = _
  rw [← map_smul]
  apply congrArg Complex.orthonormalBasisOneI.repr
  rw [Complex.polarCoord_symm_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I]
  rfl

-- Original owner: SourceAnnulusPolarIntegral; literal declaration sourceRoundAnnulus.
def sourceRoundAnnulus (c : E2) (a b : ℝ) : Set E2 := Metric.closedBall c b \ Metric.ball c a

-- Original owner: SourceAnnulusPolarIntegral; literal declaration sourceAnnulusPolar.
def sourceAnnulusPolar (c : E2) (p : ℝ × ℝ) : E2 := c + sourceDiskPolar p

-- Original owner: SourceAnnulusPolarIntegral; literal declaration polar_mem.
private theorem polar_mem (c : E2) (a b : ℝ) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    sourceAnnulusPolar c p ∈ sourceRoundAnnulus c a b ↔ p.1 ∈ Icc a b := by
  change (dist (c + sourceDiskPolar p) c ≤ b ∧ ¬dist (c + sourceDiskPolar p) c < a) ↔ _
  rw [dist_eq_norm,add_sub_cancel_left,sourceDiskPolar_norm,abs_of_nonneg hp]
  simp only [not_lt,mem_Icc,and_comm]

-- Original owner: SourceAnnulusPolarIntegral; literal declaration sourceAnnulusPolar_mapsTo.
theorem sourceAnnulusPolar_mapsTo (c : E2) (a b : ℝ) (ha : 0 < a) (_hab : a < b) :
    MapsTo (sourceAnnulusPolar c) (Icc a b ×ˢ Icc (-Real.pi) Real.pi) (sourceRoundAnnulus c a b) := by
  intro p hp
  exact (polar_mem c a b p (ha.le.trans hp.1.1)).mpr hp.1

-- Original owner: RealCovectorAnnulusRectangleStokes; literal declaration sourceAnnulusPolarRectangle.
def sourceAnnulusPolarRectangle (a b : ℝ) : Set (ℝ × ℝ) :=
  Icc a b ×ˢ Icc (-Real.pi) Real.pi

-- Original owner: RealCovectorAnnulusRectangleStokes; literal declaration sourceAnnulusPolarRectangle_uniqueDiffOn.
theorem sourceAnnulusPolarRectangle_uniqueDiffOn (a b : ℝ) (hab : a < b) :
    UniqueDiffOn ℝ (sourceAnnulusPolarRectangle a b) :=
  (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc (neg_lt_self Real.pi_pos))

-- Original owner: SourceAnnulusDifferential; literal declaration sourceAnnulusPolar_hasFDerivAt.
theorem sourceAnnulusPolar_hasFDerivAt (c : E2) (p : ℝ × ℝ) :
    HasFDerivAt (sourceAnnulusPolar c) (sourceDiskPolarDerivative p) p := by
  have h := (sourceDiskPolar_hasFDerivAt p).const_add c
  change HasFDerivAt (fun q => c + sourceDiskPolar q) (sourceDiskPolarDerivative p) p at h
  exact h

-- Original owner: SourceAnnulusDifferential; literal declaration sourceDiskPolarDerivative_surjective.
theorem sourceDiskPolarDerivative_surjective (p : ℝ × ℝ) (hp : p.1 ≠ 0) :
    Surjective (sourceDiskPolarDerivative p) := by
  let e : (ℝ × ℝ) ≃L[ℝ] E2 := Complex.equivRealProdCLM.symm.trans
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have he : sourceDiskPolar = fun q => e (polarCoord.symm q) := by
    funext q
    rw [sourceDiskPolar_eq_complexPolar]
    rfl
  have h := e.hasFDerivAt.comp p (hasFDerivAt_polarCoord_symm p)
  change HasFDerivAt (fun q => e (polarCoord.symm q))
    (e.toContinuousLinearMap.comp (fderivPolarCoordSymm p)) p at h
  rw [← he] at h
  have hd := (sourceDiskPolar_hasFDerivAt p).unique h
  have hn : (fderivPolarCoordSymm p).toLinearMap.det ≠ 0 := by
    simpa only [ContinuousLinearMap.det, det_fderivPolarCoordSymm] using hp
  let eD := LinearMap.equivOfDetNeZero (fderivPolarCoordSymm p).toLinearMap hn
  have hs : Surjective (fderivPolarCoordSymm p) := by
    intro q
    obtain ⟨x,hx⟩ := eD.surjective q
    exact ⟨x,hx⟩
  rw [hd]
  exact e.surjective.comp hs

-- Original owner: SourceAnnulusDifferential; literal declaration sourceAnnulusPolar_image.
theorem sourceAnnulusPolar_image (c : E2) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    sourceAnnulusPolar c '' sourceAnnulusPolarRectangle a b = sourceRoundAnnulus c a b := by
  apply Subset.antisymm
  · exact (sourceAnnulusPolar_mapsTo c a b ha hab).image_subset
  · intro q hq
    let z : ℂ := Complex.orthonormalBasisOneI.repr.symm (q-c)
    have hz : ‖z‖ = ‖q-c‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map (q-c)
    have hq' : ‖q-c‖ ≤ b ∧ a ≤ ‖q-c‖ := by
      simpa only [sourceRoundAnnulus, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        not_lt, dist_eq_norm] using hq
    refine ⟨(‖z‖,Complex.arg z), ?_, ?_⟩
    · exact ⟨by
        change a ≤ ‖z‖ ∧ ‖z‖ ≤ b
        simpa only [hz] using And.intro hq'.2 hq'.1,
        (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
    · change c + ‖z‖ • Complex.orthonormalBasisOneI.repr (Circle.exp (Complex.arg z) : ℂ) = q
      rw [← map_smul]
      change c + Complex.orthonormalBasisOneI.repr
        ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) = q
      rw [Complex.norm_mul_exp_arg_mul_I]
      change c + Complex.orthonormalBasisOneI.repr
        (Complex.orthonormalBasisOneI.repr.symm (q-c)) = q
      rw [LinearIsometryEquiv.apply_symm_apply]
      abel

-- Original owner: SourceAnnulusDifferential; literal declaration sourceRoundAnnulus_uniqueDiffOn.
theorem sourceRoundAnnulus_uniqueDiffOn (c : E2) (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    UniqueDiffOn ℝ (sourceRoundAnnulus c a b) := by
  rw [← sourceAnnulusPolar_image c a b ha hab]
  exact (sourceAnnulusPolarRectangle_uniqueDiffOn a b hab).image
    (fun p _ => (sourceAnnulusPolar_hasFDerivAt c p).hasFDerivWithinAt)
    (fun p hp => (sourceDiskPolarDerivative_surjective p
      (ne_of_gt (ha.trans_le hp.1.1))).denseRange)

-- Original owner: SourcePunctureCutoff; literal declaration sourcePunctureCutoff_exists.
theorem sourcePunctureCutoff_exists (c : E2) (a : ℝ) (ha : 0 < a) (hm : ‖c‖ + a < 1) :
    ∃ β : ContDiffBump c, a < β.rIn ∧ ‖c‖ + β.rOut < 1 := by
  let β : ContDiffBump c := {
    rIn := (3*a + (1-‖c‖))/4
    rOut := (a + (1-‖c‖))/2
    rIn_pos := by linarith
    rIn_lt_rOut := by linarith }
  exact ⟨β, by dsimp [β]; linarith, by dsimp [β]; linarith⟩

-- Original owner: SourceDiskPolarDifferential; literal declaration sourceClosedD2_uniqueDiffOn.
theorem sourceClosedD2_uniqueDiffOn : UniqueDiffOn ℝ closedD2 := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : E2) 1)
  refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact Metric.closedBall_mem_nhds (0 : E2) zero_lt_one

-- Original owner: SourcePunctureZeroExtension; literal declaration sourcePunctureCollar_subset.
theorem sourcePunctureCollar_subset (c : E2) (a b : ℝ) (hm : ‖c‖ + b < 1) :
    sourceRoundAnnulus c a b ⊆ puncturedDomain c a := by
  intro q hq
  have ht : ‖q‖ ≤ dist q c + ‖c‖ := by
    simpa only [dist_zero_right] using dist_triangle q c (0 : E2)
  have hd : dist q c ≤ b := hq.1
  refine ⟨?_,hq.2⟩
  apply mem_closedBall_zero_iff.mpr
  linarith

-- Original owner: SourcePunctureZeroExtension; literal declaration sourcePuncturedDomain_uniqueDiffOn.
theorem sourcePuncturedDomain_uniqueDiffOn (c : E2) (a : ℝ) (ha : 0 < a)
    (hm : ‖c‖ + a < 1) : UniqueDiffOn ℝ (puncturedDomain c a) := by
  obtain ⟨β,hβa,hβm⟩ := sourcePunctureCutoff_exists c a ha hm
  have hb : a < β.rOut := hβa.trans β.rIn_lt_rOut
  intro q hq
  by_cases hqb : dist q c ≤ β.rOut
  · exact ((sourceRoundAnnulus_uniqueDiffOn c a β.rOut ha hb) q ⟨hqb,hq.2⟩).mono
      (sourcePunctureCollar_subset c a β.rOut hβm)
  · have hqa : a < dist q c := hb.trans (lt_of_not_ge hqb)
    have hn : {x : E2 | a < dist x c} ∈ 𝓝 q :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hqa
    apply ((sourceClosedD2_uniqueDiffOn q hq.1).inter hn).mono
    intro x hx
    have hxa : a < dist x c := hx.2
    refine ⟨hx.1,?_⟩
    change ¬dist x c < a
    exact not_lt.mpr hxa.le

-- Original owner: SourcePuncturedDomainInterior; literal declaration properSourceCarrier_uniqueDiffOn.
theorem properSourceCarrier_uniqueDiffOn (d : ImmersedDisk K) : UniqueDiffOn ℝ (PuncturedSource d) :=
  sourcePuncturedDomain_uniqueDiffOn (punctureGeometry d).center (punctureGeometry d).radius
    (punctureGeometry d).radius_pos (punctureGeometry d).margin

-- Audit all original declaration axioms in this same source epoch.

end PinnedOriginalGeo

section PinnedOriginalWithin
set_option backward.isDefEq.respectTransparency false

-- Original owner: ProperSourceWithinDerivative; literal declaration properSourceInclusionEquiv.
def properSourceInclusionEquiv (d : ImmersedDisk K) (p : PuncturedSource d) :
    TangentSpace (𝓡∂ 2) p ≃L[ℝ] E2 :=
  (LinearEquiv.ofBijective (properSourceInclusionDifferential d p).toLinearMap
    ⟨properSourceInclusionDifferential_injective d p,properSourceInclusionDifferential_surjective d p⟩).toContinuousLinearEquiv

-- Original owner: ProperSourceWithinDerivative; literal declaration properSourceWithinTangent.
def properSourceWithinTangent (d : ImmersedDisk K) (p₀ : PuncturedSource d) (x : E2) :
    E2 →L[ℝ] TangentSpace (𝓡∂ 2) (properSourceTotalization d p₀ x) :=
  (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) (properSourceTotalization d p₀) (PuncturedSource d) x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

-- Original owner: ProperSourceWithinDerivative; literal declaration properSourceWithinTangent_inclusion.
theorem properSourceWithinTangent_inclusion (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (x v : E2) (hx : x ∈ PuncturedSource d) :
    properSourceInclusionDifferential d (properSourceTotalization d p₀ x)
      (properSourceWithinTangent d p₀ x v) = v := by
  let τ := properSourceTotalization d p₀
  have hτ := (properSourceTotalization_contMDiffOn d p₀ x hx).mdifferentiableWithinAt (by simp)
  have hu := (properSourceCarrier_uniqueDiffOn d x hx).uniqueMDiffWithinAt
  have hi := (puncturedSource_inclusion_smooth d (τ x)).mdifferentiableAt (by simp)
  have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))
    (mvfderiv_comp_mfderivWithin x hi hτ hu)
  rw [mvfderivWithin_eq_fderivWithin] at hc
  have he (y : E2) (hy : y ∈ PuncturedSource d) :
      ((Subtype.val : PuncturedSource d → E2) ∘ τ) y = id y := by
    change ((properSourceTotalization d p₀ (⟨y,hy⟩ : PuncturedSource d) : PuncturedSource d) : E2) = y
    rw [properSourceTotalization_coe]
  have hd : fderivWithin ℝ ((Subtype.val : PuncturedSource d → E2) ∘ τ) (PuncturedSource d) x =
      ContinuousLinearMap.id ℝ E2 := by
    rw [fderivWithin_congr he (he x hx),fderivWithin_id (properSourceCarrier_uniqueDiffOn d x hx)]
  rw [hd] at hc
  change v = properSourceInclusionDifferential d (properSourceTotalization d p₀ x)
    (properSourceWithinTangent d p₀ x v) at hc
  exact hc.symm

-- Original owner: ProperSourceWithinDerivative; literal declaration properSourceWithinTangent_eq_inverse.
theorem properSourceWithinTangent_eq_inverse (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (x : E2) (hx : x ∈ PuncturedSource d) :
    properSourceWithinTangent d p₀ x =
      (properSourceInclusionEquiv d (properSourceTotalization d p₀ x)).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  apply (properSourceInclusionEquiv d (properSourceTotalization d p₀ x)).injective
  change properSourceInclusionDifferential d (properSourceTotalization d p₀ x)
    (properSourceWithinTangent d p₀ x v) = _
  rw [properSourceWithinTangent_inclusion d p₀ x v hx]
  change v = (properSourceInclusionEquiv d (properSourceTotalization d p₀ x))
    ((properSourceInclusionEquiv d (properSourceTotalization d p₀ x)).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply]

-- Audit all original declaration axioms in this same source epoch.

end PinnedOriginalWithin

section PinnedOriginalCovectors
set_option backward.isDefEq.respectTransparency false
section LiteralAmbientWithinDerivative
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

-- Original owner: RealCovectorExteriorDerivativeWithin; literal declaration realCovectorExteriorDerivativeWithin.
def realCovectorExteriorDerivativeWithin
    (a : V → V →L[ℝ] ℝ) (s : Set V) (x : V) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderivWithin ℝ a s x))

-- Original owner: RealCovectorExteriorDerivativeWithin; literal declaration realCovectorExteriorDerivativeWithin_apply.
theorem realCovectorExteriorDerivativeWithin_apply
    (a : V → V →L[ℝ] ℝ) (s : Set V) (x : V) (v : Fin 2 → V) :
    realCovectorExteriorDerivativeWithin a s x v =
      fderivWithin ℝ a s x (v 0) (v 1) - fderivWithin ℝ a s x (v 1) (v 0) := by
  simp only [realCovectorExteriorDerivativeWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, pow_zero, pow_one,
    one_smul, neg_smul, zero_add, add_zero]
  rfl

-- Original owner: RealCovectorExteriorDerivativeWithinRegularity; literal declaration realCovectorExteriorDerivativeWithin_smoothWithinAt.
theorem realCovectorExteriorDerivativeWithin_smoothWithinAt
    (a : V → V →L[ℝ] ℝ) (s : Set V) (x : V)
    (ha : ContDiffWithinAt ℝ ∞ a s x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    ContDiffWithinAt ℝ ∞ (realCovectorExteriorDerivativeWithin a s) s x := by
  have hD := ha.fderivWithin_right hs (m := ∞) (by simp) hx
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hP := (contDiffWithinAt_const (c := L)).clm_comp hD
  have h := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ).contDiff.contDiffAt.comp_contDiffWithinAt x hP
  change ContDiffWithinAt ℝ ∞ (fun w => ContinuousAlternatingMap.alternatizeUncurryFin
    (L.comp (fderivWithin ℝ a s w))) s x
  simpa only [ContinuousAlternatingMap.alternatizeUncurryFin, Function.comp_def] using h

-- Original owner: RealCovectorWithinLaws; literal declaration realCovectorExteriorDerivativeWithin_zero_germ.
theorem realCovectorExteriorDerivativeWithin_zero_germ
    (A : V → V →L[ℝ] ℝ) (S : Set V) (q : V) (h : A =ᶠ[𝓝 q] (fun _ => 0)) :
    realCovectorExteriorDerivativeWithin A S q = 0 := by
  have hd : fderivWithin ℝ A S q = 0 := by
    rw [h.fderivWithin_eq_of_nhds]
    exact fderivWithin_const_apply 0
  apply ContinuousAlternatingMap.ext
  intro v
  change realCovectorExteriorDerivativeWithin A S q v = 0
  simp only [realCovectorExteriorDerivativeWithin_apply,hd,
    zero_apply,sub_self]

-- Original owner: RealCovectorWithinLaws; literal declaration realCovectorExteriorDerivativeWithin_add.
theorem realCovectorExteriorDerivativeWithin_add
    (A B : V → V →L[ℝ] ℝ) (S : Set V) (q : V)
    (hS : UniqueDiffWithinAt ℝ S q) (hA : DifferentiableWithinAt ℝ A S q)
    (hB : DifferentiableWithinAt ℝ B S q) :
    realCovectorExteriorDerivativeWithin (A+B) S q =
      realCovectorExteriorDerivativeWithin A S q + realCovectorExteriorDerivativeWithin B S q := by
  apply ContinuousAlternatingMap.ext
  intro v
  change realCovectorExteriorDerivativeWithin (A+B) S q v =
    realCovectorExteriorDerivativeWithin A S q v + realCovectorExteriorDerivativeWithin B S q v
  simp only [realCovectorExteriorDerivativeWithin_apply,fderivWithin_add hS hA hB,
    add_apply]
  ring
end LiteralAmbientWithinDerivative

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceIntrinsicWithinTangent.
private def properSourceIntrinsicWithinTangent (d : ImmersedDisk K) (φ : E2 → PuncturedSource d)
    (S : Set E2) (x : E2) : E2 →L[ℝ] TangentSpace (𝓡∂ 2) (φ x) :=
  (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) φ S x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceIntrinsicWithinCovector.
private def properSourceIntrinsicWithinCovector (d : ImmersedDisk K)
    (A : ∀ q : PuncturedSource d, TangentSpace (𝓡∂ 2) q →L[ℝ] ℝ)
    (φ : E2 → PuncturedSource d) (S : Set E2) (x : E2) : E2 →L[ℝ] ℝ :=
  (A (φ x)).comp (properSourceIntrinsicWithinTangent d φ S x)

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceIntrinsicWithinCovector_smoothWithinAt.
private theorem properSourceIntrinsicWithinCovector_smoothWithinAt (d : ImmersedDisk K)
    (A : ∀ q : PuncturedSource d, TangentSpace (𝓡∂ 2) q →L[ℝ] ℝ)
    (hA : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun q => (⟨q,A q⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))))
    (φ : E2 → PuncturedSource d) (S : Set E2) (x : E2)
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S)
    (hφ : ContMDiffWithinAt 𝓘(ℝ,E2) (𝓡∂ 2) ∞ φ S x) :
    ContDiffWithinAt ℝ ∞ (properSourceIntrinsicWithinCovector d A φ S) S x := by
  have hAC := (contMDiffAt_hom_bundle _ |>.mp (hA (φ x))).2
  have hD := hφ.mfderivWithin_const (m := ∞) (by simp) hx hS.uniqueMDiffOn
  have hP := (hAC.comp_contMDiffWithinAt x hφ).clm_comp hD
  apply ContMDiffWithinAt.contDiffWithinAt
  apply hP.congr_of_eventuallyEq_of_mem _ hx
  let e := trivializationAt E2 (TangentSpace (𝓡∂ 2)) (φ x)
  filter_upwards [hφ.continuousWithinAt.preimage_mem_nhdsWithin
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (φ x)))] with p hp
  apply ContinuousLinearMap.ext
  intro X
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply,Function.comp_apply]
  change A (φ p) (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) φ S p
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm X)) =
    (Bundle.Trivial.trivialization (PuncturedSource d) ℝ).continuousLinearMapAt ℝ (φ p)
      (A (φ p) (e.symmL ℝ (φ p) (e.continuousLinearMapAt ℝ (φ p)
        (mfderivWithin 𝓘(ℝ,E2) (𝓡∂ 2) φ S p
          ((trivializationAt E2 (TangentSpace 𝓘(ℝ,E2)) x).symmL ℝ p X)))))
  rw [Bundle.Trivial.continuousLinearMapAt_trivialization,
    e.symmL_continuousLinearMapAt hp,TangentBundle.symmL_model_space]
  rfl

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceCovectorInclusionCoordinate.
def properSourceCovectorInclusionCoordinate (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
    (x : E2) : E2 →L[ℝ] ℝ :=
  (A (properSourceTotalization d p₀ x)).comp
    (properSourceInclusionEquiv d (properSourceTotalization d p₀ x)).symm.toContinuousLinearMap

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceCovectorInclusionCoordinate_value.
theorem properSourceCovectorInclusionCoordinate_value : ∀ (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ) (p : PuncturedSource d),
    properSourceCovectorInclusionCoordinate d p₀ A p =
      (A p).comp (properSourceInclusionEquiv d p).symm.toContinuousLinearMap := by
  intro d p₀ A p
  unfold properSourceCovectorInclusionCoordinate
  rw [properSourceTotalization_coe]

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceCovectorInclusionCoordinate_smooth.
theorem properSourceCovectorInclusionCoordinate_smooth : ∀ (d : ImmersedDisk K) (p₀ : PuncturedSource d)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ),
    ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) →
    ContDiffOn ℝ ∞ (properSourceCovectorInclusionCoordinate d p₀ A) (PuncturedSource d) := by
  intro d p₀ A hA
  let φ := properSourceTotalization d p₀
  let B := properSourceIntrinsicWithinCovector d A φ (PuncturedSource d)
  have he : Set.EqOn (properSourceCovectorInclusionCoordinate d p₀ A) B (PuncturedSource d) := by
    intro x hx
    change (A (properSourceTotalization d p₀ x)).comp
      (properSourceInclusionEquiv d (properSourceTotalization d p₀ x)).symm.toContinuousLinearMap =
      (A (properSourceTotalization d p₀ x)).comp (properSourceWithinTangent d p₀ x)
    rw [properSourceWithinTangent_eq_inverse d p₀ x hx]
  intro x hx
  have hB := properSourceIntrinsicWithinCovector_smoothWithinAt d A hA φ (PuncturedSource d) x
    (properSourceCarrier_uniqueDiffOn d) hx (properSourceTotalization_contMDiffOn d p₀ x hx)
  exact hB.congr he (he hx)

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceCovectorInclusionCoordinate_seed_eq.
theorem properSourceCovectorInclusionCoordinate_seed_eq : ∀ (d : ImmersedDisk K) (p₀ p₁ : PuncturedSource d)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ),
    Set.EqOn (properSourceCovectorInclusionCoordinate d p₀ A)
      (properSourceCovectorInclusionCoordinate d p₁ A) (PuncturedSource d) := by
  intro d p₀ p₁ A x hx
  let p : PuncturedSource d := ⟨x,hx⟩
  change properSourceCovectorInclusionCoordinate d p₀ A p = properSourceCovectorInclusionCoordinate d p₁ A p
  rw [properSourceCovectorInclusionCoordinate_value,properSourceCovectorInclusionCoordinate_value]

-- Original owner: ProperSourceIntrinsicCovector; literal declaration properSourceCovectorInclusionCoordinate_derivative_seed_eq.
theorem properSourceCovectorInclusionCoordinate_derivative_seed_eq : ∀ (d : ImmersedDisk K) (p₀ p₁ p : PuncturedSource d)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ),
    realCovectorExteriorDerivativeWithin (properSourceCovectorInclusionCoordinate d p₀ A) (PuncturedSource d) p =
      realCovectorExteriorDerivativeWithin (properSourceCovectorInclusionCoordinate d p₁ A) (PuncturedSource d) p := by
  intro d p₀ p₁ p A
  have he := properSourceCovectorInclusionCoordinate_seed_eq d p₀ p₁ A
  unfold realCovectorExteriorDerivativeWithin
  rw [fderivWithin_congr he (he p.property)]

-- Original owner: ProperSourceIntrinsicStokes; literal declaration properSourceIntrinsicExteriorDerivative.
def properSourceIntrinsicExteriorDerivative (d : ImmersedDisk K)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ) : ProperSourceTwoForm d :=
  fun p => (realCovectorExteriorDerivativeWithin
    (properSourceCovectorInclusionCoordinate d (outerSourceCircle d 1) A) (PuncturedSource d) p).compContinuousLinearMap
      (properSourceInclusionEquiv d p).toContinuousLinearMap

-- Original owner: ProperSourceIntrinsicStokes; literal declaration properSourceIntrinsicExteriorDerivative_inclusion.
theorem properSourceIntrinsicExteriorDerivative_inclusion : ∀ (d : ImmersedDisk K)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ) (p₀ p : PuncturedSource d),
    (properSourceIntrinsicExteriorDerivative d A p).compContinuousLinearMap
      (properSourceInclusionEquiv d p).symm.toContinuousLinearMap =
    realCovectorExteriorDerivativeWithin (properSourceCovectorInclusionCoordinate d p₀ A) (PuncturedSource d) p := by
  intro d A p₀ p
  have he := properSourceCovectorInclusionCoordinate_derivative_seed_eq d (outerSourceCircle d 1) p₀ p A
  apply ContinuousAlternatingMap.ext
  intro v
  change realCovectorExteriorDerivativeWithin
    (properSourceCovectorInclusionCoordinate d (outerSourceCircle d 1) A) (PuncturedSource d) p
      (fun i => (properSourceInclusionEquiv d p) ((properSourceInclusionEquiv d p).symm (v i))) = _
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using congrArg (fun L => L v) he

-- Original owner: ProperSourceIntrinsicCoefficient; literal declaration properSourceFormRatio_inclusion_coefficient.
theorem properSourceFormRatio_inclusion_coefficient (d : ImmersedDisk K) (p : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) p) [⋀^Fin 2]→L[ℝ] ℝ) :
    properSourceFormRatio d p α =
      (α.compContinuousLinearMap (properSourceInclusionEquiv d p).symm.toContinuousLinearMap)
        ![basis2 0,basis2 1] := by
  let v : Fin 2 → TangentSpace (𝓡∂ 2) p := fun i => (properSourceInclusionEquiv d p).symm (basis2 i)
  have hv : properSourceReferenceArea d p v = 1 := by
    change physicalSourceArea (fun i => (properSourceInclusionEquiv d p)
      ((properSourceInclusionEquiv d p).symm (basis2 i))) = 1
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [physicalSourceArea_apply]
    norm_num [basis2]
  have h := properSourceFormRatio_any_frame d p α v (by rw [hv]; exact one_ne_zero)
  rw [hv,div_one] at h
  rw [← h]
  change α v = α (fun i => (properSourceInclusionEquiv d p).symm (![basis2 0,basis2 1] i))
  congr 1
  funext i
  fin_cases i <;> rfl

-- Audit all original declaration axioms in this same source epoch.

end PinnedOriginalCovectors

section PinnedOriginalScalarStokes
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

-- Original declaration: SourceDiskPolarDifferential.sourceDiskPolarRectangle
private def sourceDiskPolarRectangle : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi

-- Original declaration: SourceDiskPolarCovector.sourceDiskPolarCovector
private def sourceDiskPolarCovector (A : E2 → E2 →L[ℝ] ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (A (sourceDiskPolar p)).comp (sourceDiskPolarDerivative p)

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_mem_closedD2
private theorem sourceDiskPolar_mem_closedD2 (p : ℝ × ℝ) (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    sourceDiskPolar p ∈ closedD2 := by
  change ‖sourceDiskPolar p - 0‖ ≤ 1
  rw [sub_zero, sourceDiskPolar_norm, abs_of_nonneg hp.1]
  exact hp.2

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_fderiv
private theorem sourceDiskPolar_fderiv (p : ℝ × ℝ) :
    fderiv ℝ sourceDiskPolar p = sourceDiskPolarDerivative p :=
  (sourceDiskPolar_hasFDerivAt p).fderiv

-- Original declaration: SourceDiskPolarGeometry.sourceCircle_angular_smooth
private theorem sourceCircle_angular_smooth :
    ContDiff ℝ ∞ (fun θ : ℝ => circlePoint (Circle.exp θ)) := by
  have heq : (fun θ : ℝ => circlePoint (Circle.exp θ)) =
      fun θ => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
        (![Real.cos θ, Real.sin θ] : Fin 2 → ℝ) := by
    funext θ
    exact circlePoint_exp_coordinates θ
  rw [heq]
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ Real.cos
    exact Real.contDiff_cos
  · change ContDiff ℝ ∞ Real.sin
    exact Real.contDiff_sin

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_smooth
private theorem sourceDiskPolar_smooth : ContDiff ℝ ∞ sourceDiskPolar :=
  contDiff_fst.smul (sourceCircle_angular_smooth.comp contDiff_snd)

-- Original declaration: SourceDiskPolarDifferential.sourceDiskPolarRectangle_uniqueDiffOn
private theorem sourceDiskPolarRectangle_uniqueDiffOn : UniqueDiffOn ℝ sourceDiskPolarRectangle :=
  (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)).prod
    (uniqueDiffOn_Icc (neg_lt_self Real.pi_pos))

-- Original declaration: RealCovectorExteriorDerivativeRegularity.realCovectorExteriorDerivativeWithin_eq_extDerivWithin
section ScalarStokesContext8
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem realCovectorExteriorDerivativeWithin_eq_extDerivWithin
    (a : V → V →L[ℝ] ℝ) (s : Set V) (x : V)
    (ha : DifferentiableWithinAt ℝ a s x) (hs : UniqueDiffWithinAt ℝ s x) :
    realCovectorExteriorDerivativeWithin a s x =
      extDerivWithin (fun w => ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a w)) s x := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hd := L.hasFDerivAt.comp_hasFDerivWithinAt x ha.hasFDerivWithinAt
  change HasFDerivWithinAt
    (fun w => ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a w))
    (L.comp (fderivWithin ℝ a s x)) s x at hd
  rw [extDerivWithin, hd.fderivWithin hs]
  rfl
end ScalarStokesContext8

-- Original declaration: RealCovectorWithinPullback.realCovectorExteriorDerivativeWithin_pullback
private theorem realCovectorExteriorDerivativeWithin_pullback
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W → W →L[ℝ] ℝ) (f : V → W) (S : Set V) (U : Set W) (x : V)
    (hA : ContDiffWithinAt ℝ ∞ A U (f x))
    (hf : ContDiffWithinAt ℝ ∞ f S x)
    (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffWithinAt ℝ U (f x))
    (hx : x ∈ S) (hxc : x ∈ closure (interior S)) (hmap : MapsTo f S U) :
    realCovectorExteriorDerivativeWithin
      (fun z => (A (f z)).comp (fderivWithin ℝ f S z)) S x =
      (realCovectorExteriorDerivativeWithin A U (f x)).compContinuousLinearMap
        (fderivWithin ℝ f S x) := by
  let B := fun z => (A (f z)).comp (fderivWithin ℝ f S z)
  have hB : ContDiffWithinAt ℝ ∞ B S x :=
    (hA.comp x hf hmap).clm_comp (hf.fderivWithin_right hS (by simp) hx)
  have hAlt : ContDiffWithinAt ℝ ∞
      (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) (A z)) U (f x) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp_contDiffWithinAt (f x) hA
  have heq : (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (B z)) =
      fun z => (ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1) (A (f z))).compContinuousLinearMap
        (fderivWithin ℝ f S z) := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  change realCovectorExteriorDerivativeWithin B S x = _
  rw [realCovectorExteriorDerivativeWithin_eq_extDerivWithin B S x
    (hB.differentiableWithinAt (by simp)) (hS x hx), heq]
  rw [extDerivWithin_pullback (hAlt.differentiableWithinAt (by simp)) hf
    (by simp) hS hxc hx hmap]
  rw [← realCovectorExteriorDerivativeWithin_eq_extDerivWithin A U (f x)
    (hA.differentiableWithinAt (by simp)) hU]

-- Original declaration: SourceDiskPolarDifferential.sourceDiskPolarRectangle_subset_closure_interior
private theorem sourceDiskPolarRectangle_subset_closure_interior :
    sourceDiskPolarRectangle ⊆ closure (interior sourceDiskPolarRectangle) := by
  rw [sourceDiskPolarRectangle, interior_prod_eq, interior_Icc, interior_Icc,
    closure_prod_eq, closure_Ioo (show (0 : ℝ) ≠ 1 by norm_num),
    closure_Ioo (ne_of_lt (neg_lt_self Real.pi_pos))]

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_radial_column
private theorem sourceDiskPolar_radial_column (p : ℝ × ℝ) :
    sourceDiskPolarDerivative p (1, 0) = circlePoint (Circle.exp p.2) := by
  simp [sourceDiskPolarDerivative]

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_angular_column
private theorem sourceDiskPolar_angular_column (p : ℝ × ℝ) :
    sourceDiskPolarDerivative p (0, 1) = p.1 • sourceAngularVelocity p.2 := by
  simp [sourceDiskPolarDerivative]

-- Original declaration: SourceDiskPolarDifferential.realTwoForm_sourcePolarFrame
private theorem realTwoForm_sourcePolarFrame (B : E2 [⋀^Fin 2]→L[ℝ] ℝ) (r θ : ℝ) :
    B ![circlePoint (Circle.exp θ), r • sourceAngularVelocity θ] =
      r * B ![basis2 0, basis2 1] := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hB := B.toAlternatingMap.eq_smul_basis_det b
  have hb : (b : Fin 2 → E2) = ![basis2 0, basis2 1] := by
    funext i
    fin_cases i <;> simp [b, basis2, EuclideanSpace.basisFun_apply]
  have hd : b.det ![circlePoint (Circle.exp θ), r • sourceAngularVelocity θ] = r := by
    change sourceFrameDet (circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ) = r
    exact source_radial_angular_det r θ
  have hh := congrArg (fun F : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ =>
    F ![circlePoint (Circle.exp θ), r • sourceAngularVelocity θ]) hB
  change B ![circlePoint (Circle.exp θ), r • sourceAngularVelocity θ] =
    B b * b.det ![circlePoint (Circle.exp θ), r • sourceAngularVelocity θ] at hh
  rw [hd, hb, mul_comm] at hh
  exact hh

-- Original declaration: SourceDiskPolarCovector.sourceDiskPolarCovector_smooth_derivative
private theorem sourceDiskPolarCovector_smooth_derivative
    (A : E2 → E2 →L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A closedD2) :
    ContDiffOn ℝ ∞ (sourceDiskPolarCovector A) sourceDiskPolarRectangle ∧
    ∀ p ∈ sourceDiskPolarRectangle,
      realCovectorExteriorDerivativeWithin (sourceDiskPolarCovector A) sourceDiskPolarRectangle p
        ![(1, 0), (0, 1)] =
      p.1 * realCovectorExteriorDerivativeWithin A closedD2 (sourceDiskPolar p) ![basis2 0, basis2 1] := by
  have hmap : MapsTo sourceDiskPolar sourceDiskPolarRectangle closedD2 :=
    fun p hp => sourceDiskPolar_mem_closedD2 p hp.1
  have hDP : ContDiff ℝ ∞ sourceDiskPolarDerivative := by
    have he : sourceDiskPolarDerivative = fderiv ℝ sourceDiskPolar :=
      funext (fun p => (sourceDiskPolar_fderiv p).symm)
    rw [he]
    exact sourceDiskPolar_smooth.fderiv_right (by simp)
  have hB : ContDiffOn ℝ ∞ (sourceDiskPolarCovector A) sourceDiskPolarRectangle := by
    intro p hp
    exact ((hA (sourceDiskPolar p) (hmap hp)).comp p
      sourceDiskPolar_smooth.contDiffAt.contDiffWithinAt hmap).clm_comp hDP.contDiffAt.contDiffWithinAt
  refine ⟨hB, ?_⟩
  intro p hp
  let B := fun q => (A (sourceDiskPolar q)).comp
    (fderivWithin ℝ sourceDiskPolar sourceDiskPolarRectangle q)
  have heq : sourceDiskPolarCovector A =ᶠ[𝓝[sourceDiskPolarRectangle] p] B := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    dsimp only [B, sourceDiskPolarCovector]
    rw [fderivWithin_eq_fderiv (sourceDiskPolarRectangle_uniqueDiffOn q hq)
      (sourceDiskPolar_smooth.differentiable (by simp) q), sourceDiskPolar_fderiv]
  have hd : realCovectorExteriorDerivativeWithin (sourceDiskPolarCovector A) sourceDiskPolarRectangle p =
      realCovectorExteriorDerivativeWithin B sourceDiskPolarRectangle p := by
    unfold realCovectorExteriorDerivativeWithin
    rw [heq.fderivWithin_eq_of_mem hp]
  rw [hd]
  have hn := realCovectorExteriorDerivativeWithin_pullback A sourceDiskPolar sourceDiskPolarRectangle
    closedD2 p (hA _ (hmap hp)) sourceDiskPolar_smooth.contDiffAt.contDiffWithinAt
    sourceDiskPolarRectangle_uniqueDiffOn (sourceClosedD2_uniqueDiffOn _ (hmap hp)) hp
    (sourceDiskPolarRectangle_subset_closure_interior hp) hmap
  rw [hn, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    fderivWithin_eq_fderiv (sourceDiskPolarRectangle_uniqueDiffOn p hp)
      (sourceDiskPolar_smooth.differentiable (by simp) p), sourceDiskPolar_fderiv]
  have hv : (sourceDiskPolarDerivative p ∘ (![(1, 0), (0, 1)] : Fin 2 → ℝ × ℝ)) =
      ![circlePoint (Circle.exp p.2), p.1 • sourceAngularVelocity p.2] := by
    funext i
    fin_cases i
    · exact sourceDiskPolar_radial_column p
    · exact sourceDiskPolar_angular_column p
  rw [hv, realTwoForm_sourcePolarFrame]

-- Original declaration: RealCovectorPolarRectangleStokes.realCovector_sourcePolarRectangle_stokes
private theorem realCovector_sourcePolarRectangle_stokes
    (B : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B sourceDiskPolarRectangle) :
    IntegrableOn (fun p => realCovectorExteriorDerivativeWithin B sourceDiskPolarRectangle p
      ![(1, 0), (0, 1)]) sourceDiskPolarRectangle volume ∧
    (∫ p in sourceDiskPolarRectangle, realCovectorExteriorDerivativeWithin B sourceDiskPolarRectangle p
      ![(1, 0), (0, 1)]) =
      ((∫ θ in Icc (-Real.pi) Real.pi, B (1, θ) (0, 1)) -
        ∫ θ in Icc (-Real.pi) Real.pi, B (0, θ) (0, 1)) -
      ((∫ r in Icc (0 : ℝ) 1, B (r, Real.pi) (1, 0)) -
        ∫ r in Icc (0 : ℝ) 1, B (r, -Real.pi) (1, 0)) := by
  let R := sourceDiskPolarRectangle
  let f := fun p : ℝ × ℝ => B p (0, 1)
  let g := fun p : ℝ × ℝ => -B p (1, 0)
  let Lθ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  let Lr := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  let Df := fun p => Lθ.comp (fderivWithin ℝ B R p)
  let Dg := fun p => -(Lr.comp (fderivWithin ℝ B R p))
  have heq (p : ℝ × ℝ) : Df p (1, 0) + Dg p (0, 1) =
      realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)] := by
    simp only [Df, Dg, Lθ, Lr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      neg_apply, realCovectorExteriorDerivativeWithin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_eq_add_neg]
  have hC : ContinuousOn (fun p => realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)]) R := by
    exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).continuous.comp_continuousOn
      (fun p hp => (realCovectorExteriorDerivativeWithin_smoothWithinAt B R p (hB p hp)
        sourceDiskPolarRectangle_uniqueDiffOn hp).continuousWithinAt)
  have hI : IntegrableOn (fun p => realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)])
      R volume := hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfc : ContinuousOn f R := Lθ.continuous.comp_continuousOn hB.continuousOn
  have hgc : ContinuousOn g R := (Lr.continuous.comp_continuousOn hB.continuousOn).neg
  have hder (p : ℝ × ℝ) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) :
      HasFDerivAt B (fderivWithin ℝ B R p) p := by
    have hn : R ∈ 𝓝 p := by
      apply mem_interior_iff_mem_nhds.mp
      simpa only [R, sourceDiskPolarRectangle, interior_prod_eq, interior_Icc] using hp
    exact ((hB p (mem_of_mem_nhds hn)).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt hn
  have H := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g Df Dg
    (0, -Real.pi) (1, Real.pi) ⟨by norm_num, neg_le_self Real.pi_pos.le⟩
    (by simpa only [Icc_prod_eq, R, sourceDiskPolarRectangle] using hfc)
    (by simpa only [Icc_prod_eq, R, sourceDiskPolarRectangle] using hgc)
    (fun p hp => Lθ.hasFDerivAt.comp p (hder p hp))
    (fun p hp => (Lr.hasFDerivAt.comp p (hder p hp)).neg)
    (by simpa only [Icc_prod_eq, heq, R, sourceDiskPolarRectangle] using hI)
  refine ⟨hI, ?_⟩
  simp only [Icc_prod_eq, heq, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)), f, g, integral_neg] at H
  change (∫ p in R, realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)]) = _
  dsimp only [R, sourceDiskPolarRectangle] at H ⊢
  linarith [H]

-- Original declaration: SourceDiskStokes.sourceAngularVelocity_smooth
private theorem sourceAngularVelocity_smooth : ContDiff ℝ ∞ sourceAngularVelocity := by
  change ContDiff ℝ ∞ (fun θ =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
      (![-Real.sin θ, Real.cos θ] : Fin 2 → ℝ))
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun θ => -Real.sin θ)
    exact Real.contDiff_sin.neg
  · change ContDiff ℝ ∞ Real.cos
    exact Real.contDiff_cos

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_unit_radius
private theorem sourceDiskPolar_unit_radius (θ : ℝ) :
    sourceDiskPolar (1, θ) = circlePoint (Circle.exp θ) := by
  simp [sourceDiskPolar]

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_angle_seam
private theorem sourceDiskPolar_angle_seam (r : ℝ) :
    sourceDiskPolar (r, -Real.pi) = sourceDiskPolar (r, Real.pi) := by
  simp only [sourceDiskPolar, circlePoint_exp_coordinates, Real.cos_neg, Real.sin_neg,
    Real.sin_pi, neg_zero]

-- Original declaration: SourceDiskPolarGeometry.sourceDiskPolar_radial_angle_seam
private theorem sourceDiskPolar_radial_angle_seam :
    circlePoint (Circle.exp (-Real.pi)) = circlePoint (Circle.exp Real.pi) := by
  simp only [circlePoint_exp_coordinates, Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]

-- Original declaration: SourceDiskPolarIntegral.sourceDiskPolar_integral_univ
private theorem sourceDiskPolar_integral_univ (f : E2 → ℝ) :
    (∫ p in polarCoord.target, p.1 * f (sourceDiskPolar p)) = ∫ x : E2, f x := by
  have h := Complex.integral_comp_polarCoord_symm
    (fun z : ℂ => f (Complex.orthonormalBasisOneI.repr z))
  have hv := Complex.orthonormalBasisOneI.measurePreserving_repr.integral_comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f
  calc
    _ = ∫ z : ℂ, f (Complex.orthonormalBasisOneI.repr z) := by
      simpa only [sourceDiskPolar_eq_complexPolar, smul_eq_mul] using h
    _ = _ := hv

-- Original declaration: SourceDiskPolarIntegral.sourceDiskPolar_integral_closedD2
private theorem sourceDiskPolar_integral_closedD2 (f : E2 → ℝ) :
    (∫ x in closedD2, f x) =
      ∫ p : ℝ × ℝ in Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi,
        p.1 * f (sourceDiskPolar p) := by
  classical
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hS : S ⊆ polarCoord.target := by
    intro p hp
    exact ⟨hp.1.1, hp.2⟩
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioo
  have hzero : ∀ p ∈ polarCoord.target \ S,
      p.1 * closedD2.indicator f (sourceDiskPolar p) = 0 := by
    intro p hp
    have hpT : 0 < p.1 ∧ p.2 ∈ Ioo (-Real.pi) Real.pi := hp.1
    have hnot : sourceDiskPolar p ∉ closedD2 := by
      intro hD
      have hr : ‖sourceDiskPolar p‖ ≤ 1 := mem_closedBall_zero_iff.mp hD
      rw [sourceDiskPolar_norm, abs_of_pos hpT.1] at hr
      exact hp.2 ⟨⟨hpT.1, hr⟩, hpT.2⟩
    rw [indicator_of_notMem hnot, mul_zero]
  calc
    _ = ∫ p in polarCoord.target, p.1 * closedD2.indicator f (sourceDiskPolar p) := by
      have h := sourceDiskPolar_integral_univ (closedD2.indicator f)
      rw [integral_indicator (show MeasurableSet closedD2 from Metric.isClosed_closedBall.measurableSet)] at h
      exact h.symm
    _ = ∫ p in S, p.1 * closedD2.indicator f (sourceDiskPolar p) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hS hzero
    _ = ∫ p in S, p.1 * f (sourceDiskPolar p) := by
      apply setIntegral_congr_fun hSm
      intro p hp
      change p.1 * closedD2.indicator f (sourceDiskPolar p) = p.1 * f (sourceDiskPolar p)
      rw [indicator_of_mem (sourceDiskPolar_mem_closedD2 p ⟨hp.1.1.le, hp.1.2⟩)]
    _ = _ := by
      apply setIntegral_congr_set
      exact MeasureTheory.Measure.set_prod_ae_eq
        (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
        (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))

-- Original declaration: SourceDiskStokes.sourceClosedD2_covector_stokes
private theorem sourceClosedD2_covector_stokes
    (A : E2 → E2 →L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A closedD2) :
    IntegrableOn (fun p => realCovectorExteriorDerivativeWithin A closedD2 p
      ![basis2 0, basis2 1]) closedD2 volume ∧
    IntegrableOn (fun θ => A (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ))
      (Icc (-Real.pi) Real.pi) volume ∧
    (∫ p in closedD2, realCovectorExteriorDerivativeWithin A closedD2 p ![basis2 0, basis2 1]) =
      ∫ θ in Icc (-Real.pi) Real.pi,
        A (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ) := by
  let R := sourceDiskPolarRectangle
  let B := sourceDiskPolarCovector A
  have hPB := sourceDiskPolarCovector_smooth_derivative A hA
  have hR := realCovector_sourcePolarRectangle_stokes B hPB.1
  have hC : ContinuousOn (fun p => realCovectorExteriorDerivativeWithin A closedD2 p
      ![basis2 0, basis2 1]) closedD2 := by
    exact (ContinuousAlternatingMap.apply ℝ E2 ℝ ![basis2 0, basis2 1]).continuous.comp_continuousOn
      (fun p hp => (realCovectorExteriorDerivativeWithin_smoothWithinAt A closedD2 p (hA p hp)
        sourceClosedD2_uniqueDiffOn hp).continuousWithinAt)
  have htrace : ContinuousOn
      (fun θ => A (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ)) (Icc (-Real.pi) Real.pi) :=
    (hA.continuousOn.comp sourceCircle_angular_smooth.continuous.continuousOn
      (fun θ _ => circlePoint_mem_closedD2 (Circle.exp θ))).clm_apply
        sourceAngularVelocity_smooth.continuous.continuousOn
  refine ⟨hC.integrableOn_compact (isCompact_closedBall (0 : E2) 1),
    htrace.integrableOn_compact isCompact_Icc, ?_⟩
  have h1 (θ : ℝ) : B (1, θ) (0, 1) =
      A (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ) := by
    simp only [B, sourceDiskPolarCovector, ContinuousLinearMap.comp_apply,
      sourceDiskPolar_unit_radius, sourceDiskPolar_angular_column, one_smul]
  have h0 (θ : ℝ) : B (0, θ) (0, 1) = 0 := by
    simp only [B, sourceDiskPolarCovector, ContinuousLinearMap.comp_apply,
      sourceDiskPolar_angular_column, zero_smul, map_zero]
  have hs (r : ℝ) : B (r, -Real.pi) (1, 0) = B (r, Real.pi) (1, 0) := by
    simp only [B, sourceDiskPolarCovector, ContinuousLinearMap.comp_apply,
      sourceDiskPolar_radial_column, sourceDiskPolar_angle_seam, sourceDiskPolar_radial_angle_seam]
  calc
    _ = ∫ p in R, p.1 * realCovectorExteriorDerivativeWithin A closedD2 (sourceDiskPolar p)
        ![basis2 0, basis2 1] := sourceDiskPolar_integral_closedD2 _
    _ = ∫ p in R, realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)] := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      intro p hp
      exact (hPB.2 p hp).symm
    _ = _ := by
      simpa only [h1, h0, hs, integral_zero, sub_self, sub_zero] using hR.2

-- Original declaration: SourcePunctureZeroExtension.sourcePunctureOuterCovector
private def sourcePunctureOuterCovector (A : E2 → E2 →L[ℝ] ℝ) {c : E2}
    (β : ContDiffBump c) (q : E2) : E2 →L[ℝ] ℝ := (1-β q) • A q

-- Original declaration: SourcePunctureZeroExtension.sourcePunctureOuterCovector_smooth_on_filled
private theorem sourcePunctureOuterCovector_smooth_on_filled
    (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : a < β.rIn)
    (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    ContDiffOn ℝ ∞ (sourcePunctureOuterCovector A β) closedD2 := by
  intro q hq
  by_cases hb : dist q c < β.rIn
  · have hz : sourcePunctureOuterCovector A β =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [β.eventuallyEq_one_of_mem_ball hb] with x hx
      change β x = 1 at hx
      simp only [sourcePunctureOuterCovector,hx,sub_self,zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq hz).contDiffWithinAt
  · have hqa : a < dist q c := ha.trans_le (not_lt.mp hb)
    have hqS : q ∈ puncturedDomain c a := ⟨hq,not_lt.mpr hqa.le⟩
    have hn : puncturedDomain c a ∈ 𝓝[closedD2] q := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_const
          (continuous_id.dist continuous_const)).mem_nhds hqa)] with x hx hxa
      exact ⟨hx,not_lt.mpr hxa.le⟩
    exact ((contDiff_const.sub β.contDiff).contDiffAt.contDiffWithinAt).smul
      ((hA q hqS).mono_of_mem_nhdsWithin hn)

-- Original declaration: SourceAnnulusPolarCovector.sourceAnnulusPolarCovector
private def sourceAnnulusPolarCovector (A : E2 → E2 →L[ℝ] ℝ) (c : E2)
    (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (A (sourceAnnulusPolar c p)).comp (sourceDiskPolarDerivative p)

-- Original declaration: SourceAnnulusPolarIntegral.sourceAnnulusPolar_smooth
private theorem sourceAnnulusPolar_smooth (c : E2) : ContDiff ℝ ∞ (sourceAnnulusPolar c) :=
  contDiff_const.add sourceDiskPolar_smooth

-- Original declaration: RealCovectorAnnulusRectangleStokes.sourceAnnulusPolarRectangle_subset_closure_interior
private theorem sourceAnnulusPolarRectangle_subset_closure_interior (a b : ℝ) (hab : a < b) :
    sourceAnnulusPolarRectangle a b ⊆ closure (interior (sourceAnnulusPolarRectangle a b)) := by
  rw [sourceAnnulusPolarRectangle, interior_prod_eq, interior_Icc, interior_Icc,
    closure_prod_eq, closure_Ioo (ne_of_lt hab),
    closure_Ioo (ne_of_lt (neg_lt_self Real.pi_pos))]

-- Original declaration: SourceAnnulusPolarCovector.sourceAnnulusPolarCovector_smooth_derivative
private theorem sourceAnnulusPolarCovector_smooth_derivative
    (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hA : ContDiffOn ℝ ∞ A (sourceRoundAnnulus c a b)) :
    ContDiffOn ℝ ∞ (sourceAnnulusPolarCovector A c) (sourceAnnulusPolarRectangle a b) ∧
    ∀ p ∈ sourceAnnulusPolarRectangle a b,
      realCovectorExteriorDerivativeWithin (sourceAnnulusPolarCovector A c)
        (sourceAnnulusPolarRectangle a b) p ![(1,0),(0,1)] =
      p.1 * realCovectorExteriorDerivativeWithin A (sourceRoundAnnulus c a b)
        (sourceAnnulusPolar c p) ![basis2 0,basis2 1] := by
  let R := sourceAnnulusPolarRectangle a b
  let S := sourceRoundAnnulus c a b
  have hmap : MapsTo (sourceAnnulusPolar c) R S := sourceAnnulusPolar_mapsTo c a b ha hab
  have hDP : ContDiff ℝ ∞ sourceDiskPolarDerivative := by
    have he : sourceDiskPolarDerivative = fderiv ℝ sourceDiskPolar :=
      funext (fun p => (sourceDiskPolar_fderiv p).symm)
    rw [he]
    exact sourceDiskPolar_smooth.fderiv_right (by simp)
  have hB : ContDiffOn ℝ ∞ (sourceAnnulusPolarCovector A c) R := by
    intro p hp
    exact ((hA _ (hmap hp)).comp p
      (sourceAnnulusPolar_smooth c).contDiffAt.contDiffWithinAt hmap).clm_comp
      hDP.contDiffAt.contDiffWithinAt
  have hd (p : ℝ × ℝ) (hp : p ∈ R) :
      fderivWithin ℝ (sourceAnnulusPolar c) R p = sourceDiskPolarDerivative p :=
    (sourceAnnulusPolar_hasFDerivAt c p).hasFDerivWithinAt.fderivWithin
      (sourceAnnulusPolarRectangle_uniqueDiffOn a b hab p hp)
  refine ⟨hB,?_⟩
  intro p hp
  let B := fun q => (A (sourceAnnulusPolar c q)).comp
    (fderivWithin ℝ (sourceAnnulusPolar c) R q)
  have heq : sourceAnnulusPolarCovector A c =ᶠ[𝓝[R] p] B := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    dsimp only [B,sourceAnnulusPolarCovector]
    rw [hd q hq]
  have he : realCovectorExteriorDerivativeWithin (sourceAnnulusPolarCovector A c) R p =
      realCovectorExteriorDerivativeWithin B R p := by
    unfold realCovectorExteriorDerivativeWithin
    rw [heq.fderivWithin_eq_of_mem hp]
  rw [he]
  have hn := realCovectorExteriorDerivativeWithin_pullback A (sourceAnnulusPolar c) R S p
    (hA _ (hmap hp)) (sourceAnnulusPolar_smooth c).contDiffAt.contDiffWithinAt
    (sourceAnnulusPolarRectangle_uniqueDiffOn a b hab)
    (sourceRoundAnnulus_uniqueDiffOn c a b ha hab _ (hmap hp)) hp
    (sourceAnnulusPolarRectangle_subset_closure_interior a b hab hp) hmap
  rw [hn,ContinuousAlternatingMap.compContinuousLinearMap_apply,hd p hp]
  have hv : (sourceDiskPolarDerivative p ∘ (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)) =
      ![circlePoint (Circle.exp p.2),p.1 • sourceAngularVelocity p.2] := by
    funext i
    fin_cases i
    · exact sourceDiskPolar_radial_column p
    · exact sourceDiskPolar_angular_column p
  rw [hv,realTwoForm_sourcePolarFrame]

-- Original declaration: RealCovectorAnnulusRectangleStokes.realCovector_sourceAnnulusRectangle_stokes
private theorem realCovector_sourceAnnulusRectangle_stokes (a b : ℝ) (hab : a < b)
    (B : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B (sourceAnnulusPolarRectangle a b)) :
    IntegrableOn (fun p => realCovectorExteriorDerivativeWithin B (sourceAnnulusPolarRectangle a b) p
      ![(1, 0), (0, 1)]) (sourceAnnulusPolarRectangle a b) volume ∧
    (∫ p in (sourceAnnulusPolarRectangle a b), realCovectorExteriorDerivativeWithin B (sourceAnnulusPolarRectangle a b) p
      ![(1, 0), (0, 1)]) =
      ((∫ θ in Icc (-Real.pi) Real.pi, B (b, θ) (0, 1)) -
        ∫ θ in Icc (-Real.pi) Real.pi, B (a, θ) (0, 1)) -
      ((∫ r in Icc a b, B (r, Real.pi) (1, 0)) -
        ∫ r in Icc a b, B (r, -Real.pi) (1, 0)) := by
  let R := (sourceAnnulusPolarRectangle a b)
  let f := fun p : ℝ × ℝ => B p (0, 1)
  let g := fun p : ℝ × ℝ => -B p (1, 0)
  let Lθ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  let Lr := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  let Df := fun p => Lθ.comp (fderivWithin ℝ B R p)
  let Dg := fun p => -(Lr.comp (fderivWithin ℝ B R p))
  have heq (p : ℝ × ℝ) : Df p (1, 0) + Dg p (0, 1) =
      realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)] := by
    simp only [Df, Dg, Lθ, Lr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      neg_apply, realCovectorExteriorDerivativeWithin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_eq_add_neg]
  have hC : ContinuousOn (fun p => realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)]) R := by
    exact (ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ ![(1, 0), (0, 1)]).continuous.comp_continuousOn
      (fun p hp => (realCovectorExteriorDerivativeWithin_smoothWithinAt B R p (hB p hp)
        (sourceAnnulusPolarRectangle_uniqueDiffOn a b hab) hp).continuousWithinAt)
  have hI : IntegrableOn (fun p => realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)])
      R volume := hC.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hfc : ContinuousOn f R := Lθ.continuous.comp_continuousOn hB.continuousOn
  have hgc : ContinuousOn g R := (Lr.continuous.comp_continuousOn hB.continuousOn).neg
  have hder (p : ℝ × ℝ) (hp : p ∈ Ioo a b ×ˢ Ioo (-Real.pi) Real.pi) :
      HasFDerivAt B (fderivWithin ℝ B R p) p := by
    have hn : R ∈ 𝓝 p := by
      apply mem_interior_iff_mem_nhds.mp
      simpa only [R, sourceAnnulusPolarRectangle, interior_prod_eq, interior_Icc] using hp
    exact ((hB p (mem_of_mem_nhds hn)).differentiableWithinAt (by simp)).hasFDerivWithinAt.hasFDerivAt hn
  have H := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g Df Dg
    (a, -Real.pi) (b, Real.pi) ⟨hab.le, neg_le_self Real.pi_pos.le⟩
    (by simpa only [Icc_prod_eq, R, sourceAnnulusPolarRectangle] using hfc)
    (by simpa only [Icc_prod_eq, R, sourceAnnulusPolarRectangle] using hgc)
    (fun p hp => Lθ.hasFDerivAt.comp p (hder p hp))
    (fun p hp => (Lr.hasFDerivAt.comp p (hder p hp)).neg)
    (by simpa only [Icc_prod_eq, heq, R, sourceAnnulusPolarRectangle] using hI)
  refine ⟨hI, ?_⟩
  simp only [Icc_prod_eq, heq, intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume)), f, g, integral_neg] at H
  change (∫ p in R, realCovectorExteriorDerivativeWithin B R p ![(1, 0), (0, 1)]) = _
  dsimp only [R, sourceAnnulusPolarRectangle] at H ⊢
  linarith [H]

-- Original declaration: SourceAnnulusPolarIntegral.sourceRoundAnnulus_isCompact
private theorem sourceRoundAnnulus_isCompact (c : E2) (a b : ℝ) : IsCompact (sourceRoundAnnulus c a b) :=
  (isCompact_closedBall c b).inter_right Metric.isOpen_ball.isClosed_compl

-- Original declaration: SourceAnnulusPolarIntegral.portScalarPolar_mem
private theorem portScalarPolar_mem (c : E2) (a b : ℝ) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    sourceAnnulusPolar c p ∈ sourceRoundAnnulus c a b ↔ p.1 ∈ Icc a b := by
  change (dist (c + sourceDiskPolar p) c ≤ b ∧ ¬dist (c + sourceDiskPolar p) c < a) ↔ _
  rw [dist_eq_norm,add_sub_cancel_left,sourceDiskPolar_norm,abs_of_nonneg hp]
  simp only [not_lt,mem_Icc,and_comm]

-- Original declaration: SourceAnnulusPolarIntegral.sourceAnnulusPolar_integral
private theorem sourceAnnulusPolar_integral (c : E2) (a b : ℝ) (ha : 0 < a) (_hab : a < b) (f : E2 → ℝ) :
    (∫ q in sourceRoundAnnulus c a b, f q) =
      ∫ p in Icc a b ×ˢ Icc (-Real.pi) Real.pi, p.1 * f (sourceAnnulusPolar c p) := by
  classical
  let S := sourceRoundAnnulus c a b
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Ioo (-Real.pi) Real.pi
  have hSm : MeasurableSet S := (sourceRoundAnnulus_isCompact c a b).isClosed.measurableSet
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Ioo
  have hR : R ⊆ polarCoord.target := by
    intro p hp
    exact ⟨ha.trans_le hp.1.1,hp.2⟩
  have hz : ∀ p ∈ polarCoord.target \ R,
      p.1 * S.indicator f (sourceAnnulusPolar c p) = 0 := by
    intro p hp
    have hn : sourceAnnulusPolar c p ∉ S := by
      intro h
      have hr := (portScalarPolar_mem c a b p hp.1.1.le).mp h
      exact hp.2 ⟨hr,hp.1.2⟩
    rw [indicator_of_notMem hn,mul_zero]
  have ht := (measurePreserving_add_left (volume : Measure E2) c).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding (S.indicator f)
  calc
    _ = ∫ q : E2, S.indicator f q := (integral_indicator hSm).symm
    _ = ∫ q : E2, S.indicator f (c + q) := ht.symm
    _ = ∫ p in polarCoord.target, p.1 * S.indicator f (sourceAnnulusPolar c p) :=
      (sourceDiskPolar_integral_univ (fun q => S.indicator f (c + q))).symm
    _ = ∫ p in R, p.1 * S.indicator f (sourceAnnulusPolar c p) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet hR hz
    _ = ∫ p in R, p.1 * f (sourceAnnulusPolar c p) := by
      apply setIntegral_congr_fun hRm
      intro p hp
      change p.1 * (sourceRoundAnnulus c a b).indicator f (sourceAnnulusPolar c p) =
        p.1 * f (sourceAnnulusPolar c p)
      rw [indicator_of_mem ((portScalarPolar_mem c a b p (ha.le.trans hp.1.1)).mpr hp.1)]
    _ = _ := by
      apply setIntegral_congr_set
      exact MeasureTheory.Measure.set_prod_ae_eq (Filter.EventuallyEq.refl _ _)
        (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)))

-- Original declaration: SourceAnnulusPolarCovector.sourceAnnulusPolarCovector_angular
private theorem sourceAnnulusPolarCovector_angular (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (p : ℝ × ℝ) :
    sourceAnnulusPolarCovector A c p (0,1) =
      A (c+p.1 • circlePoint (Circle.exp p.2)) (p.1 • sourceAngularVelocity p.2) := by
  simp only [sourceAnnulusPolarCovector,ContinuousLinearMap.comp_apply,
    sourceDiskPolar_angular_column,sourceAnnulusPolar,sourceDiskPolar]

-- Original declaration: SourceAnnulusPolarCovector.sourceAnnulusPolarCovector_seam
private theorem sourceAnnulusPolarCovector_seam (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (r : ℝ) :
    sourceAnnulusPolarCovector A c (r,-Real.pi) (1,0) =
      sourceAnnulusPolarCovector A c (r,Real.pi) (1,0) := by
  simp only [sourceAnnulusPolarCovector,ContinuousLinearMap.comp_apply,
    sourceDiskPolar_radial_column,sourceAnnulusPolar,
    sourceDiskPolar_angle_seam,sourceDiskPolar_radial_angle_seam]

-- Original declaration: SourceAnnulusStokes.sourceRoundAnnulus_covector_stokes
private theorem sourceRoundAnnulus_covector_stokes
    (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hA : ContDiffOn ℝ ∞ A (sourceRoundAnnulus c a b)) :
    IntegrableOn (fun q => realCovectorExteriorDerivativeWithin A (sourceRoundAnnulus c a b) q
      ![basis2 0,basis2 1]) (sourceRoundAnnulus c a b) volume ∧
    (∀ r ∈ Icc a b, IntegrableOn
      (fun θ => A (c+r • circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ))
      (Icc (-Real.pi) Real.pi) volume) ∧
    (∫ q in sourceRoundAnnulus c a b,
      realCovectorExteriorDerivativeWithin A (sourceRoundAnnulus c a b) q ![basis2 0,basis2 1]) =
      (∫ θ in Icc (-Real.pi) Real.pi,
        A (c+b • circlePoint (Circle.exp θ)) (b • sourceAngularVelocity θ)) -
      (∫ θ in Icc (-Real.pi) Real.pi,
        A (c+a • circlePoint (Circle.exp θ)) (a • sourceAngularVelocity θ)) := by
  let R := sourceAnnulusPolarRectangle a b
  let S := sourceRoundAnnulus c a b
  let B := sourceAnnulusPolarCovector A c
  have hPB := sourceAnnulusPolarCovector_smooth_derivative A c a b ha hab hA
  have hR := realCovector_sourceAnnulusRectangle_stokes a b hab B hPB.1
  have hC : ContinuousOn (fun q => realCovectorExteriorDerivativeWithin A S q
      ![basis2 0,basis2 1]) S := by
    exact (ContinuousAlternatingMap.apply ℝ E2 ℝ ![basis2 0,basis2 1]).continuous.comp_continuousOn
      (fun q hq => (realCovectorExteriorDerivativeWithin_smoothWithinAt A S q (hA q hq)
        (sourceRoundAnnulus_uniqueDiffOn c a b ha hab) hq).continuousWithinAt)
  have htrace (r : ℝ) (hr : r ∈ Icc a b) : ContinuousOn
      (fun θ => A (c+r • circlePoint (Circle.exp θ)) (r • sourceAngularVelocity θ))
      (Icc (-Real.pi) Real.pi) := by
    have hp : Continuous (fun θ : ℝ => c+r • circlePoint (Circle.exp θ)) :=
      (sourceCircle_angular_smooth.const_smul r).continuous.const_add c
    have hm : MapsTo (fun θ : ℝ => c+r • circlePoint (Circle.exp θ))
        (Icc (-Real.pi) Real.pi) S := by
      intro θ hθ
      change sourceAnnulusPolar c (r,θ) ∈ sourceRoundAnnulus c a b
      exact (sourceAnnulusPolar_mapsTo c a b ha hab) (x := (r,θ)) ⟨hr,hθ⟩
    exact (hA.continuousOn.comp hp.continuousOn hm).clm_apply
      (sourceAngularVelocity_smooth.const_smul r).continuous.continuousOn
  refine ⟨hC.integrableOn_compact (sourceRoundAnnulus_isCompact c a b),
    fun r hr => (htrace r hr).integrableOn_compact isCompact_Icc,?_⟩
  calc
    _ = ∫ p in R, p.1 * realCovectorExteriorDerivativeWithin A S
        (sourceAnnulusPolar c p) ![basis2 0,basis2 1] :=
      sourceAnnulusPolar_integral c a b ha hab _
    _ = ∫ p in R, realCovectorExteriorDerivativeWithin B R p ![(1,0),(0,1)] := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      intro p hp
      exact (hPB.2 p hp).symm
    _ = _ := by
      simpa only [B,sourceAnnulusPolarCovector_angular,
        sourceAnnulusPolarCovector_seam,sub_self,sub_zero] using hR.2

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureInnerCovector
private def sourcePunctureInnerCovector (A : E2 → E2 →L[ℝ] ℝ) {c : E2}
    (β : ContDiffBump c) (q : E2) : E2 →L[ℝ] ℝ := β q • A q

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureCovector_split_smooth
private theorem sourcePunctureCovector_split_smooth (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (a : ℝ)
    (β : ContDiffBump c) (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    ContDiffOn ℝ ∞ (sourcePunctureOuterCovector A β) (puncturedDomain c a) ∧
    ContDiffOn ℝ ∞ (sourcePunctureInnerCovector A β) (puncturedDomain c a) :=
  ⟨(contDiff_const.sub β.contDiff).contDiffOn.smul hA,β.contDiff.contDiffOn.smul hA⟩

-- Original declaration: SourcePunctureCutoff.sourcePunctureCutoff_outer_zero
private theorem sourcePunctureCutoff_outer_zero (c : E2) (β : ContDiffBump c)
    (hm : ‖c‖ + β.rOut < 1) (z : Circle) : β (circlePoint z) = 0 := by
  apply β.zero_of_le_dist
  have ht : 1 ≤ dist (circlePoint z) c + ‖c‖ := by
    simpa only [dist_zero_right,circlePoint_norm] using dist_triangle (circlePoint z) c (0 : E2)
  linarith

-- Original declaration: SourcePunctureSplitDifferential.sourcePuncturedCovector_differential_integrable
private theorem sourcePuncturedCovector_differential_integrable (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (ha : 0 < a) (hm : ‖c‖+a < 1)
    (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    IntegrableOn (fun q => realCovectorExteriorDerivativeWithin A (puncturedDomain c a) q
      ![basis2 0,basis2 1]) (puncturedDomain c a) volume := by
  have hC : ContinuousOn (fun q => realCovectorExteriorDerivativeWithin A (puncturedDomain c a) q
      ![basis2 0,basis2 1]) (puncturedDomain c a) := by
    exact (ContinuousAlternatingMap.apply ℝ E2 ℝ ![basis2 0,basis2 1]).continuous.comp_continuousOn
      (fun q hq => (realCovectorExteriorDerivativeWithin_smoothWithinAt A (puncturedDomain c a) q
        (hA q hq) (sourcePuncturedDomain_uniqueDiffOn c a ha hm) hq).continuousWithinAt)
  exact hC.integrableOn_compact (puncturedDomain_isCompact c a)

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureCovector_decomposition
private theorem sourcePunctureCovector_decomposition (A : E2 → E2 →L[ℝ] ℝ) (c : E2)
    (β : ContDiffBump c) :
    sourcePunctureOuterCovector A β + sourcePunctureInnerCovector A β = A := by
  funext q
  change (1-β q) • A q + β q • A q = A q
  rw [← add_smul,sub_add_cancel,one_smul]

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureCovector_differential_split
private theorem sourcePunctureCovector_differential_split (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : 0 < a) (hm : ‖c‖+a < 1)
    (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) (q : E2) (hq : q ∈ puncturedDomain c a) :
    realCovectorExteriorDerivativeWithin A (puncturedDomain c a) q =
      realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β) (puncturedDomain c a) q +
      realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β) (puncturedDomain c a) q := by
  have h := sourcePunctureCovector_split_smooth A c a β hA
  have hd := realCovectorExteriorDerivativeWithin_add
    (sourcePunctureOuterCovector A β) (sourcePunctureInnerCovector A β) (puncturedDomain c a) q
    (sourcePuncturedDomain_uniqueDiffOn c a ha hm q hq)
    ((h.1 q hq).differentiableWithinAt (by simp))
    ((h.2 q hq).differentiableWithinAt (by simp))
  rwa [sourcePunctureCovector_decomposition] at hd

-- Original declaration: SourcePunctureCutoff.sourcePunctureCutoff_hole_one_germ
private theorem sourcePunctureCutoff_hole_one_germ (c : E2) (a : ℝ) (β : ContDiffBump c)
    (ha : a < β.rIn) (q : E2) (hq : q ∈ Metric.closedBall c a) :
    (β : E2 → ℝ) =ᶠ[𝓝 q] (fun _ => 1) :=
  β.eventuallyEq_one_of_mem_ball (lt_of_le_of_lt hq ha)

-- Original declaration: SourcePunctureZeroExtension.sourcePunctureOuterCovector_hole_zero_germ
private theorem sourcePunctureOuterCovector_hole_zero_germ
    (A : E2 → E2 →L[ℝ] ℝ) (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : a < β.rIn)
    (q : E2) (hq : q ∈ Metric.closedBall c a) :
    sourcePunctureOuterCovector A β =ᶠ[𝓝 q] (fun _ => 0) := by
  filter_upwards [sourcePunctureCutoff_hole_one_germ c a β ha q hq] with x hx
  simp only [sourcePunctureOuterCovector,hx,sub_self,zero_smul]

-- Original declaration: RealCovectorWithinLaws.realCovectorExteriorDerivativeWithin_subset
section ScalarStokesContext44
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem realCovectorExteriorDerivativeWithin_subset
    (A : V → V →L[ℝ] ℝ) (S T : Set V) (q : V) (hST : S ⊆ T)
    (hS : UniqueDiffWithinAt ℝ S q) (hA : DifferentiableWithinAt ℝ A T q) :
    realCovectorExteriorDerivativeWithin A S q = realCovectorExteriorDerivativeWithin A T q := by
  unfold realCovectorExteriorDerivativeWithin
  rw [fderivWithin_subset hST hS hA]
end ScalarStokesContext44

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureOuterCovector_differential_filled
private theorem sourcePunctureOuterCovector_differential_filled (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : 0 < a) (hm : ‖c‖+a < 1)
    (hβ : a < β.rIn) (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a))
    (q : E2) (hq : q ∈ puncturedDomain c a) :
    realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β) (puncturedDomain c a) q =
      realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β) closedD2 q :=
  realCovectorExteriorDerivativeWithin_subset (sourcePunctureOuterCovector A β)
    (puncturedDomain c a) closedD2 q (fun _ h => h.1)
    (sourcePuncturedDomain_uniqueDiffOn c a ha hm q hq)
    ((sourcePunctureOuterCovector_smooth_on_filled A c a β hβ hA q hq.1).differentiableWithinAt (by simp))

-- Original declaration: SourcePunctureSplitIntegral.sourcePunctureOuterCovector_integral_restrict
private theorem sourcePunctureOuterCovector_integral_restrict (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : 0 < a) (hβa : a < β.rIn)
    (hβm : ‖c‖+β.rOut < 1) (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    (∫ q in closedD2, realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
      closedD2 q ![basis2 0,basis2 1]) =
    (∫ q in puncturedDomain c a, realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
      (puncturedDomain c a) q ![basis2 0,basis2 1]) := by
  have hm : ‖c‖+a < 1 := by linarith [β.rIn_lt_rOut]
  have hz : ∀ q ∈ closedD2 \ puncturedDomain c a,
      realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
        closedD2 q ![basis2 0,basis2 1] = 0 := by
    intro q hq
    have hqb : q ∈ Metric.ball c a := by
      by_contra hn
      exact hq.2 ⟨hq.1,hn⟩
    rw [realCovectorExteriorDerivativeWithin_zero_germ
      (sourcePunctureOuterCovector A β) closedD2 q
      (sourcePunctureOuterCovector_hole_zero_germ A c a β hβa q
        (Metric.ball_subset_closedBall hqb))]
    rfl
  calc
    _ = ∫ q in puncturedDomain c a,
        realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
          closedD2 q ![basis2 0,basis2 1] :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        Metric.isClosed_closedBall.measurableSet (fun _ h => h.1) hz
    _ = _ := by
      apply setIntegral_congr_fun (puncturedDomain_isCompact c a).isClosed.measurableSet
      intro q hq
      exact congrArg (fun L : E2 [⋀^Fin 2]→L[ℝ] ℝ => L ![basis2 0,basis2 1])
        (sourcePunctureOuterCovector_differential_filled A c a β ha hm hβa hA q hq).symm

-- Original declaration: SourcePunctureCutoff.sourcePunctureCutoff_outside_zero_germ
private theorem sourcePunctureCutoff_outside_zero_germ (c : E2) (β : ContDiffBump c) (q : E2)
    (hq : β.rOut < dist q c) : (β : E2 → ℝ) =ᶠ[𝓝 q] (fun _ => 0) := by
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hq]
    with x hx
  exact β.zero_of_le_dist hx.le

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureInnerCovector_outside_zero_germ
private theorem sourcePunctureInnerCovector_outside_zero_germ (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (β : ContDiffBump c) (q : E2) (hq : β.rOut < dist q c) :
    sourcePunctureInnerCovector A β =ᶠ[𝓝 q] (fun _ => 0) := by
  filter_upwards [sourcePunctureCutoff_outside_zero_germ c β q hq] with x hx
  simp only [sourcePunctureInnerCovector,hx,zero_smul]

-- Original declaration: SourcePunctureSplitDifferential.sourcePunctureInnerCovector_differential_collar
private theorem sourcePunctureInnerCovector_differential_collar (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : 0 < a) (hab : a < β.rOut)
    (hm : ‖c‖+β.rOut < 1) (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a))
    (q : E2) (hq : q ∈ sourceRoundAnnulus c a β.rOut) :
    realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
      (sourceRoundAnnulus c a β.rOut) q =
    realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β) (puncturedDomain c a) q :=
  realCovectorExteriorDerivativeWithin_subset (sourcePunctureInnerCovector A β)
    (sourceRoundAnnulus c a β.rOut) (puncturedDomain c a) q (sourcePunctureCollar_subset c a β.rOut hm)
    (sourceRoundAnnulus_uniqueDiffOn c a β.rOut ha hab q hq)
    (((sourcePunctureCovector_split_smooth A c a β hA).2 q
      (sourcePunctureCollar_subset c a β.rOut hm hq)).differentiableWithinAt (by simp))

-- Original declaration: SourcePunctureSplitIntegral.sourcePunctureInnerCovector_integral_restrict
private theorem sourcePunctureInnerCovector_integral_restrict (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : 0 < a) (hβa : a < β.rIn)
    (hβm : ‖c‖+β.rOut < 1) (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    (∫ q in puncturedDomain c a, realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
      (puncturedDomain c a) q ![basis2 0,basis2 1]) =
    (∫ q in sourceRoundAnnulus c a β.rOut,
      realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
        (sourceRoundAnnulus c a β.rOut) q ![basis2 0,basis2 1]) := by
  have hab : a < β.rOut := hβa.trans β.rIn_lt_rOut
  have hz : ∀ q ∈ puncturedDomain c a \ sourceRoundAnnulus c a β.rOut,
      realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
        (puncturedDomain c a) q ![basis2 0,basis2 1] = 0 := by
    intro q hq
    have hd : β.rOut < dist q c := by
      by_contra hn
      have hqb : dist q c ≤ β.rOut := le_of_not_gt hn
      exact hq.2 ⟨hqb,hq.1.2⟩
    rw [realCovectorExteriorDerivativeWithin_zero_germ (sourcePunctureInnerCovector A β)
      (puncturedDomain c a) q (sourcePunctureInnerCovector_outside_zero_germ A c β q hd)]
    rfl
  calc
    _ = ∫ q in sourceRoundAnnulus c a β.rOut,
        realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
          (puncturedDomain c a) q ![basis2 0,basis2 1] :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (puncturedDomain_isCompact c a).isClosed.measurableSet
        (sourcePunctureCollar_subset c a β.rOut hβm) hz
    _ = _ := by
      apply setIntegral_congr_fun (sourceRoundAnnulus_isCompact c a β.rOut).isClosed.measurableSet
      intro q hq
      exact congrArg (fun L : E2 [⋀^Fin 2]→L[ℝ] ℝ => L ![basis2 0,basis2 1])
        (sourcePunctureInnerCovector_differential_collar A c a β ha hab hβm hA q hq).symm

-- Original declaration: SourcePunctureSplitIntegral.sourcePunctureCovector_integral_split
private theorem sourcePunctureCovector_integral_split (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (β : ContDiffBump c) (ha : 0 < a) (hβa : a < β.rIn)
    (hβm : ‖c‖+β.rOut < 1) (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    (∫ q in puncturedDomain c a,
      realCovectorExteriorDerivativeWithin A (puncturedDomain c a) q ![basis2 0,basis2 1]) =
    (∫ q in closedD2, realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
      closedD2 q ![basis2 0,basis2 1]) +
    (∫ q in sourceRoundAnnulus c a β.rOut,
      realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
        (sourceRoundAnnulus c a β.rOut) q ![basis2 0,basis2 1]) := by
  have hm : ‖c‖+a < 1 := by linarith [β.rIn_lt_rOut]
  have h := sourcePunctureCovector_split_smooth A c a β hA
  have hO := sourcePuncturedCovector_differential_integrable (sourcePunctureOuterCovector A β) c a ha hm h.1
  have hI := sourcePuncturedCovector_differential_integrable (sourcePunctureInnerCovector A β) c a ha hm h.2
  calc
    _ = ∫ q in puncturedDomain c a,
        (realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
          (puncturedDomain c a) q ![basis2 0,basis2 1]) +
        (realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
          (puncturedDomain c a) q ![basis2 0,basis2 1]) := by
      apply setIntegral_congr_fun (puncturedDomain_isCompact c a).isClosed.measurableSet
      intro q hq
      exact congrArg (fun L : E2 [⋀^Fin 2]→L[ℝ] ℝ => L ![basis2 0,basis2 1])
        (sourcePunctureCovector_differential_split A c a β ha hm hA q hq)
    _ = (∫ q in puncturedDomain c a,
        realCovectorExteriorDerivativeWithin (sourcePunctureOuterCovector A β)
          (puncturedDomain c a) q ![basis2 0,basis2 1]) +
      (∫ q in puncturedDomain c a,
        realCovectorExteriorDerivativeWithin (sourcePunctureInnerCovector A β)
          (puncturedDomain c a) q ![basis2 0,basis2 1]) := integral_add hO hI
    _ = _ := by
      rw [← sourcePunctureOuterCovector_integral_restrict A c a β ha hβa hβm hA,
        sourcePunctureInnerCovector_integral_restrict A c a β ha hβa hβm hA]

-- Original declaration: SourcePuncturedDiskStokes.sourcePuncturedDomain_covector_stokes
private theorem sourcePuncturedDomain_covector_stokes (A : E2 → E2 →L[ℝ] ℝ)
    (c : E2) (a : ℝ) (ha : 0 < a) (hm : ‖c‖+a < 1)
    (hA : ContDiffOn ℝ ∞ A (puncturedDomain c a)) :
    IntegrableOn (fun q => realCovectorExteriorDerivativeWithin A (puncturedDomain c a) q
      ![basis2 0,basis2 1]) (puncturedDomain c a) volume ∧
    IntegrableOn (fun θ => A (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ))
      (Icc (-Real.pi) Real.pi) volume ∧
    IntegrableOn (fun θ => A (c+a • circlePoint (Circle.exp θ)) (a • sourceAngularVelocity θ))
      (Icc (-Real.pi) Real.pi) volume ∧
    (∫ q in puncturedDomain c a,
      realCovectorExteriorDerivativeWithin A (puncturedDomain c a) q ![basis2 0,basis2 1]) =
      (∫ θ in Icc (-Real.pi) Real.pi,
        A (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ)) -
      (∫ θ in Icc (-Real.pi) Real.pi,
        A (c+a • circlePoint (Circle.exp θ)) (a • sourceAngularVelocity θ)) := by
  obtain ⟨β,hβa,hβm⟩ := sourcePunctureCutoff_exists c a ha hm
  have hab : a < β.rOut := hβa.trans β.rIn_lt_rOut
  have hO := sourceClosedD2_covector_stokes (sourcePunctureOuterCovector A β)
    (sourcePunctureOuterCovector_smooth_on_filled A c a β hβa hA)
  have hI := sourceRoundAnnulus_covector_stokes (sourcePunctureInnerCovector A β) c a β.rOut ha hab
    ((sourcePunctureCovector_split_smooth A c a β hA).2.mono
      (sourcePunctureCollar_subset c a β.rOut hβm))
  have hout (θ : ℝ) : sourcePunctureOuterCovector A β (circlePoint (Circle.exp θ)) =
      A (circlePoint (Circle.exp θ)) := by
    rw [sourcePunctureOuterCovector,sourcePunctureCutoff_outer_zero c β hβm,sub_zero,one_smul]
  have hin (θ : ℝ) : sourcePunctureInnerCovector A β (c+a • circlePoint (Circle.exp θ)) =
      A (c+a • circlePoint (Circle.exp θ)) := by
    have hq : c+a • circlePoint (Circle.exp θ) ∈ Metric.closedBall c β.rIn := by
      rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        circlePoint_norm,mul_one,Real.norm_of_nonneg ha.le]
      exact hβa.le
    rw [sourcePunctureInnerCovector,β.one_of_mem_closedBall hq,one_smul]
  have hend (θ : ℝ) : sourcePunctureInnerCovector A β
      (c+β.rOut • circlePoint (Circle.exp θ)) = 0 := by
    have hq : β.rOut ≤ dist (c+β.rOut • circlePoint (Circle.exp θ)) c := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,circlePoint_norm,mul_one,
        Real.norm_of_nonneg β.rOut_pos.le]
    rw [sourcePunctureInnerCovector,β.zero_of_le_dist hq,zero_smul]
  refine ⟨sourcePuncturedCovector_differential_integrable A c a ha hm hA,?_,?_,?_⟩
  · simpa only [hout] using hO.2.1
  · simpa only [hin] using hI.2.1 a ⟨le_rfl,hab.le⟩
  · rw [sourcePunctureCovector_integral_split A c a β ha hβa hβm hA,hO.2.2,hI.2.2]
    simp only [hout,hin,hend,zero_apply,integral_zero,sub_eq_add_neg,zero_add]

-- Original declaration: ProperSourceMeasure.properSourceAreaMeasure
-- Original declaration: ProperSourceIntrinsicIntegral.ProperSourceFormIntegrable
abbrev ProperSourceFormIntegrable (d : ImmersedDisk K) (α : ProperSourceTwoForm d) : Prop :=
  Integrable (fun p => properSourceFormRatio d p (α p)) (properSourceAreaMeasure d)

-- Original declaration: ProperSourceIntrinsicIntegral.properSourceIntrinsicIntegral
def properSourceIntrinsicIntegral (d : ImmersedDisk K) (α : ProperSourceTwoForm d) : ℝ :=
  ∫ p : PuncturedSource d, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d

-- Original declaration: ProperSourceIntrinsicCoefficient.properSourceIntrinsicIntegral_inclusion_coefficient
private theorem properSourceIntrinsicIntegral_inclusion_coefficient (d : ImmersedDisk K)
    (α : ProperSourceTwoForm d) (f : E2 → ℝ)
    (hf : ∀ p : PuncturedSource d, f p =
      ((α p).compContinuousLinearMap (properSourceInclusionEquiv d p).symm.toContinuousLinearMap)
        ![basis2 0,basis2 1]) :
    (ProperSourceFormIntegrable d α ↔ IntegrableOn f (PuncturedSource d) volume) ∧
      properSourceIntrinsicIntegral d α = ∫ x in PuncturedSource d, f x := by
  have he : (fun p : PuncturedSource d => properSourceFormRatio d p (α p)) =
      f ∘ (Subtype.val : PuncturedSource d → E2) := by
    funext p
    exact (properSourceFormRatio_inclusion_coefficient d p (α p)).trans (hf p).symm
  constructor
  · change Integrable (fun p => properSourceFormRatio d p (α p)) (properSourceAreaMeasure d) ↔ _
    rw [he]
    change Integrable (f ∘ (Subtype.val : PuncturedSource d → E2)) (properSourceAreaMeasure d) ↔
      Integrable f (volume.restrict (PuncturedSource d))
    rw [← sourceAreaOriginalLiteralMap d]
    exact (sourceInclOriginalEmbedding d).integrable_map_iff.symm
  · change (∫ p : PuncturedSource d, properSourceFormRatio d p (α p) ∂properSourceAreaMeasure d) = _
    rw [he]
    rw [← sourceAreaOriginalLiteralMap d,(sourceInclOriginalEmbedding d).integral_map]
    rfl

-- Original declaration: ProperSourceBoundaryVelocity.properSourceBoundaryCurve
def properSourceBoundaryCurve (d : ImmersedDisk K) (outer : Bool) (θ : ℝ) : PuncturedSource d :=
  if outer then outerSourceCircle d (Circle.exp θ) else innerSourceCircle d (Circle.exp θ)

-- Original declaration: ProperSourceBoundaryVelocity.properSourceBoundaryVelocity
def properSourceBoundaryVelocity (d : ImmersedDisk K) (outer : Bool) (θ : ℝ) :
    TangentSpace (𝓡∂ 2) (properSourceBoundaryCurve d outer θ) :=
  mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 2) (properSourceBoundaryCurve d outer) θ
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)

-- Original declaration: ProperSourceBoundaryVelocity.properSourceBoundaryCurve_contMDiff
private theorem properSourceBoundaryCurve_contMDiff (d : ImmersedDisk K) (outer : Bool) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 2) ∞ (properSourceBoundaryCurve d outer) := by
  cases outer
  · exact (innerSourceCircle_smooth d).comp contMDiff_circleExp
  · exact (outerSourceCircle_smooth d).comp contMDiff_circleExp

-- Original declaration: ProperSourceBoundaryVelocity.boundaryVelocity_inclusion
private theorem boundaryVelocity_inclusion (d : ImmersedDisk K) (outer : Bool) (θ : ℝ) (v : E2)
    (h : HasDerivAt (fun t => (properSourceBoundaryCurve d outer t : E2)) v θ) :
    properSourceInclusionEquiv d (properSourceBoundaryCurve d outer θ)
      (properSourceBoundaryVelocity d outer θ) = v := by
  have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1))
    (mvfderiv_comp θ
      ((puncturedSource_inclusion_smooth d (properSourceBoundaryCurve d outer θ)).mdifferentiableAt (by simp))
      ((properSourceBoundaryCurve_contMDiff d outer θ).mdifferentiableAt (by simp)))
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (fun t => (properSourceBoundaryCurve d outer t : E2)) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)) =
    properSourceInclusionEquiv d (properSourceBoundaryCurve d outer θ)
      (properSourceBoundaryVelocity d outer θ) at hc
  rw [ContinuousLinearEquiv.apply_symm_apply,h.hasFDerivAt.fderiv] at hc
  change (1 : ℝ) • v = _ at hc
  rw [one_smul] at hc
  exact hc.symm

-- Original declaration: ProperSourceBoundaryVelocity.properSourceBoundaryVelocity_outer
private theorem properSourceBoundaryVelocity_outer (d : ImmersedDisk K) (θ : ℝ) :
    properSourceBoundaryVelocity d true θ =
      (properSourceInclusionEquiv d (properSourceBoundaryCurve d true θ)).symm (sourceAngularVelocity θ) := by
  apply (properSourceInclusionEquiv d (properSourceBoundaryCurve d true θ)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact boundaryVelocity_inclusion d true θ (sourceAngularVelocity θ) (circlePoint_exp_hasDerivAt θ)

-- Original declaration: ProperSourceBoundaryVelocity.properSourceBoundaryVelocity_inner
private theorem properSourceBoundaryVelocity_inner (d : ImmersedDisk K) (θ : ℝ) :
    properSourceBoundaryVelocity d false θ =
      (properSourceInclusionEquiv d (properSourceBoundaryCurve d false θ)).symm
        ((punctureGeometry d).radius • sourceAngularVelocity θ) := by
  apply (properSourceInclusionEquiv d (properSourceBoundaryCurve d false θ)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply boundaryVelocity_inclusion
  change HasDerivAt (fun t => (punctureGeometry d).center +
    (punctureGeometry d).radius • circlePoint (Circle.exp t))
      ((punctureGeometry d).radius • sourceAngularVelocity θ) θ
  exact ((circlePoint_exp_hasDerivAt θ).const_smul (punctureGeometry d).radius).const_add (punctureGeometry d).center

-- Original declaration: ProperSourceIntrinsicStokes.properSourceIntrinsicBoundaryCovectorDensity
def properSourceIntrinsicBoundaryCovectorDensity (d : ImmersedDisk K)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ)
    (outer : Bool) (θ : ℝ) : ℝ :=
  A (properSourceBoundaryCurve d outer θ) (properSourceBoundaryVelocity d outer θ)

-- Original declaration: ProperSourceIntrinsicStokes.properSourceIntrinsicCovector_stokes
def ExactWholeB2789StokesCompatibility : Prop :=
  ∀ {K : Representative} (d : ImmersedDisk K)
    (A : ∀ p : PuncturedSource d, TangentSpace (𝓡∂ 2) p →L[ℝ] ℝ),
    ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E2 →L[ℝ] ℝ)) ∞
      (fun p => (⟨p,A p⟩ : TotalSpace (E2 →L[ℝ] ℝ)
        (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p))) →
    ProperSourceFormIntegrable d (properSourceIntrinsicExteriorDerivative d A) ∧
    IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A true) (Icc (-Real.pi) Real.pi) volume ∧
    IntegrableOn (properSourceIntrinsicBoundaryCovectorDensity d A false) (Icc (-Real.pi) Real.pi) volume ∧
    properSourceIntrinsicIntegral d (properSourceIntrinsicExteriorDerivative d A) =
      (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A true θ) -
      (∫ θ in Icc (-Real.pi) Real.pi, properSourceIntrinsicBoundaryCovectorDensity d A false θ)

theorem native_proper_source_current_reference_intrinsic_covector_stokes : ExactWholeB2789StokesCompatibility := by
  intro nativeK d A hA
  let p₀ := outerSourceCircle d 1
  let B := properSourceCovectorInclusionCoordinate d p₀ A
  let f := fun x => realCovectorExteriorDerivativeWithin B (PuncturedSource d) x ![basis2 0,basis2 1]
  have hB := properSourceCovectorInclusionCoordinate_smooth d p₀ A hA
  have hf (p : PuncturedSource d) : f p =
      ((properSourceIntrinsicExteriorDerivative d A p).compContinuousLinearMap
        (properSourceInclusionEquiv d p).symm.toContinuousLinearMap) ![basis2 0,basis2 1] := by
    rw [properSourceIntrinsicExteriorDerivative_inclusion d A p₀ p]
  have hI := properSourceIntrinsicIntegral_inclusion_coefficient d
    (properSourceIntrinsicExteriorDerivative d A) f hf
  have hSt := sourcePuncturedDomain_covector_stokes B (punctureGeometry d).center
    (punctureGeometry d).radius (punctureGeometry d).radius_pos (punctureGeometry d).margin hB
  have hout (θ : ℝ) : B (circlePoint (Circle.exp θ)) (sourceAngularVelocity θ) =
      properSourceIntrinsicBoundaryCovectorDensity d A true θ := by
    have hc := properSourceCovectorInclusionCoordinate_value d p₀ A (outerSourceCircle d (Circle.exp θ))
    change B (circlePoint (Circle.exp θ)) = _ at hc
    rw [hc]
    unfold properSourceIntrinsicBoundaryCovectorDensity
    rw [properSourceBoundaryVelocity_outer]
    rfl
  have hin (θ : ℝ) : B ((punctureGeometry d).center + (punctureGeometry d).radius • circlePoint (Circle.exp θ))
      ((punctureGeometry d).radius • sourceAngularVelocity θ) =
      properSourceIntrinsicBoundaryCovectorDensity d A false θ := by
    have hc := properSourceCovectorInclusionCoordinate_value d p₀ A (innerSourceCircle d (Circle.exp θ))
    change B ((punctureGeometry d).center + (punctureGeometry d).radius • circlePoint (Circle.exp θ)) = _ at hc
    rw [hc]
    unfold properSourceIntrinsicBoundaryCovectorDensity
    rw [properSourceBoundaryVelocity_inner]
    rfl
  refine ⟨hI.1.mpr hSt.1,?_,?_,?_⟩
  · simpa only [hout] using hSt.2.1
  · simpa only [hin] using hSt.2.2.1
  · rw [hI.2]
    simpa only [hout,hin] using hSt.2.2.2

end PinnedOriginalScalarStokes

/-- The literal current physical measure is the same comap used in the old proof. -/
theorem actual_current_source_measure_comap (d : ImmersedDisk K) :
    properSourceAreaMeasure d =
      (volume : Measure E2).comap (Subtype.val : PuncturedSource d → E2) := rfl

/-- The orientation normalization is the original positive area of the ordered
    physical inclusion frame, with no metric density inserted. -/
theorem actual_current_source_area_pullback (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : Fin 2 → TangentSpace (𝓡∂ 2) p) :
    properSourceReferenceArea d p v =
      physicalSourceArea (fun i => properSourceInclusionDifferential d p (v i)) := rfl

/-- Read the exact original physical outer angular velocity. -/
theorem actual_current_outer_source_velocity (d : ImmersedDisk K) (θ : ℝ) :
    properSourceInclusionDifferential d (properSourceBoundaryCurve d true θ)
      (properSourceBoundaryVelocity d true θ) = sourceAngularVelocity θ := by
  rw [properSourceBoundaryVelocity_outer]
  exact (properSourceInclusionEquiv d (properSourceBoundaryCurve d true θ)).apply_symm_apply _

/-- Read the exact original physical inner angular velocity and radius factor. -/
theorem actual_current_inner_source_velocity (d : ImmersedDisk K) (θ : ℝ) :
    properSourceInclusionDifferential d (properSourceBoundaryCurve d false θ)
      (properSourceBoundaryVelocity d false θ) =
      (punctureGeometry d).radius • sourceAngularVelocity θ := by
  rw [properSourceBoundaryVelocity_inner]
  exact (properSourceInclusionEquiv d (properSourceBoundaryCurve d false θ)).apply_symm_apply _

/-- The current native inclusion pushes the same proper-source reference measure
onto the literal punctured plane, not a replacement area in a new chart. -/
theorem actual_current_source_measure_pushes_to_its_literal_punctured_plane (d : ImmersedDisk K) :
    Measure.map (Subtype.val : PuncturedSource d → E2) (properSourceAreaMeasure d) =
      (volume : Measure E2).restrict (PuncturedSource d) :=
  sourceAreaOriginalLiteralMap d

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
