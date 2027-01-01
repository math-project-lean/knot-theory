import KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalGeometryBundle
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.MetricSpace.ProperSpace
import KnotHolonomy.ContractRevision20261026.NativeActualJointConeProductMetricBundle

/-!
Exact three-body assembly of the actual same-Q radius, compact middle disks,
and uniform noncompact support image. All original post-import bytes,
namespaces, proof bodies, 66 public guards and three default resource scopes
are retained. This is ONE fresh owner candidate; no standalone aliases or
additional component credit are created. Actual external project parents
are the pinned genuine geometry52, original full-integral owner and joint110.
Original creation-time comments remain intact; the assembly state records
the actual terminal parent receipts that supersede their prior status.

The actual reduction, original fixed cutoffRadial/angular form, joint Raw,
Euler/intersection and remaining original obligations are still separate.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalRadius -/
section

/-!
The actual radius on the SAME original normal quotient total space, defined
from the explicit already constructed relative metric. No new norm, quotient,
topology, tubular realization or end parameter is selected. Its square is
smooth because in the preserved bundle trivializations it is the Euclidean
squared norm after the actual smooth inverse T. The radius is continuous,
has exactly the original zero section as its zero set, and has its literal
original Euclidean value on every original EndTime, including zero.

The corresponding ambient function is used only on the target of the same
actual F_L homeomorphism. Its value on the genuine T-gauged chart source is
the ORIGINAL normalRadius, with no reduction of that source or end radius.
Uniform compact-middle support, a closed disk image, a scalar cutoff,
angular form, actual reduction, joint Raw and Euler/intersection are separate
obligations. This source is an unexecuted candidate, not a qualification.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeRadiusExtension
open KnotHolonomy.ContractRevision20261025
open NativeOriginalEndMetricCutoff NativeActualNormalQuotientMetric
open NativeActualNormalQuotientBundle NativeActualNormalClosedZeroSection
open NativeActualNormalQuotientCoordinates NativeActualNormalizedNormalCharts
open NativeActualNormalBundleCore NativeNormalCutoffCovariance
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalSmoothInverse NativeActualRelativeNormalEndAgreement
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalChartTransitions
open NativeActualRelativeAdaptedNormalFrame NativeActualRelativeNormalMetric
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalTransition


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalRadius

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- Actual coordinates in the NEW orthonormal frame: old coordinates after
the explicit inverse of T on the same original total space. -/
def actualRelativeNormalCoordinates (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    ActualNormalTotalSpace G → Model 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  exact fun q => (actualNormalTrivialization G s
    (actualRelativeNormalAutomorphismInverseTotal G q)).2

/-- The intrinsic square uses the actual explicit relative metric. -/
def actualRelativeNormalRadiusSquared (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => actualRelativeNormalMetric G q.proj q.snd q.snd

/-- No new normed-space structure is installed on any quotient fiber. -/
def actualRelativeNormalRadius (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => Real.sqrt (actualRelativeNormalRadiusSquared G q)

/-- The old metric's genuine pairing theorem is applied to the actual
inverse T-vector. The base point is literally q.proj throughout. -/
theorem actualRelativeNormalRadiusSquared_trivialization (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    ∀ q : ActualNormalTotalSpace G, q.proj ∈ normalizedBaseSet G s →
      actualRelativeNormalRadiusSquared G q =
        inner ℝ (actualRelativeNormalCoordinates G s q)
          (actualRelativeNormalCoordinates G s q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  intro q hq
  change actualRelativeNormalMetric G q.proj q.snd q.snd = _
  rw [actualRelativeNormalMetric_apply]
  exact actualQuotientMetric_trivialization_pairing G s q.proj hq
    (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G q.proj) q.snd)
    (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G q.proj) q.snd)

theorem actualRelativeNormalRadiusSquared_nonneg (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G, 0 ≤ actualRelativeNormalRadiusSquared G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  intro q
  rw [actualRelativeNormalRadiusSquared_trivialization G q.proj q
    (givenNormalizedNormalCharts_cover G q.proj)]
  exact real_inner_self_nonneg

theorem actualRelativeNormalRadius_trivialization (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    ∀ q : ActualNormalTotalSpace G, q.proj ∈ normalizedBaseSet G s →
      actualRelativeNormalRadius G q = ‖actualRelativeNormalCoordinates G s q‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  intro q hq
  change Real.sqrt (actualRelativeNormalRadiusSquared G q) = _
  rw [actualRelativeNormalRadiusSquared_trivialization G s q hq,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem actualRelativeNormalRadius_nonneg (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G, 0 ≤ actualRelativeNormalRadius G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  exact Real.sqrt_nonneg _

theorem actualRelativeNormalRadius_sq (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G,
      actualRelativeNormalRadius G q ^ 2 = actualRelativeNormalRadiusSquared G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  exact Real.sq_sqrt (actualRelativeNormalRadiusSquared_nonneg G q)

theorem actualRelativeNormalRadius_eq_zero_iff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G, actualRelativeNormalRadius G q = 0 ↔ q.snd = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  constructor
  · intro h
    have hs : actualRelativeNormalRadiusSquared G q = 0 :=
      (Real.sqrt_eq_zero (actualRelativeNormalRadiusSquared_nonneg G q)).mp h
    change actualRelativeNormalMetric G q.proj q.snd q.snd = 0 at hs
    by_contra hn
    exact (ne_of_gt (actualRelativeNormalMetric_positive G q.proj q.snd hn)) hs
  · intro h
    change Real.sqrt (actualRelativeNormalMetric G q.proj q.snd q.snd) = 0
    rw [h]
    simp only [map_zero, LinearMap.zero_apply, Real.sqrt_zero]

theorem actualRelativeNormalRadius_zeroSection (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeNormalRadius G (zeroSection (Model 2) (ActualNormalQuotient G) p) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualRelativeNormalRadius_eq_zero_iff G _).mpr rfl

/-- The actual zero set is the already existing quotient zero section. -/
theorem actualRelativeNormalRadius_eq_zero_iff_zeroImage (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G,
      actualRelativeNormalRadius G q = 0 ↔ q ∈ actualNormalZeroImage G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  rw [actualRelativeNormalRadius_eq_zero_iff G q]
  constructor
  · intro h
    refine ⟨q.proj, ?_⟩
    rcases q with ⟨p, v⟩
    change v = 0 at h
    cases h
    rfl
  · rintro ⟨p, rfl⟩
    rfl

/-- Joint C∞ regularity uses the canonical bundle-coordinate criterion on
the actual global inverse of T, not fiberwise continuity alone. -/
theorem actualRelativeNormalRadiusSquared_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN 𝓘(ℝ) ∞ (actualRelativeNormalRadiusSquared G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q₀
  have hc : ContMDiffAt IN 𝓘(ℝ, Model 2) ∞
      (actualRelativeNormalCoordinates G q₀.proj) q₀ :=
    (Bundle.contMDiffAt_totalSpace.mp
      (actualRelativeNormalAutomorphismInverseTotal_contMDiff G).contMDiffAt).2
  have hi := (contDiff_inner (𝕜 := ℝ)).comp_contMDiffAt (hc.prodMk_space hc)
  have hbase : ∀ᶠ q : ActualNormalTotalSpace G in 𝓝 q₀,
      q.proj ∈ normalizedBaseSet G q₀.proj :=
    (FiberBundle.continuous_proj (Model 2) (ActualNormalQuotient G)).continuousAt.eventually
      ((normalizedBaseSet_isOpen G q₀.proj).mem_nhds
        (givenNormalizedNormalCharts_cover G q₀.proj))
  have he : actualRelativeNormalRadiusSquared G =ᶠ[𝓝 q₀]
      (fun q => inner ℝ (actualRelativeNormalCoordinates G q₀.proj q)
        (actualRelativeNormalCoordinates G q₀.proj q)) := by
    filter_upwards [hbase] with q hq
    exact actualRelativeNormalRadiusSquared_trivialization G q₀.proj q hq
  exact hi.congr_of_eventuallyEq he

theorem actualRelativeNormalRadius_continuous (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Continuous (actualRelativeNormalRadius G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact Real.continuous_sqrt.comp (actualRelativeNormalRadiusSquared_contMDiff G).continuous

/-- All original EndTime, including zero, and every original normal vector.
The geometric open-tube radius is not required for this fiber identity. -/
theorem actualRelativeNormalRadius_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeNormalRadius G (originalEndQuotientParameter G side c t v) = ‖v‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change Real.sqrt (actualRelativeNormalMetric G (originalEndSurfacePoint d side c t)
    (originalEndQuotientVector G side c t v) (originalEndQuotientVector G side c t v)) = _
  rw [actualRelativeNormalMetric_originalEnd_pairing G side c t,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The actual new normalized frame identifies radial disks with ordinary
Euclidean disks on its ORIGINAL base domain. -/
theorem actualRelativeNormalRadius_relativeFrame (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    ∀ v : Model 2, actualRelativeNormalRadius G
      (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (actualRelativeNormalizedFrame G s p v)) = ‖v‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  intro v
  change Real.sqrt (actualRelativeNormalMetric G p
    (actualRelativeNormalizedFrame G s p v) (actualRelativeNormalizedFrame G s p v)) = _
  rw [actualRelativeNormalizedFrame_pairing G s p hp,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem actualRelativeNormalCoordinates_automorphism (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q : ActualNormalTotalSpace G,
      actualRelativeNormalCoordinates G s (actualRelativeNormalAutomorphismTotal G q) =
        (actualNormalTrivialization G s q).2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q
  change (actualNormalTrivialization G s
    ((actualRelativeNormalAutomorphismHomeomorph G).symm
      (actualRelativeNormalAutomorphismHomeomorph G q))).2 = _
  rw [(actualRelativeNormalAutomorphismHomeomorph G).symm_apply_apply]

/-- Ambient extension by the already chosen inverse function. Regularity
and geometric identities below are asserted on its ACTUAL target only. -/
def actualAmbientNormalRadius (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Ambient d → ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact fun x => actualRelativeNormalRadius G ((actualRelativeNormalHomeomorph G).symm x)

theorem actualAmbientNormalRadius_continuousOn (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContinuousOn (actualAmbientNormalRadius G) (actualRelativeNormalHomeomorph G).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (actualRelativeNormalRadius_continuous G).comp_continuousOn
    (actualRelativeNormalHomeomorph G).continuousOn_symm

theorem actualAmbientNormalRadius_realization (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q ∈ (actualRelativeNormalHomeomorph G).source,
      actualAmbientNormalRadius G (actualRelativeNormalHomeomorph G q) =
        actualRelativeNormalRadius G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q hq
  change actualRelativeNormalRadius G
    ((actualRelativeNormalHomeomorph G).symm (actualRelativeNormalHomeomorph G q)) = _
  rw [(actualRelativeNormalHomeomorph G).left_inv hq]

/-- Literal original end tube, original full open radius, and every
original nonnegative time. No original time or radius has been shrunk. -/
theorem actualAmbientNormalRadius_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualAmbientNormalRadius G
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) = ‖v‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  obtain ⟨hsource, heq⟩ := hend side c t v hv
  rw [← heq, actualAmbientNormalRadius_realization G _ hsource]
  exact actualRelativeNormalRadius_originalEnd G side c t v

theorem actualAmbientNormalRadius_surface (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualAmbientNormalRadius G (surfaceMap d p) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  rw [← (hzero p).2, actualAmbientNormalRadius_realization G _ (hzero p).1]
  exact actualRelativeNormalRadius_zeroSection G p

/-- Every actual new chart uses the same intrinsic radial function. Both
inverse identities are used at their actual source/target memberships. -/
theorem actualAmbientNormalRadius_chart (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ z ∈ (actualRelativeGaugedNormalChart G s).chart.source,
      actualAmbientNormalRadius G ((actualRelativeGaugedNormalChart G s).chart z) =
        normalRadius z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz
  let c := actualNormalBundleExtendedChart G s
  let q := c.symm (originalFourCoordinateSplit z)
  have hsource := (actualRelativeGaugedNormalChart_source_iff G s z).mp hz
  have hq : q ∈ c.source := c.map_target hsource.1
  have hp : q.proj ∈ normalizedBaseSet G s :=
    ((actualBundleChart_source_iff G s q).mp hq).1
  change actualAmbientNormalRadius G
    (actualRelativeNormalHomeomorph G (actualRelativeNormalAutomorphismTotal G q)) = _
  rw [actualAmbientNormalRadius_realization G _ hsource.2]
  change actualRelativeNormalRadius G (actualRelativeNormalAutomorphismTotal G q) = _
  rw [actualRelativeNormalRadius_trivialization G s
    (actualRelativeNormalAutomorphismTotal G q) hp,
    actualRelativeNormalCoordinates_automorphism G s q]
  have hn : (actualNormalTrivialization G s q).2 = (originalFourCoordinateSplit z).2 :=
    congrArg (fun w : Model 2 × Model 2 => w.2)
      ((actualBundleChart_apply G s q hq).symm.trans (c.right_inv hsource.1))
  rw [hn, normalRadius_eq_normalProjection_norm, normalProjection_eq_coordinateSplit_snd,
    ← originalFourCoordinateSplit_eq_orderedSplit]

/-- The same ambient radius vanishes exactly on the original surface
inside the actual realization target. -/
theorem actualAmbientNormalRadius_eq_zero_iff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ x ∈ (actualRelativeNormalHomeomorph G).target,
      actualAmbientNormalRadius G x = 0 ↔ x ∈ range (surfaceMap d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  let e := actualRelativeNormalHomeomorph G
  change actualRelativeNormalRadius G (e.symm x) = 0 ↔ _
  rw [actualRelativeNormalRadius_eq_zero_iff_zeroImage G]
  have he := hsurface (e.symm x) (e.map_target hx)
  rw [e.right_inv hx] at he
  exact he.symm

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalRadius
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualCompactNormalDisk -/
section

/-!
Actual compact middle disk bundles for the SAME quotient, metric and frames.
The compact base is the image of the ORIGINAL PuncturedSource in the actual
completed surface. Its finite closed source cover is transported through
the already constructed relative orthonormal frames. No quotient norm is
installed, and no properness of the tubular homeomorphism is assumed.

The closed radius disk over that compact middle is compact for every real
radius. The whole original surface is also decomposed into this compact
middle and the two actual original nonnegative ends. Every normal point
over an original end base has its literal original quotient parameter;
the existing radius equality retains the original normal vector norm.

These are actual preparatory conclusions. Uniform containment in a strong
ambient core, ambient closed disk images, cutoff/angular form, reduction,
joint Raw and Euler/intersection remain separate. Radius23 is an unexecuted
parent candidate at authoring time; no native or strict credit is asserted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientBundle NativeActualNormalClosedZeroSection
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open NativeActualWholeSeamTubeCoordinates
open NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualWholeSeamQuotientLift NativeActualRelativeNormalEndAgreement
open NativeActualRelativeNormalMetric NativeActualRelativeNormalRadius


namespace KnotHolonomy.ContractRevision20261026.NativeActualCompactNormalDisk

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The actual original compact source image, with its existing topology. -/
def actualSurfaceCoreSet (d : ImmersedDisk K) : Set (Surface d) :=
  range (surfaceCore d)

theorem actualSurfaceCoreSet_isCompact (d : ImmersedDisk K) :
    IsCompact (actualSurfaceCoreSet d) :=
  isCompact_range (core_continuous (SourceBoundary d))

theorem actualSurfaceCoreSet_isClosed (G : Geometry d) :
    IsClosed (actualSurfaceCoreSet d) := by
  letI := G.surfaceT2
  exact (actualSurfaceCoreSet_isCompact d).isClosed

/-- Quotient induction on the original completion, followed by its actual
two boundary-circle parametrizations. No new compactification is used. -/
theorem actualSurface_core_or_originalEnd (d : ImmersedDisk K) (p : Surface d) :
    p ∈ actualSurfaceCoreSet d ∨
      ∃ (side : Bool) (c : Circle) (t : EndTime), p = originalEndSurfacePoint d side c t := by
  refine Quotient.inductionOn p ?_
  intro piece
  cases piece with
  | inl y => exact Or.inl ⟨y, rfl⟩
  | inr z =>
      rcases z with ⟨a, t⟩
      have hb : a.val ∈ range (outerSourceCircle d) ∪ range (innerSourceCircle d) := by
        rw [source_boundary_parametrizations]
        exact a.property
      rcases hb with ⟨c, hc⟩ | ⟨c, hc⟩
      · right
        refine ⟨true, c, t, ?_⟩
        have ha : a = outerSourceBoundary d c := Subtype.ext hc.symm
        cases ha
        rfl
      · right
        refine ⟨false, c, t, ?_⟩
        have ha : a = innerSourceBoundary d c := Subtype.ext hc.symm
        cases ha
        rfl

/-- Total-space form of the genuine explicit NEW relative normalized frame. -/
def actualRelativeNormalizedFrameTotal (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    Surface d × Model 2 → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  exact fun z => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) z.1
    (actualRelativeNormalizedFrame G s z.1 z.2)

theorem actualRelativeNormalizedFrameTotal_continuousOn (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContinuousOn (actualRelativeNormalizedFrameTotal G s)
      (normalizedBaseSet G s ×ˢ (univ : Set (Model 2))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (actualRelativeNormalizedFrame_total_contMDiffOn G s).continuousOn

theorem actualRelativeNormalizedFrameTotal_zero (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    actualRelativeNormalizedFrameTotal G s (p, 0) =
      zeroSection (Model 2) (ActualNormalQuotient G) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
    (actualRelativeNormalizedFrame G s p 0) =
      TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p 0
  rw [map_zero]

theorem actualRelativeNormalizedFrameTotal_radius (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    ∀ v : Model 2, actualRelativeNormalRadius G
      (actualRelativeNormalizedFrameTotal G s (p, v)) = ‖v‖ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  exact actualRelativeNormalRadius_relativeFrame G s p hp

/-- This actual frame parametrizes the ENTIRE original fiber, and the
Euclidean parameter norm is the already defined intrinsic radius. -/
theorem actualRelativeNormalizedFrameTotal_surjective_fiber (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    ∀ q : ActualNormalTotalSpace G, q.proj ∈ normalizedBaseSet G s →
      ∃ v : Model 2, actualRelativeNormalizedFrameTotal G s (q.proj, v) = q ∧
        ‖v‖ = actualRelativeNormalRadius G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  intro q hq
  obtain ⟨v, hv⟩ := (actualRelativeNormalizedFrame_isInvertible G s q.proj hq).surjective q.snd
  have he : actualRelativeNormalizedFrameTotal G s (q.proj, v) = q := by
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
      (actualRelativeNormalizedFrame G s q.proj v) = q
    rw [hv]
  refine ⟨v, he, ?_⟩
  rw [← he, actualRelativeNormalizedFrameTotal_radius G s q.proj hq v]

/-- Same total frame, composed with the original compact-source map. -/
def actualRelativeCoreFrameTotal (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    PuncturedSource d × Model 2 → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  exact fun z => actualRelativeNormalizedFrameTotal G s (surfaceCore d z.1, z.2)

theorem actualRelativeCoreFrameTotal_continuousOn (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContinuousOn (actualRelativeCoreFrameTotal G s)
      ((surfaceCore d ⁻¹' normalizedBaseSet G s) ×ˢ (univ : Set (Model 2))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hc : Continuous (fun z : PuncturedSource d × Model 2 => (surfaceCore d z.1, z.2)) :=
    ((core_continuous (SourceBoundary d)).comp continuous_fst).prodMk continuous_snd
  exact (actualRelativeNormalizedFrameTotal_continuousOn G s).comp hc.continuousOn
    (fun z hz => ⟨hz.1, hz.2⟩)

/-- The actual closed radius disk over the compact middle in the SAME Q. -/
def actualCoreNormalClosedDisk (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact {q | q.proj ∈ actualSurfaceCoreSet d ∧ actualRelativeNormalRadius G q ≤ r}

theorem actualCoreNormalClosedDisk_isClosed (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsClosed (actualCoreNormalClosedDisk G r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact ((actualSurfaceCoreSet_isClosed G).preimage
    (FiberBundle.continuous_proj (Model 2) (ActualNormalQuotient G))).inter
      (isClosed_Iic.preimage (actualRelativeNormalRadius_continuous G))

/-- Actual compactness, not an assumed proper projection or a new norm.
Only a finite CLOSED cover of the original compact source is used; each
piece times the Euclidean closed ball has its actual continuous frame image. -/
theorem actualCoreNormalClosedDisk_isCompact (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsCompact (actualCoreNormalClosedDisk G r) := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hnear (y : PuncturedSource d) :
      surfaceCore d ⁻¹' normalizedBaseSet G (surfaceCore d y) ∈ 𝓝 y :=
    (core_continuous (SourceBoundary d)).continuousAt.eventually
      ((normalizedBaseSet_isOpen G (surfaceCore d y)).mem_nhds
        (givenNormalizedNormalCharts_cover G (surfaceCore d y)))
  choose V hVnhds hVclosed hVsub using
    fun y : PuncturedSource d => exists_mem_nhds_isClosed_subset (hnear y)
  obtain ⟨I, hI, hcover⟩ := isCompact_univ.elim_nhds_subcover V (fun y _ => hVnhds y)
  let C : PuncturedSource d → Set (ActualNormalTotalSpace G) := fun y =>
    actualRelativeCoreFrameTotal G (surfaceCore d y) ''
      (V y ×ˢ Metric.closedBall (0 : Model 2) r)
  have hC (y : PuncturedSource d) : IsCompact (C y) := by
    apply ((hVclosed y).isCompact.prod (isCompact_closedBall (0 : Model 2) r)).image_of_continuousOn
    apply (actualRelativeCoreFrameTotal_continuousOn G (surfaceCore d y)).mono
    intro z hz
    exact ⟨hVsub y hz.1, mem_univ _⟩
  apply (I.isCompact_biUnion (fun y _ => hC y)).of_isClosed_subset
    (actualCoreNormalClosedDisk_isClosed G r)
  intro q hq
  rcases hq.1 with ⟨y, hy⟩
  rcases mem_iUnion₂.mp (hcover (mem_univ y)) with ⟨a, ha, hya⟩
  have hbase : q.proj ∈ normalizedBaseSet G (surfaceCore d a) := by
    rw [← hy]
    exact hVsub a hya
  obtain ⟨v, hv, hnorm⟩ := actualRelativeNormalizedFrameTotal_surjective_fiber G
    (surfaceCore d a) q hbase
  apply mem_iUnion₂.mpr
  refine ⟨a, ha, (y, v), ⟨hya, ?_⟩, ?_⟩
  · change dist v 0 ≤ r
    rw [dist_zero_right, hnorm]
    exact hq.2
  · change actualRelativeNormalizedFrameTotal G (surfaceCore d a) (surfaceCore d y, v) = q
    rw [hy]
    exact hv

/-- Every point over a literal original end base is its actual original
quotient parameter. Only the proved actual quotient isomorphism is used;
the equality of base points is eliminated before any dependent fiber term. -/
theorem originalEndQuotientParameter_surjective_fiber (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalTotalSpace G, q.proj = originalEndSurfacePoint d side c t →
      ∃ v : N2, q = originalEndQuotientParameter G side c t v ∧
        ‖v‖ = actualRelativeNormalRadius G q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q hq
  rcases q with ⟨p, w⟩
  change p = originalEndSurfacePoint d side c t at hq
  subst p
  have hp := wholeSeamTube_closed_end_subset_target G side
    (originalEndSurfacePoint_mem_closed d side c t)
  obtain ⟨v, hv⟩ := (wholeSeamNormalQuotientMap_bijective G side
    (originalEndSurfacePoint d side c t) hp).2 w
  have he : originalEndQuotientParameter G side c t v =
      TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
        (originalEndSurfacePoint d side c t) w := by
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
      (originalEndSurfacePoint d side c t)
      (wholeSeamNormalQuotientMap G side (originalEndSurfacePoint d side c t) v) = _
    rw [hv]
  refine ⟨v, he.symm, ?_⟩
  calc
    ‖v‖ = actualRelativeNormalRadius G (originalEndQuotientParameter G side c t v) :=
      (actualRelativeNormalRadius_originalEnd G side c t v).symm
    _ = actualRelativeNormalRadius G
        (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2)
          (originalEndSurfacePoint d side c t) w) :=
      congrArg (actualRelativeNormalRadius G) he

end KnotHolonomy.ContractRevision20261026.NativeActualCompactNormalDisk
end

end

/- Frozen original body 03: KnotHolonomy.ContractRevision20261026.NativeActualUniformNormalSupport -/
section

/-!
Actual one-radius support in the SAME quotient and SAME F_L realization.
The positive radius is constructed from an actual finite middle cover and
both original fixed end tubes. Ambient closedness is proved from a compact
middle image and actual closed end-radius slices. Original full-radius
end-map agreement and every nonnegative time, including zero, are retained.

This is a support candidate only: no reduction, angular form, cutoffRadial,
Raw record, Euler or intersection conclusion is asserted. Compact15 and the
joint110 parent have not been given a fresh native claim in this source.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025
open NativeActualNormalQuotientBundle NativeActualNormalClosedZeroSection
open NativeActualNormalizedNormalCharts NativeActualNormalBundleCore
open NativeOriginalSeamMetric NativeOriginalEndMetricCutoff NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalEndAgreement NativeActualRelativeNormalSmoothInverse
open NativeActualRelativeNormalMetric NativeActualRelativeNormalRadius
open NativeActualCompactNormalDisk NativeActualStrongInnerEndAmbientNeighborhood


namespace KnotHolonomy.ContractRevision20261026.NativeActualUniformNormalSupport

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The actual pullback of the NEW strong ambient core, restricted to the SAME F_L source. -/
def actualStrongNormalCore (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    TopologicalSpace.Opens (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let e := actualRelativeNormalHomeomorph G
  exact ⟨e.source ∩ e ⁻¹' (actualStrongInnerEndAmbientCore G : Set (Ambient d)),
    e.continuousOn.isOpen_inter_preimage e.open_source
      (actualStrongInnerEndAmbientCore G).isOpen⟩

theorem actualStrongNormalCore_zeroSection (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    zeroSection (Model 2) (ActualNormalQuotient G) p ∈ actualStrongNormalCore G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  change _ ∈ (actualRelativeNormalHomeomorph G).source ∧
    actualRelativeNormalHomeomorph G _ ∈ actualStrongInnerEndAmbientCore G
  refine ⟨(hzero p).1, ?_⟩
  rw [(hzero p).2]
  exact originalSurface_subset_actualStrongInnerEndAmbientCore G ⟨p, rfl⟩

/-- Every original time, including zero; the original map and its full-radius identity are unchanged. -/
theorem actualStrongNormalCore_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ ≤ actualStrongInnerEndRadius K side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    originalEndQuotientParameter G side c t v ∈ actualStrongNormalCore G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have he := hend side c t v
    (hv.trans_lt (actualStrongInnerEndRadius_lt_tubeRadius K side))
  change _ ∈ (actualRelativeNormalHomeomorph G).source ∧
    actualRelativeNormalHomeomorph G _ ∈ actualStrongInnerEndAmbientCore G
  refine ⟨he.1, ?_⟩
  rw [he.2]
  exact actualStrongInnerEndAmbientCore_originalEnd_mem G side c v t hv

/-- Actual continuity of the explicit relative frame yields a local radius at an original compact-source point. -/
theorem exists_actualCoreLocalNormalRadius (G : Geometry d) (y₀ : PuncturedSource d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ (U : Set (PuncturedSource d)), IsOpen U ∧ y₀ ∈ U ∧
      U ⊆ surfaceCore d ⁻¹' normalizedBaseSet G (surfaceCore d y₀) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ U, ∀ v : Model 2, ‖v‖ < ε →
        actualRelativeCoreFrameTotal G (surfaceCore d y₀) (y, v) ∈ actualStrongNormalCore G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let B : Set (PuncturedSource d) :=
    surfaceCore d ⁻¹' normalizedBaseSet G (surfaceCore d y₀)
  have hB : IsOpen B := (normalizedBaseSet_isOpen G (surfaceCore d y₀)).preimage
    (core_continuous (SourceBoundary d))
  have hyB : y₀ ∈ B := givenNormalizedNormalCharts_cover G (surfaceCore d y₀)
  have hc : ContinuousAt (actualRelativeCoreFrameTotal G (surfaceCore d y₀))
      (y₀, (0 : Model 2)) :=
    (actualRelativeCoreFrameTotal_continuousOn G (surfaceCore d y₀) _
      ⟨hyB, mem_univ _⟩).continuousAt ((hB.prod isOpen_univ).mem_nhds ⟨hyB, mem_univ _⟩)
  have hz : actualRelativeCoreFrameTotal G (surfaceCore d y₀) (y₀, (0 : Model 2)) ∈
      actualStrongNormalCore G := by
    change actualRelativeNormalizedFrameTotal G (surfaceCore d y₀)
      (surfaceCore d y₀, 0) ∈ actualStrongNormalCore G
    rw [actualRelativeNormalizedFrameTotal_zero G (surfaceCore d y₀) (surfaceCore d y₀)]
    exact actualStrongNormalCore_zeroSection G (surfaceCore d y₀)
  have hn : actualRelativeCoreFrameTotal G (surfaceCore d y₀) ⁻¹'
      (actualStrongNormalCore G : Set (ActualNormalTotalSpace G)) ∈ 𝓝 (y₀, (0 : Model 2)) :=
    hc.eventually ((actualStrongNormalCore G).isOpen.mem_nhds hz)
  obtain ⟨U, V, hU, hyU, hV, h0V, hUV⟩ := mem_nhds_prod_iff'.mp hn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  refine ⟨U ∩ B, hU.inter hB, ⟨hyU, hyB⟩, inter_subset_right, ε, hε, ?_⟩
  intro y hy v hv
  exact hUV ⟨hy.1, hball (by simpa only [Metric.mem_ball, dist_zero_right] using hv)⟩

/-- A finite actual frame cover of the original compact middle supplies ONE positive radius, including its closed boundary. -/
theorem exists_actualUniformCoreNormalRadius (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∃ δ : ℝ, 0 < δ ∧
      actualCoreNormalClosedDisk G δ ⊆ (actualStrongNormalCore G : Set (ActualNormalTotalSpace G)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  classical
  choose U hU hy hbase ε hε htube using exists_actualCoreLocalNormalRadius G
  obtain ⟨I, hcover⟩ := isCompact_univ.elim_finite_subcover U hU
    (by intro y _; exact mem_iUnion.mpr ⟨y, hy y⟩)
  have hfinite (J : Finset (PuncturedSource d)) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ J, δ < ε a := by
    induction J using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a J ha ih =>
        obtain ⟨δ, hδ, hbound⟩ := ih
        refine ⟨min (ε a / 2) δ, lt_min (half_pos (hε a)) hδ, ?_⟩
        intro b hb
        rcases Finset.mem_insert.mp hb with hba | hb
        · subst b
          exact (min_le_left _ _).trans_lt (half_lt_self (hε a))
        · exact (min_le_right _ _).trans_lt (hbound b hb)
  obtain ⟨δ, hδ, hbound⟩ := hfinite I
  refine ⟨δ, hδ, ?_⟩
  intro q hq
  rcases hq.1 with ⟨y, hpoint⟩
  rcases mem_iUnion₂.mp (hcover (mem_univ y)) with ⟨a, ha, hya⟩
  have hp : q.proj ∈ normalizedBaseSet G (surfaceCore d a) := by
    rw [← hpoint]
    exact hbase a hya
  obtain ⟨v, hv, hnorm⟩ := actualRelativeNormalizedFrameTotal_surjective_fiber G
    (surfaceCore d a) q hp
  have hvsmall : ‖v‖ < ε a := by
    rw [hnorm]
    exact hq.2.trans_lt (hbound a ha)
  have hmem := htube a y hya v hvsmall
  change actualRelativeNormalizedFrameTotal G (surfaceCore d a)
    (surfaceCore d y, v) ∈ actualStrongNormalCore G at hmem
  rw [hpoint, hv] at hmem
  exact hmem

def actualUniformCoreNormalRadius (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact Classical.choose (exists_actualUniformCoreNormalRadius G)

theorem actualUniformCoreNormalRadius_properties (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    0 < actualUniformCoreNormalRadius G ∧
      actualCoreNormalClosedDisk G (actualUniformCoreNormalRadius G) ⊆
        (actualStrongNormalCore G : Set (ActualNormalTotalSpace G)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact Classical.choose_spec (exists_actualUniformCoreNormalRadius G)

/-- The common support radius, bounded by the actual compact-middle radius and BOTH fixed original end radii. It does not redefine an original tube. -/
def actualUniformNormalRadius (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact min (actualUniformCoreNormalRadius G)
    (min (actualStrongInnerEndRadius K false) (actualStrongInnerEndRadius K true))

theorem actualUniformNormalRadius_properties (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    0 < actualUniformNormalRadius G ∧
      actualUniformNormalRadius G ≤ actualUniformCoreNormalRadius G ∧
      ∀ side : Bool, actualUniformNormalRadius G ≤ actualStrongInnerEndRadius K side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change 0 < min (actualUniformCoreNormalRadius G)
      (min (actualStrongInnerEndRadius K false) (actualStrongInnerEndRadius K true)) ∧ _
  refine ⟨lt_min (actualUniformCoreNormalRadius_properties G).1
    (lt_min (actualStrongInnerEndRadius_pos K false) (actualStrongInnerEndRadius_pos K true)),
    min_le_left _ _, ?_⟩
  intro side
  cases side
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

def actualNormalClosedDisk (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Set (ActualNormalTotalSpace G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact {q | actualRelativeNormalRadius G q ≤ r}

theorem actualNormalClosedDisk_isClosed (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsClosed (actualNormalClosedDisk G r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact isClosed_Iic.preimage (actualRelativeNormalRadius_continuous G)

/-- G-only actual containment of every fiber disk over the ENTIRE original noncompact surface, using its genuine compact/core and two-end decomposition. -/
theorem actualNormalClosedDisk_subset_strongNormalCore (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → actualNormalClosedDisk G r ⊆
      (actualStrongNormalCore G : Set (ActualNormalTotalSpace G)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr q hq
  have hρ := actualUniformNormalRadius_properties G
  rcases actualSurface_core_or_originalEnd d q.proj with hcore | ⟨side, c, t, hpoint⟩
  · exact (actualUniformCoreNormalRadius_properties G).2
      ⟨hcore, hq.trans (hr.trans hρ.2.1)⟩
  · obtain ⟨v, hv, hnorm⟩ := originalEndQuotientParameter_surjective_fiber G side c t q hpoint
    have hvsmall : ‖v‖ ≤ actualStrongInnerEndRadius K side := by
      rw [hnorm]
      exact hq.trans (hr.trans (hρ.2.2 side))
    rw [hv]
    exact actualStrongNormalCore_originalEnd G side c t v hvsmall

/-- The fixed original closed r/8 tube cut by the same actual ambient radius; original time is unrestricted in EndTime. -/
def actualOriginalEndClosedRadialSlice (G : Geometry d) (side : Bool) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Set (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualStrongClosedEndTube d side ∩ actualAmbientNormalRadius G ⁻¹' Iic r

/-- Ambient closedness follows on the actually closed fixed end tube. No global continuity outside the F_L target is asserted. -/
theorem actualOriginalEndClosedRadialSlice_isClosed (G : Geometry d) (side : Bool) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsClosed (actualOriginalEndClosedRadialSlice G side r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact ((actualAmbientNormalRadius_continuousOn G).mono
    (actualStrongClosedEndTube_subset_realization G side)).preimage_isClosed_of_isClosed
      (actualStrongClosedEndTube_isClosed d side) isClosed_Iic

/-- Exact original end tube formula at every original angle, vector and nonnegative time, with no desired target-membership input. -/
theorem actualOriginalEndClosedRadialSlice_mem_iff (G : Geometry d) (side : Bool)
    (r : ℝ) (hr : r ≤ actualStrongInnerEndRadius K side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ x : Ambient d, x ∈ actualOriginalEndClosedRadialSlice G side r ↔
      ∃ (c : Circle) (t : EndTime) (v : N2), ‖v‖ ≤ r ∧
        x = originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x
  constructor
  · intro hx
    have hfixed : x ∈ actualStrongClosedEndTube d side := hx.1
    rw [actualStrongClosedEndTube_eq_range] at hfixed
    rcases hfixed with ⟨⟨p, t⟩, hpoint⟩
    have hv : ‖(p.val : Source).2‖ < tubeRadius (endKnot (K := K) side) :=
      p.property.trans_lt (actualStrongInnerEndRadius_lt_tubeRadius K side)
    have hpoint' : originalEndWithZero d side
        (tubeMap (endKnot (K := K) side) ((p.val : Source).1, (p.val : Source).2), t) = x := hpoint
    refine ⟨(p.val : Source).1, t, (p.val : Source).2, ?_, hpoint'.symm⟩
    have hrad : actualAmbientNormalRadius G x ≤ r := hx.2
    rw [← hpoint', actualAmbientNormalRadius_originalEnd G side _ t _ hv] at hrad
    exact hrad
  · rintro ⟨c, t, v, hv, rfl⟩
    refine ⟨actualStrongClosedEndTube_originalEnd_mem d side c v t (hv.trans hr), ?_⟩
    change actualAmbientNormalRadius G
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) ≤ r
    rw [actualAmbientNormalRadius_originalEnd G side c t v
      ((hv.trans hr).trans_lt (actualStrongInnerEndRadius_lt_tubeRadius K side))]
    exact hv

def actualCoreNormalClosedDiskImage (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Set (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualRelativeNormalHomeomorph G '' actualCoreNormalClosedDisk G r

/-- The actual image of the SAME intrinsic closed disk in the SAME normal realization. -/
def actualNormalClosedDiskImage (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Set (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualRelativeNormalHomeomorph G '' actualNormalClosedDisk G r

/-- Exact finite decomposition of the actual image, not an assumed properness or a new end parametrization. -/
theorem actualNormalClosedDiskImage_eq_union (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → actualNormalClosedDiskImage G r =
      actualCoreNormalClosedDiskImage G r ∪
        (actualOriginalEndClosedRadialSlice G false r ∪ actualOriginalEndClosedRadialSlice G true r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hrend (side : Bool) : r ≤ actualStrongInnerEndRadius K side :=
    hr.trans ((actualUniformNormalRadius_properties G).2.2 side)
  have hslice (side : Bool) : actualOriginalEndClosedRadialSlice G side r ⊆
      actualNormalClosedDiskImage G r := by
    intro x hx
    obtain ⟨c, t, v, hv, hpoint⟩ :=
      (actualOriginalEndClosedRadialSlice_mem_iff G side r (hrend side) x).mp hx
    refine ⟨originalEndQuotientParameter G side c t v, ?_, ?_⟩
    · change actualRelativeNormalRadius G (originalEndQuotientParameter G side c t v) ≤ r
      rw [actualRelativeNormalRadius_originalEnd G side c t v]
      exact hv
    · exact (hend side c t v
        ((hv.trans (hrend side)).trans_lt (actualStrongInnerEndRadius_lt_tubeRadius K side))).2.trans
          hpoint.symm
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases actualSurface_core_or_originalEnd d q.proj with hcore | ⟨side, c, t, hpoint⟩
    · exact Or.inl ⟨q, ⟨hcore, hq⟩, rfl⟩
    · obtain ⟨v, hv, hnorm⟩ := originalEndQuotientParameter_surjective_fiber G side c t q hpoint
      have hvr : ‖v‖ ≤ r := by
        rw [hnorm]
        exact hq
      have he : actualRelativeNormalHomeomorph G q =
          originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) := by
        rw [hv]
        exact (hend side c t v
          ((hvr.trans (hrend side)).trans_lt (actualStrongInnerEndRadius_lt_tubeRadius K side))).2
      have hx := (actualOriginalEndClosedRadialSlice_mem_iff G side r (hrend side)
        (actualRelativeNormalHomeomorph G q)).mpr ⟨c, t, v, hvr, he⟩
      cases side
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
  · rintro (hx | hx | hx)
    · rcases hx with ⟨q, hq, hpoint⟩
      exact ⟨q, hq.2, hpoint⟩
    · exact hslice false hx
    · exact hslice true hx

theorem actualCoreNormalClosedDiskImage_isCompact (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → IsCompact (actualCoreNormalClosedDiskImage G r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr
  apply (actualCoreNormalClosedDisk_isCompact G r).image_of_continuousOn
  apply (actualRelativeNormalHomeomorph G).continuousOn.mono
  intro q hq
  have hmem := actualNormalClosedDisk_subset_strongNormalCore G r hr hq.2
  exact hmem.1

/-- Ambient closedness of the entire noncompact disk image: a compact middle plus two ACTUAL closed original ends. -/
theorem actualNormalClosedDiskImage_isClosed (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → IsClosed (actualNormalClosedDiskImage G r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr
  letI := G.ambientT2
  rw [actualNormalClosedDiskImage_eq_union G r hr]
  exact (actualCoreNormalClosedDiskImage_isCompact G r hr).isClosed.union
    ((actualOriginalEndClosedRadialSlice_isClosed G false r).union
      (actualOriginalEndClosedRadialSlice_isClosed G true r))

theorem actualNormalClosedDiskImage_subset_strongAmbientCore (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → actualNormalClosedDiskImage G r ⊆
      (actualStrongInnerEndAmbientCore G : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr x hx
  rcases hx with ⟨q, hq, rfl⟩
  exact (actualNormalClosedDisk_subset_strongNormalCore G r hr hq).2

theorem actualNormalClosedDiskImage_surface_subset (G : Geometry d) (r : ℝ) (hr : 0 ≤ r) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    range (surfaceMap d) ⊆ actualNormalClosedDiskImage G r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  rintro x ⟨p, rfl⟩
  refine ⟨zeroSection (Model 2) (ActualNormalQuotient G) p, ?_, (hzero p).2⟩
  change actualRelativeNormalRadius G (zeroSection (Model 2) (ActualNormalQuotient G) p) ≤ r
  rw [actualRelativeNormalRadius_zeroSection G p]
  exact hr

/-- An actual ambient open radial set in the SAME F_L target, not a separately chosen reduction or a Raw record. -/
def actualNormalOpenDiskImage (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Set (Ambient d) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (actualRelativeNormalHomeomorph G).target ∩ actualAmbientNormalRadius G ⁻¹' Iio r

theorem actualNormalOpenDiskImage_isOpen (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    IsOpen (actualNormalOpenDiskImage G r) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (actualAmbientNormalRadius_continuousOn G).isOpen_inter_preimage
    (actualRelativeNormalHomeomorph G).open_target isOpen_Iio

theorem actualNormalOpenDiskImage_subset_closedImage (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualNormalOpenDiskImage G r ⊆ actualNormalClosedDiskImage G r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  refine ⟨(actualRelativeNormalHomeomorph G).symm x, ?_,
    (actualRelativeNormalHomeomorph G).right_inv hx.1⟩
  change actualAmbientNormalRadius G x ≤ r
  exact hx.2.le

/-- The ACTUAL closure is controlled by a proved ambient closed disk image, then lies inside the strong core. No closure premise is assumed. -/
theorem actualNormalOpenDiskImage_closure_subset_strongAmbientCore (G : Geometry d) (r : ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G → closure (actualNormalOpenDiskImage G r) ⊆
      (actualStrongInnerEndAmbientCore G : Set (Ambient d)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr
  exact (closure_minimal (actualNormalOpenDiskImage_subset_closedImage G r)
    (actualNormalClosedDiskImage_isClosed G r hr)).trans
      (actualNormalClosedDiskImage_subset_strongAmbientCore G r hr)

theorem actualNormalOpenDiskImage_surface_subset (G : Geometry d) (r : ℝ) (hr : 0 < r) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    range (surfaceMap d) ⊆ actualNormalOpenDiskImage G r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  rintro x ⟨p, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [← (hzero p).2]
    exact (actualRelativeNormalHomeomorph G).map_source (hzero p).1
  · change actualAmbientNormalRadius G (surfaceMap d p) < r
    rw [actualAmbientNormalRadius_surface G p]
    exact hr

/-- All original EndTime, including zero, is retained. The small support parameter r is explicit and never replaces the original end map radius. -/
theorem actualNormalOpenDiskImage_originalEnd_mem (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) (v : N2) (r : ℝ) (hv : ‖v‖ < r) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    r ≤ actualUniformNormalRadius G →
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
        actualNormalOpenDiskImage G r := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hr
  have hvtube : ‖v‖ < tubeRadius (endKnot (K := K) side) :=
    (hv.trans_le (hr.trans ((actualUniformNormalRadius_properties G).2.2 side))).trans
      (actualStrongInnerEndRadius_lt_tubeRadius K side)
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  refine ⟨?_, ?_⟩
  · rw [← (hend side c t v hvtube).2]
    exact (actualRelativeNormalHomeomorph G).map_source (hend side c t v hvtube).1
  · change actualAmbientNormalRadius G
      (originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t)) < r
    rw [actualAmbientNormalRadius_originalEnd G side c t v hvtube]
    exact hv

end KnotHolonomy.ContractRevision20261026.NativeActualUniformNormalSupport
end

end

