import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartConnectionBundle
import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMetricBundle

/-!
Exact four-body assembly of the actual T-gauged adapted charts, actual
original-quotient normal differentials, full off-axis/connection transitions,
and the actual relative whole-seam unit frame with inverse coordinates. Every original post-import body and namespace is preserved byte
for byte. This is ONE fresh owner candidate with 52 public roots, not four
qualified components or a21+19+12 credit split. No wrapper aliases or standalone olean files are
produced. Original body comments record their creation-time candidate status;
the assembly state pins the actual genuine76 and genuine74 parents now used.
Actual source, all generated-owned declarations, repeated same-source bytes
and external restoration retain the unchanged real validation gates.
Actual end orientation, end-flat support correction, whole-model extension,
joint cone/product/Raw and Euler/intersection remain separate.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts -/
section

/-!
Actual T-gauged adapted charts on the SAME original normal quotient total
space, using the SAME actual F_L realization. The explicit new chart is
F_L composed with T composed with the inverse original bundle chart and the
original ordered four-coordinate split. The original F_L and its full end
agreement are unchanged; T is applied only in this separately named family
of coordinate maps. Its actual globally smooth inverse is used explicitly.

The family covers the entire existing F_L realization target, so in
particular every original open-radius tube point for every original EndTime
including zero remains covered. No one chart is asserted to contain the
whole end. The literal new frame appears in a full fiber formula; a new
chart derivative, orientation and actual connection transition must still
be proved separately before combining them with the relative metric.

Unexecuted candidate. The metric/T owner is an unqualified dependency with
an actual first SOURCE failure under repair. This file does not confer a
SOURCE PASS, strict qualification, external restoration or adoption on it.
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
open NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeLiftNormalMap NativeActualRelativeNormalSmoothInverse
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalChartTransitions
open NativeActualRelativeAdaptedNormalFrame NativeActualRelativeNormalMetric

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeNormalAutomorphismTotal_zero,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeNormalAutomorphismTotal_zero_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_formula,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_source_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_target_subset_realization,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_cover,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_cover_realization,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_cover_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_fiber_formula,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts.actualRelativeGaugedNormalChart_relativeFrame_formula
  ] do
    if env.contains name then
      throwError "Actual relative gauged-normal-chart declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "EM" => (Model 2 × Model 2)
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The actual fiberwise linear T fixes each literal original zero point. -/
theorem actualRelativeNormalAutomorphismTotal_zero (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualRelativeNormalAutomorphismTotal G
      (zeroSection (Model 2) (ActualNormalQuotient G) p) =
        zeroSection (Model 2) (ActualNormalQuotient G) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
    (actualRelativeNormalAutomorphism G p 0) =
      TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p 0
  rw [map_zero]

/-- The same actual zero image is preserved in both directions, using the
actual global inverse of T, not a new surface-identification hypothesis. -/
theorem actualRelativeNormalAutomorphismTotal_zero_iff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q : ActualNormalTotalSpace G,
      actualRelativeNormalAutomorphismTotal G q ∈ actualNormalZeroImage G ↔
        q ∈ actualNormalZeroImage G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    apply (actualRelativeNormalAutomorphismHomeomorph G).injective
    change actualRelativeNormalAutomorphismTotal G
      (zeroSection (Model 2) (ActualNormalQuotient G) p) =
        actualRelativeNormalAutomorphismTotal G q
    rw [actualRelativeNormalAutomorphismTotal_zero G p]
    exact hp
  · rintro ⟨p, rfl⟩
    exact ⟨p, (actualRelativeNormalAutomorphismTotal_zero G p).symm⟩

/-- The actual new adapted chart with T explicitly in its forward map.
All four maps have their original actual smooth inverse suppliers. -/
def actualRelativeGaugedNormalChart (G : Geometry d) (p : Surface d) :
    AdaptedNormalChart G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let c := actualNormalBundleExtendedChart G p
  let E := actualRelativeNormalHomeomorph G
  let H := (actualRelativeNormalAutomorphismHomeomorph G).toOpenPartialHomeomorph
  let a := originalFourCoordinateSplit.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hH : ContMDiff IN IN ∞ H := actualRelativeNormalAutomorphismTotal_contMDiff G
  have hHinv : ContMDiff IN IN ∞ H.symm :=
    actualRelativeNormalAutomorphismInverseTotal_contMDiff G
  have hA : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, EM) ∞ originalFourCoordinateSplit :=
    originalFourCoordinateSplit.contDiff.contMDiff
  have hAinv : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, Model 4) ∞ originalFourCoordinateSplit.symm :=
    originalFourCoordinateSplit.symm.contDiff.contMDiff
  refine {
    chart := a.trans (c.symm.trans (H.trans E))
    smooth := ?_
    smooth_inverse := ?_
    surface_iff := ?_
  }
  · have hmiddle : ContMDiffOn 𝓘(ℝ, EM) (𝓡 4) ∞ (E ∘ H ∘ c.symm)
        (c.target ∩ c.symm ⁻¹' (H.source ∩ H ⁻¹' E.source)) :=
      hsm.comp
        ((hH.comp_contMDiffOn (actualNormalBundleExtendedChart_smooth_inverse G p)).mono
          inter_subset_left) (fun z hz => hz.2.2)
    exact hmiddle.comp hA.contMDiffOn (fun z hz => hz.2)
  · have hmiddle : ContMDiffOn (𝓡 4) 𝓘(ℝ, EM) ∞ (c ∘ H.symm ∘ E.symm)
        ((E.target ∩ E.symm ⁻¹' H.target) ∩ (H.symm ∘ E.symm) ⁻¹' c.source) :=
      (actualNormalBundleExtendedChart_smooth G p).comp
        ((hHinv.comp_contMDiffOn hinv).mono (fun z hz => hz.1.1)) inter_subset_right
    exact (hAinv.comp_contMDiffOn hmiddle).mono inter_subset_left
  · intro z hz
    change E (actualRelativeNormalAutomorphismTotal G
      (c.symm (originalFourCoordinateSplit z))) ∈ range (surfaceMap d) ↔
        z 2 = 0 ∧ z 3 = 0
    have hct : originalFourCoordinateSplit z ∈ c.target := hz.2.1
    have hEs : actualRelativeNormalAutomorphismTotal G
        (c.symm (originalFourCoordinateSplit z)) ∈ E.source := hz.2.2.2
    rw [hsurface _ hEs, actualRelativeNormalAutomorphismTotal_zero_iff G]
    rw [actualNormalBundleExtendedChart_zero_iff G p _ (c.map_target hct), c.right_inv hct]
    exact originalFourCoordinateSplit_normal_zero_iff z

/-- Full literal formula. This does not assert that every model point lies
in a chart source, or that the T-gauged chart equals the old chart. -/
theorem actualRelativeGaugedNormalChart_formula (G : Geometry d) (p : Surface d)
    (z : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualRelativeGaugedNormalChart G p).chart z =
      relativeLiftNormalMap G (actualRelativeNormalAutomorphismTotal G
        ((actualNormalBundleExtendedChart G p).symm (originalFourCoordinateSplit z))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change actualRelativeNormalHomeomorph G (actualRelativeNormalAutomorphismTotal G
    ((actualNormalBundleExtendedChart G p).symm (originalFourCoordinateSplit z))) = _
  rw [(actualRelativeNormalHomeomorph_properties G).1]

/-- Exact source: the original bundle-chart inverse must exist and its
actual T-image must lie in the unchanged F_L realization source. -/
theorem actualRelativeGaugedNormalChart_source_iff (G : Geometry d) (p : Surface d)
    (z : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    z ∈ (actualRelativeGaugedNormalChart G p).chart.source ↔
      originalFourCoordinateSplit z ∈ (actualNormalBundleExtendedChart G p).target ∧
      actualRelativeNormalAutomorphismTotal G
        ((actualNormalBundleExtendedChart G p).symm (originalFourCoordinateSplit z)) ∈
          (actualRelativeNormalHomeomorph G).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change (True ∧ originalFourCoordinateSplit z ∈ (actualNormalBundleExtendedChart G p).target ∧
      True ∧ actualRelativeNormalAutomorphismTotal G
        ((actualNormalBundleExtendedChart G p).symm (originalFourCoordinateSplit z)) ∈
          (actualRelativeNormalHomeomorph G).source) ↔ _
  simp only [true_and]

/-- Every new target remains inside the SAME existing realization target. -/
theorem actualRelativeGaugedNormalChart_target_subset_realization (G : Geometry d)
    (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualRelativeGaugedNormalChart G p).chart.target ⊆
      (actualRelativeNormalHomeomorph G).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  exact hx.1.1.1

/-- Every original surface point is covered by its own T-gauged chart. -/
theorem actualRelativeGaugedNormalChart_cover (G : Geometry d) (p : Surface d) :
    surfaceMap d p ∈ (actualRelativeGaugedNormalChart G p).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let c := actualNormalBundleExtendedChart G p
  let E := actualRelativeNormalHomeomorph G
  let q := zeroSection (Model 2) (ActualNormalQuotient G) p
  let z := originalFourCoordinateSplit.symm (c q)
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hTq : actualRelativeNormalAutomorphismTotal G q = q :=
    actualRelativeNormalAutomorphismTotal_zero G p
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hz : z ∈ (actualRelativeGaugedNormalChart G p).chart.source := by
    apply (actualRelativeGaugedNormalChart_source_iff G p z).mpr
    constructor
    · change originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c q)) ∈ c.target
      rw [originalFourCoordinateSplit.apply_symm_apply]
      exact c.map_source hq
    · change actualRelativeNormalAutomorphismTotal G
        (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c q)))) ∈ E.source
      rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hq, hTq]
      exact (hzero p).1
  have hvalue : (actualRelativeGaugedNormalChart G p).chart z = surfaceMap d p := by
    change E (actualRelativeNormalAutomorphismTotal G
      (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c q))))) = _
    rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hq, hTq]
    exact (hzero p).2
  rw [← hvalue]
  exact (actualRelativeGaugedNormalChart G p).chart.map_source hz

/-- The new family covers the ENTIRE unchanged realization target. For an
actual realization point q the original bundle chart is centered at the
base of T inverse q, which is its literal unchanged original base. -/
theorem actualRelativeGaugedNormalChart_cover_realization (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ x ∈ (actualRelativeNormalHomeomorph G).target,
      ∃ p : Surface d, x ∈ (actualRelativeGaugedNormalChart G p).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  let E := actualRelativeNormalHomeomorph G
  let T := actualRelativeNormalAutomorphismHomeomorph G
  let q := E.symm x
  let r := T.symm q
  let c := actualNormalBundleExtendedChart G r.proj
  let z := originalFourCoordinateSplit.symm (c r)
  have hrc : r ∈ c.source := (actualBundleChart_source_iff G r.proj r).mpr
    ⟨givenNormalizedNormalCharts_cover G r.proj, mem_extChartAt_source r.proj⟩
  have hTr : actualRelativeNormalAutomorphismTotal G r = q := T.apply_symm_apply q
  have hz : z ∈ (actualRelativeGaugedNormalChart G r.proj).chart.source := by
    apply (actualRelativeGaugedNormalChart_source_iff G r.proj z).mpr
    constructor
    · change originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r)) ∈ c.target
      rw [originalFourCoordinateSplit.apply_symm_apply]
      exact c.map_source hrc
    · change actualRelativeNormalAutomorphismTotal G
        (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r)))) ∈ E.source
      rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hrc, hTr]
      exact E.map_target hx
  have hvalue : (actualRelativeGaugedNormalChart G r.proj).chart z = x := by
    change E (actualRelativeNormalAutomorphismTotal G
      (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c r))))) = x
    rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hrc, hTr]
    exact E.right_inv hx
  refine ⟨r.proj, ?_⟩
  rw [← hvalue]
  exact (actualRelativeGaugedNormalChart G r.proj).chart.map_source hz

/-- Every literal original tube point for the ORIGINAL open radius and the
WHOLE original EndTime, including zero, remains in this actual chart cover. -/
theorem actualRelativeGaugedNormalChart_cover_originalEnd (G : Geometry d)
    (side : Bool) (c : Circle) (t : EndTime) (v : N2)
    (hv : ‖v‖ < tubeRadius (endKnot (K := K) side)) :
    ∃ p : Surface d,
      originalEndWithZero d side (tubeMap (endKnot (K := K) side) (c, v), t) ∈
        (actualRelativeGaugedNormalChart G p).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let E := actualRelativeNormalHomeomorph G
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hq := hend side c t v hv
  apply actualRelativeGaugedNormalChart_cover_realization G
  rw [← hq.2]
  exact E.map_source hq.1

/-- Literal T times the preserved original quotient frame, at the SAME
original point. This full function identity carries no false domain claim. -/
theorem actualRelativeGaugedNormalChart_fiber_formula (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hb : p ∈ (extChartAt (𝓡 2) s).source) (v : Model 2),
      (actualRelativeGaugedNormalChart G s).chart
        (originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, v)) =
      relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (actualRelativeNormalAutomorphism G p
          (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v
  rw [actualRelativeGaugedNormalChart_formula, originalFourCoordinateSplit.apply_symm_apply,
    actualBundleChart_symm_fiber G s p hp hb v]
  rfl

/-- The exact same formula in the explicit new relative orthonormal frame.
No equality of the old and new chart differentials is asserted here. -/
theorem actualRelativeGaugedNormalChart_relativeFrame_formula (G : Geometry d)
    (s p : Surface d) (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hb : p ∈ (extChartAt (𝓡 2) s).source) (v : Model 2),
      (actualRelativeGaugedNormalChart G s).chart
        (originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, v)) =
      relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (actualRelativeNormalizedFrame G s p v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  intro hb v
  rw [actualRelativeGaugedNormalChart_fiber_formula G s p hp hb v]
  change relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
    (actualRelativeNormalAutomorphism G p
      (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v))) =
    relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
      (actualRelativeNormalAutomorphism G p ((actualNormalTrivialization G s).symmL ℝ p v)))
  rw [actualOriginalNormalizedFrame_eq_chartFrame G s p hp v]

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalCharts
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame -/
section

/-!
The actual normal differential of the separately named T-gauged charts.
The explicit fiber formula is converted into the literal original F_L
normal ray. Uniqueness of the actual derivative, in the existing preferred
ambient chart, identifies the new chart's ambient normal derivative with
L_p applied to the explicit new quotient frame T_p(oldFrame_p).

The quotient class of that actual derivative is consequently the same new
frame, and the explicit new relative metric is Euclidean on the actual new
chart quotient frame. Neither an arbitrary tangent type-copy nor equality
between old and new chart differentials is used. The actual G, Q topology,
F_L, base point and original derivative order remain fixed.

This candidate depends on unqualified T-gauged charts and the relative
metric candidate. Positive orientation, actual chart-transition laws,
end-flat connection, joint cone/product/Raw and final obligations remain.
No native result is claimed by the existence of this source.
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
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeActualNormalClosedZeroSection NativeActualNormalQuotientCoordinates
open NativeActualNormalizedNormalCharts NativeActualSurfaceCoordinateDerivative
open NativeActualNormalBundleCore
open NativeActualNormalMapDifferential
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeLiftNormalMap NativeActualRelativeNormalSmoothInverse
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalChartTransitions
open NativeActualRelativeAdaptedNormalFrame NativeActualRelativeQuotientLift
open NativeActualRelativeNormalMetric NativeActualRelativeGaugedNormalCharts

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_zero_source,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_zero_value,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_surface_target_iff,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_surface_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_affine_fiber_formula,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_normalLinearMap,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_frame_eq_relativeLift,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_frame_class,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_quotientEquiv_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame.actualRelativeGaugedChart_quotient_metric
  ] do
    if env.contains name then
      throwError "Actual relative gauged-normal-frame declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "EM" => (Model 2 × Model 2)

/-- The literal zero coordinate belongs to the new chart at every original
covered surface point. T fixes this exact zero point. -/
theorem actualRelativeGaugedChart_zero_source (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ hb : p ∈ (extChartAt (𝓡 2) s).source,
      originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, 0) ∈
        (actualRelativeGaugedNormalChart G s).chart.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb
  let c := actualNormalBundleExtendedChart G s
  let E := actualRelativeNormalHomeomorph G
  let q := zeroSection (Model 2) (ActualNormalQuotient G) p
  have hq : q ∈ c.source := (actualBundleChart_source_iff G s q).mpr ⟨hp, hb⟩
  have hc : c q = (extChartAt (𝓡 2) s p, 0) := by
    change actualNormalBundleExtendedChart G s
      (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p 0) = _
    simpa only [map_zero] using actualBundleChart_fiber_apply G s p hp hb 0
  have ht : (extChartAt (𝓡 2) s p, (0 : Model 2)) ∈ c.target := by
    rw [← hc]
    exact c.map_source hq
  rcases actualRelativeNormalHomeomorph_properties G with
    ⟨hfun, hS, hD, hReg, hF, hI, hsurface, hzero, hend⟩
  rw [actualRelativeGaugedNormalChart_source_iff,
    originalFourCoordinateSplit.apply_symm_apply]
  refine ⟨ht, ?_⟩
  rw [actualBundleChart_symm_fiber G s p hp hb 0, map_zero]
  change actualRelativeNormalAutomorphismTotal G
    (zeroSection (Model 2) (ActualNormalQuotient G) p) ∈ E.source
  rw [actualRelativeNormalAutomorphismTotal_zero G p]
  exact (hzero p).1

/-- The value of this zero is the SAME original embedded surface point. -/
theorem actualRelativeGaugedChart_zero_value (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ hb : p ∈ (extChartAt (𝓡 2) s).source,
      (actualRelativeGaugedNormalChart G s).chart
        (originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, 0)) = surfaceMap d p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb
  rw [actualRelativeGaugedNormalChart_fiber_formula G s p hp hb 0, map_zero, map_zero]
  exact relativeLiftNormalMap_zero G p

/-- Exact original surface coverage domain. The actual E and T inverse
identities identify the inverse point with the literal zero over p. -/
theorem actualRelativeGaugedChart_surface_target_iff (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target ↔
      p ∈ normalizedBaseSet G s ∧ p ∈ (extChartAt (𝓡 2) s).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := (actualRelativeGaugedNormalChart G s).chart
  let c := actualNormalBundleExtendedChart G s
  let E := actualRelativeNormalHomeomorph G
  let T := actualRelativeNormalAutomorphismHomeomorph G
  let q := zeroSection (Model 2) (ActualNormalQuotient G) p
  rcases actualRelativeNormalHomeomorph_properties G with
    ⟨hfun, hS, hD, hReg, hF, hI, hsurface, hzero, hend⟩
  constructor
  · intro hp
    have he : E.symm (surfaceMap d p) = q := by
      rw [← (hzero p).2]
      exact E.left_inv (hzero p).1
    have ht : T.symm q = q := by
      apply T.injective
      rw [T.apply_symm_apply]
      exact (actualRelativeNormalAutomorphismTotal_zero G p).symm
    have hcs : T.symm (E.symm (surfaceMap d p)) ∈ c.source := hp.1.2
    rw [he, ht] at hcs
    exact (actualBundleChart_source_iff G s q).mp hcs
  · rintro ⟨hp, hb⟩
    rw [← actualRelativeGaugedChart_zero_value G s p hp hb]
    exact C.map_source (actualRelativeGaugedChart_zero_source G s p hp hb)

theorem actualRelativeGaugedChart_surface_coordinates (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target,
      surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p =
        originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp
  rcases (actualRelativeGaugedChart_surface_target_iff G s p).mp hp with ⟨ho, hb⟩
  change (actualRelativeGaugedNormalChart G s).chart.symm (surfaceMap d p) = _
  rw [← actualRelativeGaugedChart_zero_value G s p ho hb]
  exact (actualRelativeGaugedNormalChart G s).chart.left_inv
    (actualRelativeGaugedChart_zero_source G s p ho hb)

theorem actualRelativeGaugedChart_affine_fiber_formula (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hb : p ∈ (extChartAt (𝓡 2) s).source) (v : Model 2) (t : ℝ),
      (actualRelativeGaugedNormalChart G s).chart
        (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p +
          t • normalInclusion v) =
      relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (t • actualRelativeNormalizedFrame G s p v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v t
  have hnew := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hp, hb⟩
  have hcoords : originalFourCoordinateSplit
      (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
      (extChartAt (𝓡 2) s p, (0 : Model 2)) := by
    rw [actualRelativeGaugedChart_surface_coordinates G s p hnew,
      originalFourCoordinateSplit.apply_symm_apply]
  have he : surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p +
        t • normalInclusion v =
      originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, t • v) := by
    apply originalFourCoordinateSplit.injective
    rw [map_add, map_smul, hcoords, originalFourCoordinateSplit_normalInclusion,
      originalFourCoordinateSplit.apply_symm_apply]
    simp
  rw [he, actualRelativeGaugedNormalChart_relativeFrame_formula G s p hp hb, map_smul]

theorem actualRelativeGaugedChart_normalLinearMap (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hb : p ∈ (extChartAt (𝓡 2) s).source) (v : Model 2),
      chartNormalLinearMap G (actualRelativeGaugedNormalChart G s) p
          ((actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hp, hb⟩) v =
        actualRelativeQuotientLift G p
          (actualRelativeNormalizedFrame G s p v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v
  let C := actualRelativeGaugedNormalChart G s
  let z := surfaceCoordinates G C p
  let a := surfaceMap d p
  let T : Model 4 → Model 4 := extChartAt (𝓡 4) a ∘ C.chart
  let eT := preferredChartEquiv (𝓡 4) a
  have hnew : a ∈ C.chart.target := (actualRelativeGaugedChart_surface_target_iff G s p).mpr ⟨hp, hb⟩
  have hpoint : C.chart z = a := C.chart.right_inv hnew
  have hC : ContMDiffAt 𝓘(ℝ, Model 4) (𝓡 4) ∞ C.chart z :=
    C.smooth.contMDiffAt (C.chart.open_source.mem_nhds (C.chart.map_target hnew))
  have hA : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) a) (C.chart z) := by
    rw [hpoint]
    exact contMDiffAt_extChartAt
  have hT : ContDiffAt ℝ ∞ T z := (hA.comp z hC).contDiffAt
  have hline : HasDerivAt (fun t : ℝ => z + t • normalInclusion v) (normalInclusion v) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) z).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (normalInclusion v))
    change HasDerivAt (fun t : ℝ => z + t • normalInclusion v)
      ((0 : Model 4) + (1 : ℝ) • normalInclusion v) (0 : ℝ) at h
    simpa only [zero_add, one_smul] using h
  have hDline : HasDerivAt (fun t : ℝ => T (z + t • normalInclusion v))
      (fderiv ℝ T z (normalInclusion v)) 0 := by
    simpa only [Function.comp_def] using
      (hT.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp)
  have he : (fun t : ℝ => T (z + t • normalInclusion v)) =
      (fun t : ℝ => extChartAt (𝓡 4) a
        (relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
          (t • actualRelativeNormalizedFrame G s p v)))) := by
    funext t
    change extChartAt (𝓡 4) a (C.chart (z + t • normalInclusion v)) = _
    rw [actualRelativeGaugedChart_affine_fiber_formula G s p hp hb v t]
  have hray := relativeLiftNormalMap_ray_hasDerivAt G p
    (actualRelativeNormalizedFrame G s p v)
  rw [← he] at hray
  have hrate : tangentCoordChange (𝓡 4) a a a
      (actualRelativeQuotientLift G p
        (actualRelativeNormalizedFrame G s p v)) =
      eT (actualRelativeQuotientLift G p
        (actualRelativeNormalizedFrame G s p v)) := by rfl
  rw [hrate] at hray
  have hsame := hDline.unique hray
  apply eT.injective
  change eT (chartDifferentialEquiv G C p hnew (normalInclusion v)) = _
  rw [chartDifferentialEquiv_preferred_fderiv]
  exact hsame

/-- Actual ambient normal vectors of the new chart, obtained from its
actual derivative; the old chart's normal vector is not substituted. -/
theorem actualRelativeGaugedChart_frame_eq_relativeLift (G : Geometry d)
    (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target) (i : Fin 2),
      chartNormalFrame G (actualRelativeGaugedNormalChart G s) p i =
        actualRelativeQuotientLift G p
          (actualRelativeNormalizedFrame G s p (EuclideanSpace.basisFun (Fin 2) ℝ i)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp i
  rcases (actualRelativeGaugedChart_surface_target_iff G s p).mp hp with ⟨ho, hb⟩
  have h := actualRelativeGaugedChart_normalLinearMap G s p ho hb
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [chartNormalLinearMap_basis] at h
  exact h

/-- The actual derivative's ORIGINAL quotient class is exactly the new
relative frame vector, by the already constructed actual lift's class law. -/
theorem actualRelativeGaugedChart_frame_class (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target) (i : Fin 2),
      (actualSurfaceTangentRange G p).mkQ
          (chartNormalFrame G (actualRelativeGaugedNormalChart G s) p i) =
        actualRelativeNormalizedFrame G s p (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp i
  rw [actualRelativeGaugedChart_frame_eq_relativeLift G s p hp i]
  exact actualRelativeQuotientLift_class G p
    (actualRelativeNormalizedFrame G s p (EuclideanSpace.basisFun (Fin 2) ℝ i))

/-- The whole actual chart quotient equivalence equals the new frame on
EVERY original normal model vector, by equality on the original basis. -/
theorem actualRelativeGaugedChart_quotientEquiv_apply (G : Geometry d)
    (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target)
      (v : Model 2),
      chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G s) p hp v =
        actualRelativeNormalizedFrame G s p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp v
  have he : (chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G s) p hp).toLinearMap =
      (actualRelativeNormalizedFrame G s p).toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
    intro i
    change chartNormalQuotientBasis G (actualRelativeGaugedNormalChart G s) p hp i =
      actualRelativeNormalizedFrame G s p (EuclideanSpace.basisFun (Fin 2) ℝ i)
    rw [chartNormalQuotientBasis_eq_original]
    exact actualRelativeGaugedChart_frame_class G s p hp i
  exact congrArg (fun f : Model 2 →ₗ[ℝ] ActualNormalQuotient G p => f v) he

/-- The explicit NEW metric is Euclidean on the actual NEW chart's normal
quotient differential. This is not an ambient cone tensor construction. -/
theorem actualRelativeGaugedChart_quotient_metric (G : Geometry d)
    (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target)
      (u v : Model 2),
      actualRelativeNormalMetric G p
        (chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G s) p hp u)
        (chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G s) p hp v) =
          inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp u v
  rw [actualRelativeGaugedChart_quotientEquiv_apply G s p hp u,
    actualRelativeGaugedChart_quotientEquiv_apply G s p hp v]
  exact actualRelativeNormalizedFrame_pairing G s p
    ((actualRelativeGaugedChart_surface_target_iff G s p).mp hp).1 u v

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalFrame
end

end

/- Frozen original body 03: KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition -/
section

/-!
Actual full off-axis transitions and the original plus-sign connection law
for the explicitly T-gauged normal charts of the SAME F_L.

On an actual ambient overlap, injectivity of the unchanged F_L realization
first equates T(q_s) and T(q_t), and the actual global T homeomorphism then
equates the original quotient total points. Thus the entire off-axis
transition is the original preferred base transition and the old quotient
coordinate change at that same base point. No fiber domain is enlarged.

At a surface point, the ACTUAL chart differential has quotient frame T times
the old frame. Cancellation of the same T proves the actual quotient change,
which the existing genuine derivative theorem identifies with the literal
normalTransition. The actual kappa base square and its full derivatives then
prove the original plus-sign connection identity for the actual new charts.
No equality of old and new quotient frames or chart differentials is used.

The one-form below is the existing actual kappa pullback on its genuine
preferred base domain. An end-flat correction and whole-model extension
remain separate. The original radius, time including zero, signs, derivative
order, surface point, normal quotient topology, and F_L are unchanged.
This source is an unexecuted candidate. Its 21-root chart owner and the
relative metric have not yet completed all genuine parent gates.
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
open NativeGivenGeometryAdaptedCharts NativeActualSurfaceCoordinateDerivative
open NativeActualSurfaceOrientationCoefficient NativeActualNormalQuotientCoordinates
open NativeActualNormalChartGauge NativeActualNormalGramSmooth
open NativeActualNormalGramNormalizer NativeActualNormalizedNormalCharts
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativeActualNormalBundleCore NativeActualNormalConnectionCocycle
open NativeActualLocalNormalConnection NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeLiftNormalMap NativeActualRelativeNormalSmoothInverse
open NativeActualRelativeAdaptedNormalCharts NativeActualRelativeNormalChartTransitions
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalConnectionTransition
open NativeActualRelativeNormalMetric NativeActualRelativeGaugedNormalCharts
open NativeActualRelativeGaugedNormalFrame

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChartNormalPoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChartNormalPoint_mem_sources,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_overlap_normalPoint,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedNormalChart_transition_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedNormalChart_transition_formula,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_source_base_mem_preferredDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_surface_baseCoordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_axis_source_iff_preferredDomain,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_axis_point,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_quotientChange,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_normalTransition_at_surface,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.preferredNormalBaseMap_gauged_surface_coordinates,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_overlap_original,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_normalTransition_pullback,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_baseTransition_preferred,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.preferredNormalBaseMap_gauged_baseTransition_commute,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.actualRelativeGaugedChart_normalTransition_fderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.preferredNormalBaseMap_gauged_baseTransition_fderiv,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition.preferredNormalConnectionPullback_gauged_transition
  ] do
    if env.contains name then
      throwError "Actual T-gauged normal transition declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition

variable {K : Representative} {d : ImmersedDisk K}

def actualRelativeGaugedChartNormalPoint (G : Geometry d) (s : Surface d) (z : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact (actualNormalBundleExtendedChart G s).symm (originalFourCoordinateSplit z)

theorem actualRelativeGaugedChartNormalPoint_mem_sources (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ z ∈ (actualRelativeGaugedNormalChart G s).chart.source,
      actualRelativeGaugedChartNormalPoint G s z ∈ (actualNormalBundleExtendedChart G s).source ∧
      actualRelativeNormalAutomorphismTotal G (actualRelativeGaugedChartNormalPoint G s z) ∈
        (actualRelativeNormalHomeomorph G).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz
  have hsource := (actualRelativeGaugedNormalChart_source_iff G s z).mp hz
  exact ⟨(actualNormalBundleExtendedChart G s).map_target hsource.1, hsource.2⟩

theorem actualRelativeGaugedChart_overlap_normalPoint (G : Geometry d) (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (z : Model 4) (_hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source)
      (_hzt : (actualRelativeGaugedNormalChart G s).chart z ∈
        (actualRelativeGaugedNormalChart G t).chart.target),
      actualRelativeGaugedChartNormalPoint G t
        ((actualRelativeGaugedNormalChart G t).chart.symm
          ((actualRelativeGaugedNormalChart G s).chart z)) =
        actualRelativeGaugedChartNormalPoint G s z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz hzt
  let Cs := (actualRelativeGaugedNormalChart G s).chart
  let Ct := (actualRelativeGaugedNormalChart G t).chart
  let w := Ct.symm (Cs z)
  have hw : w ∈ Ct.source := Ct.map_target hzt
  have hs := actualRelativeGaugedChartNormalPoint_mem_sources G s z hz
  have ht := actualRelativeGaugedChartNormalPoint_mem_sources G t w hw
  apply (actualRelativeNormalAutomorphismHomeomorph G).injective
  apply (actualRelativeNormalHomeomorph G).injOn ht.2 hs.2
  change Ct w = Cs z
  exact Ct.right_inv hzt

theorem actualRelativeGaugedNormalChart_transition_coordinates (G : Geometry d)
    (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (z : Model 4) (_hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source)
      (_hzt : (actualRelativeGaugedNormalChart G s).chart z ∈
        (actualRelativeGaugedNormalChart G t).chart.target),
      originalFourCoordinateSplit
        ((actualRelativeGaugedNormalChart G t).chart.symm
          ((actualRelativeGaugedNormalChart G s).chart z)) =
        (extChartAt (𝓡 2) t ((extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1),
          normalizedCoordChange G s t
            ((extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1)
            (originalFourCoordinateSplit z).2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz hzt
  let Cs := (actualRelativeGaugedNormalChart G s).chart
  let Ct := (actualRelativeGaugedNormalChart G t).chart
  let cs := actualNormalBundleExtendedChart G s
  let ct := actualNormalBundleExtendedChart G t
  let w := Ct.symm (Cs z)
  let q := actualRelativeGaugedChartNormalPoint G s z
  have hw : w ∈ Ct.source := Ct.map_target hzt
  have hs := actualRelativeGaugedChartNormalPoint_mem_sources G s z hz
  have ht := actualRelativeGaugedChartNormalPoint_mem_sources G t w hw
  have heq : actualRelativeGaugedChartNormalPoint G t w = q :=
    actualRelativeGaugedChart_overlap_normalPoint G s t z hz hzt
  have hqt : q ∈ ct.source := by
    rw [← heq]
    exact ht.1
  have hcs : cs q = originalFourCoordinateSplit z := cs.right_inv hz.2.1
  have hct : ct q = originalFourCoordinateSplit w := by
    rw [← heq]
    exact ct.right_inv hw.2.1
  have hbase : q.proj = (extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1 :=
    actualBundleChart_symm_proj G s _ hz.2.1
  calc
    originalFourCoordinateSplit w = ct q := hct.symm
    _ = (extChartAt (𝓡 2) t q.proj,
        normalizedCoordChange G s t q.proj (cs q).2) :=
      actualBundleChart_transition G s t q ⟨hs.1, hqt⟩
    _ = (extChartAt (𝓡 2) t ((extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1),
        normalizedCoordChange G s t
          ((extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1)
          (originalFourCoordinateSplit z).2) := by rw [hbase, hcs]

theorem actualRelativeGaugedNormalChart_transition_formula (G : Geometry d)
    (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (z : Model 4) (_hz : z ∈ (actualRelativeGaugedNormalChart G s).chart.source)
      (_hzt : (actualRelativeGaugedNormalChart G s).chart z ∈
        (actualRelativeGaugedNormalChart G t).chart.target),
      (actualRelativeGaugedNormalChart G t).chart.symm
        ((actualRelativeGaugedNormalChart G s).chart z) =
        originalFourCoordinateSplit.symm
          (extChartAt (𝓡 2) t ((extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1),
            normalizedCoordChange G s t
              ((extChartAt (𝓡 2) s).symm (originalFourCoordinateSplit z).1)
              (originalFourCoordinateSplit z).2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz hzt
  apply originalFourCoordinateSplit.injective
  rw [originalFourCoordinateSplit.apply_symm_apply]
  exact actualRelativeGaugedNormalChart_transition_coordinates G s t z hz hzt

theorem actualRelativeGaugedChart_source_base_mem_preferredDomain (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ z ∈ (actualRelativeGaugedNormalChart G s).chart.source,
      (originalFourCoordinateSplit z).1 ∈ preferredNormalBaseDomain G s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz
  have htarget : originalFourCoordinateSplit z ∈
      (actualNormalBundleExtendedChart G s).target := hz.2.1
  rw [actualBundleChart_target_preferredDomain G s] at htarget
  exact htarget.1

theorem actualRelativeGaugedChart_surface_baseCoordinates (G : Geometry d)
    (s p : Surface d)
    (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target) :
    baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
      fixedSurfaceChart G s p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
    extChartAt (𝓡 2) s p
  rw [actualRelativeGaugedChart_surface_coordinates G s p hp,
    baseCoordinates_eq_coordinateSplit_fst, ← KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalFrame.originalFourCoordinateSplit_eq_orderedSplit,
    originalFourCoordinateSplit.apply_symm_apply]

theorem actualRelativeGaugedChart_axis_source_iff_preferredDomain (G : Geometry d)
    (s : Surface d) (y : Model 2) :
    axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source ↔
      y ∈ preferredNormalBaseDomain G s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  constructor
  · intro hy
    simpa only [originalFourCoordinateSplit_axisCoordinates] using
      actualRelativeGaugedChart_source_base_mem_preferredDomain G s (axisCoordinates y) hy
  · intro hy
    let p := (fixedSurfaceChart G s).symm y
    have hp : p ∈ normalizedBaseSet G s := hy.2
    have hb : p ∈ (extChartAt (𝓡 2) s).source :=
      (fixedSurfaceChart G s).map_target hy.1
    have hxy : originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, 0) =
        axisCoordinates y := by
      apply originalFourCoordinateSplit.injective
      rw [originalFourCoordinateSplit.apply_symm_apply,
        originalFourCoordinateSplit_axisCoordinates]
      have he : extChartAt (𝓡 2) s p = y := (fixedSurfaceChart G s).right_inv hy.1
      rw [he]
    rw [← hxy]
    exact actualRelativeGaugedChart_zero_source G s p hp hb

theorem actualRelativeGaugedChart_axis_point (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) =
      surfaceMap d ((fixedSurfaceChart G s).symm y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p := (fixedSurfaceChart G s).symm y
  have hp : p ∈ normalizedBaseSet G s := hy.2
  have hb : p ∈ (extChartAt (𝓡 2) s).source :=
    (fixedSurfaceChart G s).map_target hy.1
  have hxy : axisCoordinates y =
      originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, 0) := by
    apply originalFourCoordinateSplit.injective
    rw [originalFourCoordinateSplit_axisCoordinates,
      originalFourCoordinateSplit.apply_symm_apply]
    have he : extChartAt (𝓡 2) s p = y := (fixedSurfaceChart G s).right_inv hy.1
    rw [he]
  rw [hxy]
  exact actualRelativeGaugedChart_zero_value G s p hp hb

/-- The ACTUAL new quotient change cancels the same T at the same original
point. New quotient frames are T times old frames; they are not identified
with the old frames themselves. The transition direction is s to t. -/
theorem actualRelativeGaugedChart_quotientChange (G : Geometry d)
    (s t p : Surface d)
    (hs : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target)
    (ht : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target)
    (v : Model 2) :
    chartNormalQuotientChange G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) p hs ht v =
      normalizedCoordChange G s t p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hsold := ((actualRelativeGaugedChart_surface_target_iff G s p).mp hs).1
  have htold := ((actualRelativeGaugedChart_surface_target_iff G t p).mp ht).1
  change (chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G t) p ht).symm
      (chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G s) p hs v) = _
  apply (chartNormalQuotientEquiv G (actualRelativeGaugedNormalChart G t) p ht).injective
  rw [LinearEquiv.apply_symm_apply,
    actualRelativeGaugedChart_quotientEquiv_apply G s p hs v,
    actualRelativeGaugedChart_quotientEquiv_apply G t p ht]
  exact (actualRelativeNormalizedFrame_transition G s t p ⟨hsold, htold⟩ v).symm

theorem actualRelativeGaugedChart_normalTransition_at_surface (G : Geometry d)
    (s t p : Surface d)
    (hs : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target)
    (ht : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target) :
    normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t)
        (baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p)) =
      normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
        (baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s) p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  apply ContinuousLinearMap.ext
  intro v
  rw [← chartNormalQuotientChange_eq_original G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t) p hs ht v,
    actualRelativeGaugedChart_quotientChange G s t p hs ht v]
  rfl

theorem preferredNormalBaseMap_gauged_surface_coordinates (G : Geometry d)
    (s p : Surface d)
    (hp : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target) :
    preferredNormalBaseMap G s
        (baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p)) =
      baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := ((actualRelativeGaugedChart_surface_target_iff G s p).mp hp).2
  rw [actualRelativeGaugedChart_surface_baseCoordinates G s p hp]
  change baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s)
    ((fixedSurfaceChart G s).symm (fixedSurfaceChart G s p))) = _
  rw [(fixedSurfaceChart G s).left_inv hb]

theorem actualRelativeGaugedChart_overlap_original (G : Geometry d) (s t : Surface d)
    (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    axisCoordinates (preferredNormalBaseMap G s y) ∈
        (givenNormalizedNormalCharts G s).chart.source ∧
      (givenNormalizedNormalCharts G s).chart (axisCoordinates (preferredNormalBaseMap G s y)) ∈
        (givenNormalizedNormalCharts G t).chart.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy
  refine ⟨preferredNormalBaseMap_mem_axisDomain G s y hb, ?_⟩
  rw [preferredNormalBaseMap_axis_point G s y hb]
  have ht : surfaceMap d ((fixedSurfaceChart G s).symm y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s y hb] at hyt
  exact ((actualRelativeGaugedChart_surface_target_iff G t _).mp ht).1

theorem actualRelativeGaugedChart_normalTransition_pullback (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) y =
      normalTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
        (preferredNormalBaseMap G s y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy
  let p := (fixedSurfaceChart G s).symm y
  have hps : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target := by
    rw [← actualRelativeGaugedChart_axis_point G s y hb]
    exact (actualRelativeGaugedNormalChart G s).chart.map_source hy
  have hpt : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s y hb] at hyt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
      y := by
    rw [actualRelativeGaugedChart_surface_baseCoordinates G s p hps]
    exact (fixedSurfaceChart G s).right_inv hb.1
  rw [← hbase, actualRelativeGaugedChart_normalTransition_at_surface G s t p hps hpt,
    preferredNormalBaseMap_gauged_surface_coordinates G s p hps]

theorem actualRelativeGaugedChart_baseTransition_preferred (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    baseTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) y =
      fixedSurfaceChart G t ((fixedSurfaceChart G s).symm y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy
  let p := (fixedSurfaceChart G s).symm y
  have hps : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target := by
    rw [← actualRelativeGaugedChart_axis_point G s y hb]
    exact (actualRelativeGaugedNormalChart G s).chart.map_source hy
  have hpt : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s y hb] at hyt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
      y := by
    rw [actualRelativeGaugedChart_surface_baseCoordinates G s p hps]
    exact (fixedSurfaceChart G s).right_inv hb.1
  calc
    baseTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) y =
        baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G t) p) := by
      rw [← hbase]
      exact baseTransition_at_surface G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) p hps
    _ = fixedSurfaceChart G t p := actualRelativeGaugedChart_surface_baseCoordinates G t p hpt

theorem preferredNormalBaseMap_gauged_baseTransition_commute (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    preferredNormalBaseMap G t
        (baseTransition G (actualRelativeGaugedNormalChart G s)
          (actualRelativeGaugedNormalChart G t) y) =
      baseTransition G (givenNormalizedNormalCharts G s) (givenNormalizedNormalCharts G t)
        (preferredNormalBaseMap G s y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy
  let p := (fixedSurfaceChart G s).symm y
  have hps : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G s).chart.target := by
    rw [← actualRelativeGaugedChart_axis_point G s y hb]
    exact (actualRelativeGaugedNormalChart G s).chart.map_source hy
  have hpt : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s y hb] at hyt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeGaugedNormalChart G s) p) =
      y := by
    rw [actualRelativeGaugedChart_surface_baseCoordinates G s p hps]
    exact (fixedSurfaceChart G s).right_inv hb.1
  have hpsold := ((actualRelativeGaugedChart_surface_target_iff G s p).mp hps).1
  rw [← hbase, baseTransition_at_surface G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t) p hps,
    preferredNormalBaseMap_gauged_surface_coordinates G t p hpt,
    preferredNormalBaseMap_gauged_surface_coordinates G s p hps,
    baseTransition_at_surface G (givenNormalizedNormalCharts G s)
      (givenNormalizedNormalCharts G t) p hpsold]

theorem actualRelativeGaugedChart_normalTransition_fderiv (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    fderiv ℝ (normalTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t)) y =
      (fderiv ℝ (normalTransition G (givenNormalizedNormalCharts G s)
          (givenNormalizedNormalCharts G t)) (preferredNormalBaseMap G s y)).comp
        (fderiv ℝ (preferredNormalBaseMap G s) y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let Co := givenNormalizedNormalCharts G s
  let Do := givenNormalizedNormalCharts G t
  have he : normalTransition G C D =ᶠ[𝓝 y]
      (normalTransition G Co Do ∘ preferredNormalBaseMap G s) := by
    filter_upwards [transition_overlap_eventually G C D y hy hyt] with z hz
    exact actualRelativeGaugedChart_normalTransition_pullback G s t z hz.1 hz.2
  have hold := actualRelativeGaugedChart_overlap_original G s t y hy hyt
  have hg : DifferentiableAt ℝ (normalTransition G Co Do) (preferredNormalBaseMap G s y) :=
    (normalTransition_smoothAt G Co Do (preferredNormalBaseMap G s y)
      hold.1 hold.2).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ (preferredNormalBaseMap G s) y :=
    (preferredNormalBaseMap_contDiffAt G s y
      ((actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy)).differentiableAt (by simp)
  have h : fderiv ℝ (normalTransition G C D) y =
      fderiv ℝ (normalTransition G Co Do ∘ preferredNormalBaseMap G s) y := he.fderiv_eq
  rw [fderiv_comp y hg hk] at h
  exact h

theorem preferredNormalBaseMap_gauged_baseTransition_fderiv (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    (fderiv ℝ (preferredNormalBaseMap G t)
        (baseTransition G (actualRelativeGaugedNormalChart G s)
          (actualRelativeGaugedNormalChart G t) y)).comp
        (fderiv ℝ (baseTransition G (actualRelativeGaugedNormalChart G s)
          (actualRelativeGaugedNormalChart G t)) y) =
      (fderiv ℝ (baseTransition G (givenNormalizedNormalCharts G s)
          (givenNormalizedNormalCharts G t)) (preferredNormalBaseMap G s y)).comp
        (fderiv ℝ (preferredNormalBaseMap G s) y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let Co := givenNormalizedNormalCharts G s
  let Do := givenNormalizedNormalCharts G t
  let b := baseTransition G C D
  let bo := baseTransition G Co Do
  have he : (preferredNormalBaseMap G t ∘ b) =ᶠ[𝓝 y]
      (bo ∘ preferredNormalBaseMap G s) := by
    filter_upwards [transition_overlap_eventually G C D y hy hyt] with z hz
    exact preferredNormalBaseMap_gauged_baseTransition_commute G s t z hz.1 hz.2
  have hold := actualRelativeGaugedChart_overlap_original G s t y hy hyt
  have hb : DifferentiableAt ℝ b y :=
    (baseTransition_smoothAt G C D y hy hyt).differentiableAt (by simp)
  have hbo : DifferentiableAt ℝ bo (preferredNormalBaseMap G s y) :=
    (baseTransition_smoothAt G Co Do (preferredNormalBaseMap G s y)
      hold.1 hold.2).differentiableAt (by simp)
  have hks : DifferentiableAt ℝ (preferredNormalBaseMap G s) y :=
    (preferredNormalBaseMap_contDiffAt G s y
      ((actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy)).differentiableAt (by simp)
  have htarget : b y ∈ preferredNormalBaseDomain G t :=
    (actualRelativeGaugedChart_axis_source_iff_preferredDomain G t (b y)).mp
      (baseTransition_overlap_source G C D y hy hyt)
  have hkt : DifferentiableAt ℝ (preferredNormalBaseMap G t) (b y) :=
    (preferredNormalBaseMap_contDiffAt G t (b y) htarget).differentiableAt (by simp)
  have h : fderiv ℝ (preferredNormalBaseMap G t ∘ b) y =
      fderiv ℝ (bo ∘ preferredNormalBaseMap G s) y := he.fderiv_eq
  rw [fderiv_comp y hkt hb, fderiv_comp y hbo hks] at h
  exact h

theorem preferredNormalConnectionPullback_gauged_transition (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    let g := normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    let b := baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    PositiveOrthogonal (g y) ∧ ∀ v w : Model 2,
      (fderiv ℝ g y v) w +
        preferredNormalConnectionPullback G t (b y) (fderiv ℝ b y v) •
          normalQuarterTurn (g y w) =
        preferredNormalConnectionPullback G s y v • g y (normalQuarterTurn w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hold := actualRelativeGaugedChart_overlap_original G s t y hy hyt
  have horiginal := localNormalConnection_original_transition G s t
    (preferredNormalBaseMap G s y) hold.1 hold.2
  refine ⟨?_, ?_⟩
  · rw [actualRelativeGaugedChart_normalTransition_pullback G s t y hy hyt]
    exact horiginal.1
  · intro v w
    have hbderiv := congrArg (fun D : Model 2 →L[ℝ] Model 2 => D v)
      (preferredNormalBaseMap_gauged_baseTransition_fderiv G s t y hy hyt)
    simp only [ContinuousLinearMap.comp_apply] at hbderiv
    simp only [actualRelativeGaugedChart_normalTransition_fderiv G s t y hy hyt,
      actualRelativeGaugedChart_normalTransition_pullback G s t y hy hyt,
      preferredNormalConnectionPullback_apply, ContinuousLinearMap.comp_apply]
    rw [preferredNormalBaseMap_gauged_baseTransition_commute G s t y hy hyt, hbderiv]
    exact horiginal.2 (fderiv ℝ (preferredNormalBaseMap G s) y v) w

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalTransition
end

end

/- Frozen original body 04: KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame -/
section

/-!
Actual relative unit frame on each ORIGINAL whole-seam surface domain.
Let e be the literal original tube-normal quotient map, H its preserved
OLD quotient Gram, N the actual positive normalizer, and T the explicit
same-quotient relative automorphism. The frame here is exactly T e N.
It is orthonormal for the explicit NEW metric on the entire original open
seam domain. On every original CLOSED end point, including time zero,
the already constructed identity T=e N inverse e inverse makes this frame
exactly e; it does not merely agree up to a new unproved gauge.

Both its joint total-space action and actual inverse coordinate are proved
smooth in the original normal quotient topology. The inverse is the literal
N inverse, original quotient coordinate, and T inverse composition. Fiberwise
continuity or invertibility is never substituted for joint smoothness.

This supplies an actual frame in which a future flat relative connection
can be constructed. It does not itself assert a connection, its orientation,
a support gluing result, or the final cone/product/Raw/Euler obligations.
Unexecuted candidate; all actual native and preservation gates remain.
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
open NativeActualNormalQuotientMetric NativeActualNormalQuotientBundle
open NativePositiveNormalGram NativePositiveNormalGramInterpolation
open NativeActualWholeSeamTubeCoordinates NativeOriginalEndMetricCutoff
open NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261026
open NativeActualWholeSeamQuotientLift NativeActualRelativeNormalEndAgreement
open NativeActualOriginalNormalMetricComparison NativeActualRelativeNormalMetric

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame_apply,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame_isInvertible,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame_pairing,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame_closedEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame_originalEnd,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrameTotal,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrameTotal_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitCoordinateTotal,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitCoordinateTotal_contMDiffOn,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitCoordinateTotal_frame,
    `KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame.actualRelativeSeamUnitFrame_coordinateTotal
  ] do
    if env.contains name then
      throwError "Actual relative end-unit-frame declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "ISN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, N2))

/-- Literal T e N in the SAME original quotient fiber. The full-point
formula is defined everywhere; smoothness/invertibility is claimed only on
its actual original whole-seam surface domain. -/
def actualRelativeSeamUnitFrame (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    N2 →L[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e : N2 →L[ℝ] ActualNormalQuotient G p :=
    { wholeSeamNormalQuotientMap G side p with
      cont := (actualSurfaceTangentRange G p).continuous_mkQ.comp
        (wholeSeamNormalVelocity G side (surfaceMap d p)).continuous }
  exact (actualRelativeNormalAutomorphism G p).comp
    (e.comp (normalizer (wholeSeamOriginalQuotientGram G side p)))

theorem actualRelativeSeamUnitFrame_apply (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : N2,
      actualRelativeSeamUnitFrame G side p v =
        actualRelativeNormalAutomorphism G p (wholeSeamNormalQuotientMap G side p
          (normalizer (wholeSeamOriginalQuotientGram G side p) v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rfl

/-- Invertibility uses the actual T, original quotient equivalence and
positive normalizer, all at the original point p. -/
theorem actualRelativeSeamUnitFrame_isInvertible (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualRelativeSeamUnitFrame G side p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e := wholeSeamNormalQuotientContinuousEquiv G side p hp
  let H := wholeSeamOriginalQuotientGram G side p
  have hN : (normalizer H).IsInvertible :=
    ⟨normalizerEquiv H (wholeSeamOriginalQuotientGram_symmetric G side p)
      (wholeSeamOriginalQuotientGram_positive G side p hp), rfl⟩
  change ((actualRelativeNormalAutomorphism G p).comp
    (e.toContinuousLinearMap.comp (normalizer H))).IsInvertible
  exact (actualRelativeNormalAutomorphism_isInvertible G p).comp
    ((ContinuousLinearMap.isInvertible_equiv (f := e)).comp hN)

/-- Orthonormality holds on the entire original open seam, including the
negative seam extension, for the explicit NEW metric. -/
theorem actualRelativeSeamUnitFrame_pairing (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : N2,
      actualRelativeNormalMetric G p (actualRelativeSeamUnitFrame G side p u)
        (actualRelativeSeamUnitFrame G side p v) = inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rw [actualRelativeSeamUnitFrame_apply, actualRelativeSeamUnitFrame_apply,
    actualRelativeNormalMetric_automorphism_pairing]
  exact wholeSeamOriginalQuotientGram_normalized_pairing G side p hp u v

/-- Exact original frame on the WHOLE original closed end. No new normal
vector, radius, point or time variable replaces the original ones. -/
theorem actualRelativeSeamUnitFrame_closedEnd (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : N2,
      actualRelativeSeamUnitFrame G side p v = wholeSeamNormalQuotientMap G side p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  have h := congrArg (actualRelativeNormalAutomorphism G p)
    (actualRelativeNormalAutomorphism_inverse_closedEnd_apply G side p hp v)
  rw [(actualRelativeNormalAutomorphism_isInvertible G p).self_apply_inverse] at h
  rw [actualRelativeSeamUnitFrame_apply]
  exact h.symm

/-- The literal originalEndQuotientVector, for EVERY original EndTime
including zero, is exactly this same smoothly extended unit frame. -/
theorem actualRelativeSeamUnitFrame_originalEnd (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : N2,
      actualRelativeSeamUnitFrame G side (originalEndSurfacePoint d side c t) v =
        originalEndQuotientVector G side c t v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  exact actualRelativeSeamUnitFrame_closedEnd G side
    (originalEndSurfacePoint d side c t) (originalEndSurfacePoint_mem_closed d side c t) v

/-- Joint action on the actual normal total space, with original base p. -/
def actualRelativeSeamUnitFrameTotal (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Surface d × N2 → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun z => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) z.1
    (actualRelativeSeamUnitFrame G side z.1 z.2)

/-- Joint smoothness from the original e total map, actual normalizer
smoothness, and actual T total smoothness; no fiberwise inference. -/
theorem actualRelativeSeamUnitFrameTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn ISN IN ∞ (actualRelativeSeamUnitFrameTotal G side)
      (wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let U := wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)
  let a : Surface d × N2 → Surface d × N2 :=
    fun z => (z.1, normalizer (wholeSeamOriginalQuotientGram G side z.1) z.2)
  have hN : ContMDiffOn ISN 𝓘(ℝ, N2 →L[ℝ] N2) ∞
      (fun z : Surface d × N2 => normalizer (wholeSeamOriginalQuotientGram G side z.1)) U :=
    (wholeSeamOriginalNormalizer_contMDiffOn G side).comp contMDiffOn_fst (fun z hz => hz.1)
  have ha : ContMDiffOn ISN ISN ∞ a U :=
    contMDiffOn_fst.prodMk (hN.clm_apply contMDiffOn_snd)
  have hmap : MapsTo a U U := fun z hz => ⟨hz.1, mem_univ _⟩
  change ContMDiffOn ISN IN ∞
    (actualRelativeNormalAutomorphismTotal G ∘ wholeSeamSurfaceQuotientTotal G side ∘ a) U
  exact (actualRelativeNormalAutomorphismTotal_contMDiff G).comp_contMDiffOn
    ((wholeSeamSurfaceQuotientTotal_contMDiffOn G side).comp ha hmap)

/-- Actual inverse coordinates: N inverse after original e inverse after
actual T inverse, all in the same original total space. -/
def actualRelativeSeamUnitCoordinateTotal (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → N2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => ContinuousLinearMap.inverse
    (normalizer (wholeSeamOriginalQuotientGram G side q.proj))
      (wholeSeamQuotientCoordinateTotal G side (actualRelativeNormalAutomorphismInverseTotal G q))

/-- The actual inverse coordinate is jointly smooth on the full original
normal total space over the original whole-seam surface domain. -/
theorem actualRelativeSeamUnitCoordinateTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN 𝓘(ℝ, N2) ∞ (actualRelativeSeamUnitCoordinateTotal G side)
      ((TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹'
        wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let U := (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹'
    wholeSeamSurfaceNormalDomain G side
  have hproj : ContMDiff IN (𝓡 2) ∞
      (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) :=
    Bundle.contMDiff_proj (F := Model 2) (IB := 𝓡 2) (ActualNormalQuotient G)
  have hN : ContMDiffOn IN 𝓘(ℝ, N2 →L[ℝ] N2) ∞
      (fun q : ActualNormalTotalSpace G => ContinuousLinearMap.inverse
        (normalizer (wholeSeamOriginalQuotientGram G side q.proj))) U :=
    (wholeSeamOriginalInverseNormalizer_contMDiffOn G side).comp
      hproj.contMDiffOn (fun q hq => hq)
  have hmap : MapsTo (actualRelativeNormalAutomorphismInverseTotal G) U U := by
    intro q hq
    exact hq
  have hC : ContMDiffOn IN 𝓘(ℝ, N2) ∞
      (wholeSeamQuotientCoordinateTotal G side ∘ actualRelativeNormalAutomorphismInverseTotal G) U :=
    (wholeSeamQuotientCoordinateTotal_contMDiffOn G side).comp
      (actualRelativeNormalAutomorphismInverseTotal_contMDiff G).contMDiffOn hmap
  exact hN.clm_apply hC

/-- Exact left inverse on every original normal vector. -/
theorem actualRelativeSeamUnitCoordinateTotal_frame (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : N2,
      actualRelativeSeamUnitCoordinateTotal G side
        (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
          (actualRelativeSeamUnitFrame G side p v)) = v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e := wholeSeamNormalQuotientContinuousEquiv G side p hp
  let H := wholeSeamOriginalQuotientGram G side p
  have hN : (normalizer H).IsInvertible :=
    ⟨normalizerEquiv H (wholeSeamOriginalQuotientGram_symmetric G side p)
      (wholeSeamOriginalQuotientGram_positive G side p hp), rfl⟩
  intro v
  change (normalizer H).inverse (wholeSeamQuotientCoordinateTotal G side
    (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
      ((actualRelativeNormalAutomorphism G p).inverse
        (actualRelativeNormalAutomorphism G p
          (wholeSeamNormalQuotientMap G side p (normalizer H v)))))) = v
  rw [(actualRelativeNormalAutomorphism_isInvertible G p).inverse_apply_self,
    wholeSeamQuotientCoordinateTotal_eq_symm G side p hp]
  change (normalizer H).inverse (e.symm (e (normalizer H v))) = v
  rw [e.symm_apply_apply, hN.inverse_apply_self]

/-- Exact right inverse on every actual original quotient vector. -/
theorem actualRelativeSeamUnitFrame_coordinateTotal (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalQuotient G p,
      actualRelativeSeamUnitFrame G side p
        (actualRelativeSeamUnitCoordinateTotal G side
          (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p q)) = q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let e := wholeSeamNormalQuotientContinuousEquiv G side p hp
  let H := wholeSeamOriginalQuotientGram G side p
  have hN : (normalizer H).IsInvertible :=
    ⟨normalizerEquiv H (wholeSeamOriginalQuotientGram_symmetric G side p)
      (wholeSeamOriginalQuotientGram_positive G side p hp), rfl⟩
  intro q
  change actualRelativeNormalAutomorphism G p (wholeSeamNormalQuotientMap G side p
    (normalizer H ((normalizer H).inverse
      (wholeSeamQuotientCoordinateTotal G side
        (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
          ((actualRelativeNormalAutomorphism G p).inverse q)))))) = q
  rw [wholeSeamQuotientCoordinateTotal_eq_symm G side p hp, hN.self_apply_inverse]
  change actualRelativeNormalAutomorphism G p (e (e.symm
    ((actualRelativeNormalAutomorphism G p).inverse q))) = q
  rw [e.apply_symm_apply, (actualRelativeNormalAutomorphism_isInvertible G p).self_apply_inverse]

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndUnitFrame
end

end

