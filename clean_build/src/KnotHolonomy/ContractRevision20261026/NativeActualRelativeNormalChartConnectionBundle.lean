import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalRealizationBundle
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
Exact seven-body assembly of the SAME actual F_L adapted charts, complete
off-axis transitions, actual original-quotient-frame differential and sign,
actual preferred-coordinate connection pullback, curvature and full original
plus-sign transition law. Every original post-import body and namespace is
preserved byte for byte. This is ONE fresh owner candidate with 76 public
roots, not seven qualified components. No wrapper aliases or standalone
olean files are produced. Actual source, all generated-owned declarations,
same-source bytes and external restoration retain the unchanged real gates.
The new relative metric/T/native-end Gram and full cone/product/Raw remain
separate. No old representative=L or automatic T-gauge equality is assumed.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts -/
section

/-!
Actual adapted four-coordinate charts obtained from the SAME relative F_L
normal realization. The coordinate map uses the original normal quotient
bundle's preferred extended chart at the literal zero over p. The finite
model split keeps coordinates 0,1 tangential and coordinates 2,3 normal.
It is an ordinary continuous linear equivalence of MODEL spaces; it is not
a new norm or a tangent-space replacement.

Both chart directions are proved smooth by composition of the actual
original bundle chart with the already constructed same-F_L smooth inverse.
The exact surface_iff follows from actual F_L injectivity and the actual
linear normal trivialization, and every original surface point is covered.
The underlying normal realization still contains all original open-radius
ends at every original EndTime, including zero, as supplied by its existing
properties. No individual local chart is falsely asserted to contain an
entire end. Positive-normal orientation, end-frame isometry, relative metric,
cone/product and remaining contracts are separate obligations.

Candidate source; native execution and strict/external/adoption gates remain.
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
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalClosedZeroSection
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "EM" => (Model 2 × Model 2)

/-- The canonical ordered split, with the original last two coordinates normal. -/
def originalFourCoordinateSplit : Model 4 ≃L[ℝ] EM :=
  EuclideanSpace.finAddEquivProd (n := 2) (m := 2)

theorem originalFourCoordinateSplit_normal_zero_iff (z : Model 4) :
    (originalFourCoordinateSplit z).2 = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : Model 2 => v 0) h
    have h1 := congrArg (fun v : Model 2 => v 1) h
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

/-- The ORIGINAL preferred normal-bundle extended chart, packaged with its
actual open target (the model is boundaryless). -/
def actualNormalBundleExtendedChart (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    OpenPartialHomeomorph (ActualNormalTotalSpace G) EM := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let z := zeroSection (Model 2) (ActualNormalQuotient G) p
  exact {
    toPartialEquiv := extChartAt IN z
    open_source := isOpen_extChartAt_source z
    open_target := isOpen_extChartAt_target z
    continuousOn_toFun := by
      rw [extChartAt_source]
      exact (contMDiffOn_extChartAt (I := IN) (n := ∞) (x := z)).continuousOn
    continuousOn_invFun :=
      (contMDiffOn_extChartAt_symm (I := IN) (n := ∞) z).continuousOn
  }

theorem actualNormalBundleExtendedChart_smooth (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN 𝓘(ℝ, EM) ∞ (actualNormalBundleExtendedChart G p)
      (actualNormalBundleExtendedChart G p).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change ContMDiffOn IN 𝓘(ℝ, EM) ∞
    (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p))
    (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)).source
  rw [extChartAt_source]
  exact contMDiffOn_extChartAt

theorem actualNormalBundleExtendedChart_smooth_inverse (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn 𝓘(ℝ, EM) IN ∞ (actualNormalBundleExtendedChart G p).symm
      (actualNormalBundleExtendedChart G p).target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change ContMDiffOn 𝓘(ℝ, EM) IN ∞
    (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)).symm
    (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)).target
  exact contMDiffOn_extChartAt_symm (zeroSection (Model 2) (ActualNormalQuotient G) p)

/-- The actual linear quotient trivialization identifies zero normal
coordinates with the SAME actual zero section, at the SAME base point. -/
theorem actualNormalBundleExtendedChart_zero_iff (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q ∈ (actualNormalBundleExtendedChart G p).source,
      q ∈ actualNormalZeroImage G ↔ (actualNormalBundleExtendedChart G p q).2 = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q hq
  let eQ := trivializationAt (Model 2) (ActualNormalQuotient G) p
  have hqQ : q ∈ eQ.source := by
    change q ∈ (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p)).source at hq
    rw [FiberBundle.extChartAt] at hq
    exact hq.1
  have hcoord : (actualNormalBundleExtendedChart G p q).2 = (eQ q).2 := by
    change (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) p) q).2 = (eQ q).2
    rw [FiberBundle.extChartAt]
    rfl
  rw [hcoord]
  constructor
  · rintro ⟨x, rfl⟩
    have hz := eQ.zeroSection ℝ (eQ.mem_source.mp hqQ)
    exact congrArg (fun w : Surface d × Model 2 => w.2) hz
  · intro h
    let L := eQ.continuousLinearEquivAt ℝ q.proj (eQ.mem_source.mp hqQ)
    have hL : L q.snd = (eQ q).2 := eQ.continuousLinearEquivAt_apply' q hqQ
    have hv : q.snd = 0 := by
      apply L.injective
      simpa only [map_zero] using hL.trans h
    refine ⟨q.proj, ?_⟩
    cases q with
    | mk x v =>
      change v = 0 at hv
      change TotalSpace.mk' (Model 2) x (0 : ActualNormalQuotient G x) =
        TotalSpace.mk' (Model 2) x v
      rw [hv]

/-- An actual original adapted chart. Its forward map is the same F_L
composed with the original bundle chart inverse and ordered model split. -/
def actualRelativeAdaptedNormalChart (G : Geometry d) (p : Surface d) :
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
  let a := originalFourCoordinateSplit.toHomeomorph.toOpenPartialHomeomorph
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hA : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, EM) ∞ originalFourCoordinateSplit :=
    originalFourCoordinateSplit.contDiff.contMDiff
  have hAinv : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, Model 4) ∞ originalFourCoordinateSplit.symm :=
    originalFourCoordinateSplit.symm.contDiff.contMDiff
  refine {
    chart := a.trans (c.symm.trans E)
    smooth := ?_
    smooth_inverse := ?_
    surface_iff := ?_
  }
  · have hmiddle : ContMDiffOn 𝓘(ℝ, EM) (𝓡 4) ∞ (E ∘ c.symm)
        (c.target ∩ c.symm ⁻¹' E.source) :=
      hsm.comp ((actualNormalBundleExtendedChart_smooth_inverse G p).mono inter_subset_left)
        inter_subset_right
    exact hmiddle.comp hA.contMDiffOn (fun z hz => hz.2)
  · have hmiddle : ContMDiffOn (𝓡 4) 𝓘(ℝ, EM) ∞ (c ∘ E.symm)
        (E.target ∩ E.symm ⁻¹' c.source) :=
      (actualNormalBundleExtendedChart_smooth G p).comp
        (hinv.mono inter_subset_left) inter_subset_right
    exact (hAinv.comp_contMDiffOn hmiddle).mono inter_subset_left
  · intro z hz
    change E (c.symm (originalFourCoordinateSplit z)) ∈ range (surfaceMap d) ↔
      z 2 = 0 ∧ z 3 = 0
    have hct : originalFourCoordinateSplit z ∈ c.target := hz.2.1
    have hEs : c.symm (originalFourCoordinateSplit z) ∈ E.source := hz.2.2
    rw [hsurface _ hEs]
    rw [actualNormalBundleExtendedChart_zero_iff G p _ (c.map_target hct)]
    rw [c.right_inv hct]
    exact originalFourCoordinateSplit_normal_zero_iff z

/-- Literal same-F_L coordinate formula, without changing the base point or
normal quotient element obtained from the actual bundle-chart inverse. -/
theorem actualRelativeAdaptedNormalChart_formula (G : Geometry d) (p : Surface d)
    (z : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualRelativeAdaptedNormalChart G p).chart z =
      relativeLiftNormalMap G ((actualNormalBundleExtendedChart G p).symm
        (originalFourCoordinateSplit z)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change actualRelativeNormalHomeomorph G
    ((actualNormalBundleExtendedChart G p).symm (originalFourCoordinateSplit z)) = _
  rw [(actualRelativeNormalHomeomorph_properties G).1]

/-- Every literal original surface point lies in its actual constructed chart. -/
theorem actualRelativeAdaptedNormalChart_cover (G : Geometry d) (p : Surface d) :
    surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G p).chart.target := by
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
  obtain ⟨hF, hS, hD, hreg, hsm, hinv, hsurface, hzero, hend⟩ :=
    actualRelativeNormalHomeomorph_properties G
  have hz : z ∈ (actualRelativeAdaptedNormalChart G p).chart.source := by
    refine ⟨trivial, ?_, ?_⟩
    · change originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c q)) ∈ c.target
      rw [originalFourCoordinateSplit.apply_symm_apply]
      exact c.map_source hq
    · change c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c q))) ∈ E.source
      rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hq]
      exact (hzero p).1
  have hvalue : (actualRelativeAdaptedNormalChart G p).chart z = surfaceMap d p := by
    change E (c.symm (originalFourCoordinateSplit (originalFourCoordinateSplit.symm (c q)))) = _
    rw [originalFourCoordinateSplit.apply_symm_apply, c.left_inv hq]
    exact (hzero p).2
  rw [← hvalue]
  exact (actualRelativeAdaptedNormalChart G p).chart.map_source hz

/-- All actual chart targets remain inside the same smooth normal realization. -/
theorem actualRelativeAdaptedNormalChart_target_subset_realization (G : Geometry d)
    (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualRelativeAdaptedNormalChart G p).chart.target ⊆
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
  exact hx.1.1

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartTransitions -/
section

/-!
The full actual off-axis transition of the SAME F_L-adapted charts. On a
literal chart overlap, both inverse normal points are in the same proved
injective source of the same normal realization. Its actual injectivity
identifies those points. The remaining calculation uses the original
preferred surface extended charts and the original normalized quotient
trivializations at that one actual surface base point.

The result holds throughout the actual overlap, with no zero-normal or
small-radius premise added. It gives both the actual base transition and
the actual fiber transition, in the original ordered four coordinates.
Existing connection coefficients require a separate explicit base-coordinate
pullback and are not silently reused here. Metric, Gram, relative gauge and
flat-correction constructions are not supplied or assumed.

Candidate source. Actual native/strict/external/adoption gates remain.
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
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartTransitions

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "EM" => (Model 2 × Model 2)

/-- The actual source consists exactly of the existing normal trivialization
base set and the existing preferred surface-chart source. -/
theorem actualBundleChart_source_iff (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q : ActualNormalTotalSpace G,
      q ∈ (actualNormalBundleExtendedChart G s).source ↔
        q.proj ∈ normalizedBaseSet G s ∧ q.proj ∈ (extChartAt (𝓡 2) s).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q
  let e := trivializationAt (Model 2) (ActualNormalQuotient G) s
  change q ∈ (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) s)).source ↔ _
  rw [FiberBundle.extChartAt]
  change (q ∈ e.source ∧ (e q).1 ∈ (extChartAt (𝓡 2) s).source ∧ True) ↔ _
  constructor
  · intro h
    refine ⟨e.mem_source.mp h.1, ?_⟩
    simpa only [e.coe_fst h.1] using h.2.1
  · rintro ⟨hp, hb⟩
    have hq : q ∈ e.source := e.mem_source.mpr hp
    refine ⟨hq, ?_, trivial⟩
    simpa only [e.coe_fst hq] using hb

/-- Both coordinates are evaluated on the SAME actual normal total point. -/
theorem actualBundleChart_apply (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q ∈ (actualNormalBundleExtendedChart G s).source,
      actualNormalBundleExtendedChart G s q =
        (extChartAt (𝓡 2) s q.proj, (actualNormalTrivialization G s q).2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q hq
  let e := trivializationAt (Model 2) (ActualNormalQuotient G) s
  have he : q ∈ e.source :=
    e.mem_source.mpr ((actualBundleChart_source_iff G s q).mp hq).1
  change extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) s) q = _
  rw [FiberBundle.extChartAt]
  change (extChartAt (𝓡 2) s (e q).1, (e q).2) =
    (extChartAt (𝓡 2) s q.proj, (actualNormalTrivialization G s q).2)
  rw [e.coe_fst he]
  rfl

/-- The actual inverse bundle chart recovers the original surface-chart
inverse point. No independently selected base point replaces it. -/
theorem actualBundleChart_symm_proj (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ x ∈ (actualNormalBundleExtendedChart G s).target,
      ((actualNormalBundleExtendedChart G s).symm x).proj =
        (extChartAt (𝓡 2) s).symm x.1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro x hx
  let c := actualNormalBundleExtendedChart G s
  let q := c.symm x
  have hq : q ∈ c.source := c.map_target hx
  have hb : extChartAt (𝓡 2) s q.proj = x.1 :=
    congrArg (fun w : EM => w.1)
      ((actualBundleChart_apply G s q hq).symm.trans (c.right_inv hx))
  calc
    q.proj = (extChartAt (𝓡 2) s).symm (extChartAt (𝓡 2) s q.proj) :=
      ((extChartAt (𝓡 2) s).left_inv ((actualBundleChart_source_iff G s q).mp hq).2).symm
    _ = (extChartAt (𝓡 2) s).symm x.1 := congrArg _ hb

/-- The full fiber-coordinate transition of the original actual quotient
bundle, at the SAME actual base point, throughout the actual overlap. -/
theorem actualBundleChart_transition (G : Geometry d) (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ q ∈ (actualNormalBundleExtendedChart G s).source ∩
        (actualNormalBundleExtendedChart G t).source,
      actualNormalBundleExtendedChart G t q =
        (extChartAt (𝓡 2) t q.proj,
          normalizedCoordChange G s t q.proj (actualNormalBundleExtendedChart G s q).2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro q hq
  let es := actualNormalTrivialization G s
  let et := actualNormalTrivialization G t
  letI : es.IsLinear ℝ := actualNormalTrivialization_isLinear G s
  letI : et.IsLinear ℝ := actualNormalTrivialization_isLinear G t
  have hps := ((actualBundleChart_source_iff G s q).mp hq.1).1
  have hpt := ((actualBundleChart_source_iff G t q).mp hq.2).1
  have hqs : q ∈ es.source := es.mem_source.mpr hps
  have hcoord : normalizedCoordChange G s t q.proj (es q).2 = (et q).2 := by
    rw [← actualNormalTrivialization_coordChange G s t q.proj ⟨hps, hpt⟩ (es q).2]
    rw [Bundle.Trivialization.coordChangeL_apply' (R := ℝ) es et ⟨hps, hpt⟩]
    rw [es.symm_apply_mk_proj hqs]
  rw [actualBundleChart_apply G t q hq.2, actualBundleChart_apply G s q hq.1]
  exact Prod.ext rfl hcoord.symm

/-- The literal normal total point represented by an actual model chart. -/
def actualRelativeChartNormalPoint (G : Geometry d) (s : Surface d) (z : Model 4) :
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

/-- Actual chart membership supplies both genuine domains needed for inverse
identities: its bundle-chart source and the same F_L realization source. -/
theorem actualRelativeChartNormalPoint_mem_sources (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ z ∈ (actualRelativeAdaptedNormalChart G s).chart.source,
      actualRelativeChartNormalPoint G s z ∈ (actualNormalBundleExtendedChart G s).source ∧
      actualRelativeChartNormalPoint G s z ∈ (actualRelativeNormalHomeomorph G).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz
  exact ⟨(actualNormalBundleExtendedChart G s).map_target hz.2.1, hz.2.2⟩

/-- The two normal representatives on a literal ambient chart overlap are
actually equal, by the SAME normal realization's injectivity on its source. -/
theorem actualRelativeChart_overlap_normalPoint (G : Geometry d) (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (z : Model 4) (_hz : z ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
      (_hzt : (actualRelativeAdaptedNormalChart G s).chart z ∈
        (actualRelativeAdaptedNormalChart G t).chart.target),
      actualRelativeChartNormalPoint G t
        ((actualRelativeAdaptedNormalChart G t).chart.symm
          ((actualRelativeAdaptedNormalChart G s).chart z)) =
        actualRelativeChartNormalPoint G s z := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz hzt
  let Cs := (actualRelativeAdaptedNormalChart G s).chart
  let Ct := (actualRelativeAdaptedNormalChart G t).chart
  let w := Ct.symm (Cs z)
  have hw : w ∈ Ct.source := Ct.map_target hzt
  have hs := actualRelativeChartNormalPoint_mem_sources G s z hz
  have ht := actualRelativeChartNormalPoint_mem_sources G t w hw
  apply (actualRelativeNormalHomeomorph G).injOn ht.2 hs.2
  change Ct w = Cs z
  exact Ct.right_inv hzt

/-- Exact full off-axis transition in split model coordinates. The base is
the original preferred surface-chart transition, and the fiber coefficient
is the existing normalized quotient-frame transition at that very base. -/
theorem actualRelativeAdaptedNormalChart_transition_coordinates (G : Geometry d)
    (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (z : Model 4) (_hz : z ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
      (_hzt : (actualRelativeAdaptedNormalChart G s).chart z ∈
        (actualRelativeAdaptedNormalChart G t).chart.target),
      originalFourCoordinateSplit
        ((actualRelativeAdaptedNormalChart G t).chart.symm
          ((actualRelativeAdaptedNormalChart G s).chart z)) =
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
  let Cs := (actualRelativeAdaptedNormalChart G s).chart
  let Ct := (actualRelativeAdaptedNormalChart G t).chart
  let cs := actualNormalBundleExtendedChart G s
  let ct := actualNormalBundleExtendedChart G t
  let w := Ct.symm (Cs z)
  let q := actualRelativeChartNormalPoint G s z
  have hw : w ∈ Ct.source := Ct.map_target hzt
  have hs := actualRelativeChartNormalPoint_mem_sources G s z hz
  have ht := actualRelativeChartNormalPoint_mem_sources G t w hw
  have heq : actualRelativeChartNormalPoint G t w = q :=
    actualRelativeChart_overlap_normalPoint G s t z hz hzt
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

/-- The same full transition in the original ordered Model 4 carrier. -/
theorem actualRelativeAdaptedNormalChart_transition_formula (G : Geometry d)
    (s t : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (z : Model 4) (_hz : z ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
      (_hzt : (actualRelativeAdaptedNormalChart G s).chart z ∈
        (actualRelativeAdaptedNormalChart G t).chart.target),
      (actualRelativeAdaptedNormalChart G t).chart.symm
        ((actualRelativeAdaptedNormalChart G s).chart z) =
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
  exact actualRelativeAdaptedNormalChart_transition_coordinates G s t z hz hzt

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartTransitions
end

end

/- Frozen original body 03: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionPullback -/
section

/-!
The preferred surface base coordinates of the new SAME-F_L charts are not
silently identified with the old normalized ambient chart's first two
coordinates. The actual map between them is kappa_s(y), defined using the
same original surface point (fixedSurfaceChart G s).symm y and the actual
inverse of the old normalized chart.

The already qualified fixedSurfaceBaseMap is proved equal to this literal
map. Its original genuine domain is exactly the first-coordinate domain of
the actual normal-bundle extended chart. The existing fixed-coordinate
smoothness and actual surface chain rule therefore apply without repeating
their proofs or changing the selected surface/chart structures.

The connection coefficient supplied here is the actual one-form pullback
alpha_s(kappa_s(y)) composed with the actual fderiv of kappa_s at y. Its
smoothness and evaluation on actual surface tangent vectors are proved.
The whole-model cutoff extension is not substituted outside its certified
equality domain. A full new connection compatibility/curvature contract,
relative metric, original-end gauge, cone/product and Raw are not claimed.

Candidate source: native, same-source strict, external restore and adoption
remain separate gates. All statements use the original same G.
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
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartTransitions


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionPullback

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "EM" => (Model 2 × Model 2)

/-- The actual preferred surface-chart target, intersected with the inverse
image of the same old normalized chart's actual target. -/
def preferredNormalBaseDomain (G : Geometry d) (s : Surface d) : Set (Model 2) :=
  fixedSurfaceDomain G (givenNormalizedNormalCharts G s) s

/-- The actual old normalized base coordinates at the SAME original surface
point described in the new preferred surface coordinates. -/
def preferredNormalBaseMap (G : Geometry d) (s : Surface d) : Model 2 → Model 2 :=
  fun y => baseCoordinates
    (surfaceCoordinates G (givenNormalizedNormalCharts G s)
      ((fixedSurfaceChart G s).symm y))

/-- Exact equality to the previously qualified actual fixed-coordinate map. -/
theorem preferredNormalBaseMap_eq_fixed (G : Geometry d) (s : Surface d) :
    preferredNormalBaseMap G s =
      fixedSurfaceBaseMap G (givenNormalizedNormalCharts G s) s := by
  funext y
  exact baseCoordinates_eq_coordinateSplit_fst _

theorem preferredNormalBaseDomain_isOpen (G : Geometry d) (s : Surface d) :
    IsOpen (preferredNormalBaseDomain G s) :=
  fixedSurfaceDomain_isOpen G (givenNormalizedNormalCharts G s) s

/-- This is the entire actual bundle-chart target, with unrestricted normal
model coordinate. No auxiliary radius or time restriction is introduced. -/
theorem actualBundleChart_target_preferredDomain (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    (actualNormalBundleExtendedChart G s).target =
      preferredNormalBaseDomain G s ×ˢ (univ : Set (Model 2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change (extChartAt IN (zeroSection (Model 2) (ActualNormalQuotient G) s)).target = _
  rw [FiberBundle.extChartAt_target]
  rfl

theorem preferredNormalBaseMap_contDiffAt (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    ContDiffAt ℝ ∞ (preferredNormalBaseMap G s) y := by
  rw [preferredNormalBaseMap_eq_fixed]
  exact fixedSurfaceBaseMap_contDiffAt G (givenNormalizedNormalCharts G s) s y hy

theorem preferredNormalBaseMap_contDiffOn (G : Geometry d) (s : Surface d) :
    ContDiffOn ℝ ∞ (preferredNormalBaseMap G s) (preferredNormalBaseDomain G s) := by
  intro y hy
  exact (preferredNormalBaseMap_contDiffAt G s y hy).contDiffWithinAt

/-- Kappa lands in the genuine axis domain on which the original local
connection is proved smooth. -/
theorem preferredNormalBaseMap_mem_axisDomain (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    preferredNormalBaseMap G s y ∈
      actualChartAxisDomain G (givenNormalizedNormalCharts G s) :=
  surfaceBase_mem_axisDomain G (givenNormalizedNormalCharts G s)
    ((fixedSurfaceChart G s).symm y) hy.2

/-- The old chart at the mapped base coordinate is the literal original
surface image of the same preferred-chart inverse point. -/
theorem preferredNormalBaseMap_axis_point (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    (givenNormalizedNormalCharts G s).chart
        (axisCoordinates (preferredNormalBaseMap G s y)) =
      surfaceMap d ((fixedSurfaceChart G s).symm y) := by
  let C := givenNormalizedNormalCharts G s
  change C.chart (axisCoordinates (baseCoordinates
    (surfaceCoordinates G C ((fixedSurfaceChart G s).symm y)))) = _
  rw [surfaceCoordinates_axis_base G C ((fixedSurfaceChart G s).symm y) hy.2]
  exact C.chart.right_inv hy.2

/-- Every actual new-chart source point has its preferred base in exactly
this genuine domain. -/
theorem actualRelativeChart_source_base_mem_preferredDomain (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ z ∈ (actualRelativeAdaptedNormalChart G s).chart.source,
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

/-- The same kappa is evaluated at the actual normal total point used by
the new off-axis chart, rather than at an independently chosen base. -/
theorem preferredNormalBaseMap_actualChartNormalPoint (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ z ∈ (actualRelativeAdaptedNormalChart G s).chart.source,
      preferredNormalBaseMap G s (originalFourCoordinateSplit z).1 =
        baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s)
          (actualRelativeChartNormalPoint G s z).proj) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro z hz
  have hbase : (actualRelativeChartNormalPoint G s z).proj =
      (fixedSurfaceChart G s).symm (originalFourCoordinateSplit z).1 :=
    actualBundleChart_symm_proj G s _ hz.2.1
  exact congrArg
    (fun p : Surface d => baseCoordinates
      (surfaceCoordinates G (givenNormalizedNormalCharts G s) p)) hbase.symm

/-- The actual Jacobian is the already qualified surface chain rule, with
its original actual surface tangent target and canonical source tangent map. -/
theorem preferredNormalBaseMap_fderiv_eq (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fderiv ℝ (preferredNormalBaseMap G s) y =
      (surfaceBaseDerivative G (givenNormalizedNormalCharts G s)
        ((fixedSurfaceChart G s).symm y)).comp
        (fixedSurfaceParamDerivative G s y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [preferredNormalBaseMap_eq_fixed]
  exact fixedSurfaceBaseDerivative_eq G (givenNormalizedNormalCharts G s) s y hy

/-- The actual base change has invertible full Jacobian on its entire
original domain; no coordinate-identification hypothesis is inserted. -/
theorem preferredNormalBaseMap_fderiv_bijective (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    Bijective (fderiv ℝ (preferredNormalBaseMap G s) y) := by
  rw [preferredNormalBaseMap_eq_fixed]
  exact fixedSurfaceBaseDerivative_bijective G (givenNormalizedNormalCharts G s) s y hy

/-- Actual pullback of the qualified local connection one-form by the proved
base-coordinate map. This is not the untransformed old coefficient function. -/
def preferredNormalConnectionPullback (G : Geometry d) (s : Surface d)
    (y : Model 2) : Model 2 →L[ℝ] ℝ :=
  (localNormalConnection G s (preferredNormalBaseMap G s y)).comp
    (fderiv ℝ (preferredNormalBaseMap G s) y)

theorem preferredNormalConnectionPullback_apply (G : Geometry d) (s : Surface d)
    (y v : Model 2) :
    preferredNormalConnectionPullback G s y v =
      localNormalConnection G s (preferredNormalBaseMap G s y)
        (fderiv ℝ (preferredNormalBaseMap G s) y v) := rfl

/-- Evaluation on the actual surface tangent obtained from the preferred
surface-chart inverse, followed by the actual old chart's base derivative. -/
theorem preferredNormalConnectionPullback_actual_surface_tangent
    (G : Geometry d) (s : Surface d) (y : Model 2)
    (hy : y ∈ preferredNormalBaseDomain G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : Model 2,
      preferredNormalConnectionPullback G s y v =
        localNormalConnection G s (preferredNormalBaseMap G s y)
          (surfaceBaseDerivative G (givenNormalizedNormalCharts G s)
            ((fixedSurfaceChart G s).symm y)
            (fixedSurfaceParamDerivative G s y v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  rw [preferredNormalConnectionPullback_apply, preferredNormalBaseMap_fderiv_eq G s y hy]
  rfl

theorem preferredNormalConnectionPullback_contDiffAt (G : Geometry d)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    ContDiffAt ℝ ∞ (preferredNormalConnectionPullback G s) y := by
  have hk := preferredNormalBaseMap_contDiffAt G s y hy
  have ha := (localNormalConnection_contDiffAt G s (preferredNormalBaseMap G s y)
    (preferredNormalBaseMap_mem_axisDomain G s y hy)).comp y hk
  exact ha.clm_comp (hk.fderiv_right (m := ∞) (by simp))

theorem preferredNormalConnectionPullback_contDiffOn (G : Geometry d)
    (s : Surface d) :
    ContDiffOn ℝ ∞ (preferredNormalConnectionPullback G s)
      (preferredNormalBaseDomain G s) := by
  intro y hy
  exact (preferredNormalConnectionPullback_contDiffAt G s y hy).contDiffWithinAt

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionPullback
end

end

/- Frozen original body 04: KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalOrientation -/
section

/-!
The SAME actual relative lift preserves the original normal orientation of
each actual chart quotient frame. The actual quotient class identity fixes
the normal coordinates in the original ambient chart basis. The existing
alternating-four and two-form basis identities then prove equality of the
actual induced surface two-forms, with the original column order and sign.

The final theorem uses the existing G-only positive normalized charts. It
does not assume old representative = new relative lift, and does not assert
that the literal native end frame is positive or isometric for the old
quotient metric. No frame is reflected or rescaled here. The derivative of
the separately constructed F_L-based adapted charts must still be identified
with these actual quotient classes before this result proves positivity of
those charts. This is an unexecuted bounded candidate, not final Raw data.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualSurfaceCoordinateDerivative NativeActualNormalQuotientMetric
open NativeActualNormalQuotientCoordinates NativeAdaptedChartOrientationOperations
open NativeActualPositiveNormalTransition NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalOrientation

variable {K : Representative} {d : ImmersedDisk K}

/-- Apply the constructed actual relative lift to the quotient class of the
ORIGINAL chart normal vector, at the SAME original surface point. -/
def actualRelativeLiftNormalFrame (G : Geometry d) (C : AdaptedNormalChart G)
    (p : Surface d) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    TangentSpace (𝓡 4) (surfaceMap d p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualRelativeQuotientLift G p
    ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p i))

theorem actualRelativeLiftNormalFrame_class (G : Geometry d) (C : AdaptedNormalChart G)
    (p : Surface d) (i : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualSurfaceTangentRange G p).mkQ (actualRelativeLiftNormalFrame G C p i) =
      (actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact actualRelativeQuotientLift_class G p
    ((actualSurfaceTangentRange G p).mkQ (chartNormalFrame G C p i))

/-- Equality of actual quotient classes fixes the last two coordinates in
the actual ambient chart basis; no orthogonality or metric equality is used. -/
theorem actualRelativeLiftNormalFrame_normalCoordinates (G : Geometry d)
    (C : AdaptedNormalChart G) (p : Surface d)
    (hp : surfaceMap d p ∈ C.chart.target) (i j : Fin 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (chartAmbientBasis G C p hp).repr (actualRelativeLiftNormalFrame G C p j)
        ⟨i.val + 2, by omega⟩ =
      (chartAmbientBasis G C p hp).repr (chartNormalFrame G C p j)
        ⟨i.val + 2, by omega⟩ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have h := congrArg (chartNormalQuotientEquiv G C p hp).symm
    (actualRelativeLiftNormalFrame_class G C p j)
  rw [chartNormalQuotientEquiv_symm_mkQ, chartNormalQuotientEquiv_symm_mkQ] at h
  have hi := congrArg (fun w : Model 2 => w i) h
  rw [chartAmbientBasis_repr_apply, chartAmbientBasis_repr_apply]
  fin_cases i <;>
    simpa [NativeCanonicalEndChart.original_normalProjection_eq,
      NativeCanonicalEndChart.endNormalCoordinates] using hi

/-- The actual ambient orientation with these actual lifted vectors inserted,
pulled back through the SAME original surface derivative. -/
def actualRelativeLiftOrientationForm (G : Geometry d) (C : AdaptedNormalChart G)
    (p : Surface d) :
    letI := G.surfaceCharts
    ContinuousAlternatingMap ℝ (TangentSpace (𝓡 2) p) ℝ (Fin 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let A := G.ambientOrientation.topForm (surfaceMap d p)
  let D := mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p
  let F : (TangentSpace (𝓡 2) p) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    ((A.toAlternatingMap.curryLeft (actualRelativeLiftNormalFrame G C p 0)).curryLeft
      (actualRelativeLiftNormalFrame G C p 1)).compLinearMap D.toLinearMap
  refine { F with cont := ?_ }
  change Continuous (fun v : Fin 2 → TangentSpace (𝓡 2) p =>
    A (Matrix.vecCons (actualRelativeLiftNormalFrame G C p 0)
      (Matrix.vecCons (actualRelativeLiftNormalFrame G C p 1) (fun i => D (v i)))))
  apply A.cont.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact D.continuous.comp (continuous_apply 0)
  · exact D.continuous.comp (continuous_apply 1)

/-- The existing even block-swap identity keeps the original order df,df,n,n. -/
theorem actualRelativeLiftOrientationForm_apply (G : Geometry d) (C : AdaptedNormalChart G)
    (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
      actualRelativeLiftOrientationForm G C p v =
        G.ambientOrientation.topForm (surfaceMap d p)
          ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1),
            actualRelativeLiftNormalFrame G C p 0,
            actualRelativeLiftNormalFrame G C p 1] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v
  change G.ambientOrientation.topForm (surfaceMap d p)
    (Matrix.vecCons (actualRelativeLiftNormalFrame G C p 0)
      (Matrix.vecCons (actualRelativeLiftNormalFrame G C p 1)
        (fun i => mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v i)))) = _
  have he : Matrix.vecCons (actualRelativeLiftNormalFrame G C p 0)
      (Matrix.vecCons (actualRelativeLiftNormalFrame G C p 1)
        (fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v i))) =
      ![actualRelativeLiftNormalFrame G C p 0, actualRelativeLiftNormalFrame G C p 1,
        mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
        mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact alternating_four_block_swap _ _ _ _ _

/-- The actual two-forms agree on the original surface-coordinate basis,
by the already proved ambient determinant identity and actual class equality. -/
theorem actualRelativeLiftOrientationForm_basis (G : Geometry d) (C : AdaptedNormalChart G)
    (p : Surface d) (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeLiftOrientationForm G C p (surfaceCoordinateBasis G C p hp) =
      normalOrientationForm G C p (surfaceCoordinateBasis G C p hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [actualRelativeLiftOrientationForm_apply, normalOrientationForm_apply]
  simp only [
    ← chartAmbientBasis_surface G C p hp (0 : Fin 2),
    ← chartAmbientBasis_surface G C p hp (1 : Fin 2)]
  change (G.ambientOrientation.topForm (surfaceMap d p))
      ![chartAmbientBasis G C p hp (0 : Fin 4), chartAmbientBasis G C p hp (1 : Fin 4),
        actualRelativeLiftNormalFrame G C p 0, actualRelativeLiftNormalFrame G C p 1] =
    (G.ambientOrientation.topForm (surfaceMap d p))
      ![chartAmbientBasis G C p hp (0 : Fin 4), chartAmbientBasis G C p hp (1 : Fin 4),
        chartNormalFrame G C p 0, chartNormalFrame G C p 1]
  rw [alternating_four_first_two (G.ambientOrientation.topForm (surfaceMap d p))
    (chartAmbientBasis G C p hp) (actualRelativeLiftNormalFrame G C p 0)
      (actualRelativeLiftNormalFrame G C p 1),
    alternating_four_first_two (G.ambientOrientation.topForm (surfaceMap d p))
      (chartAmbientBasis G C p hp) (chartNormalFrame G C p 0) (chartNormalFrame G C p 1)]
  have h0 (j : Fin 2) := actualRelativeLiftNormalFrame_normalCoordinates G C p hp 0 j
  have h1 (j : Fin 2) := actualRelativeLiftNormalFrame_normalCoordinates G C p hp 1 j
  change ∀ j : Fin 2,
    (chartAmbientBasis G C p hp).repr (actualRelativeLiftNormalFrame G C p j) (2 : Fin 4) =
      (chartAmbientBasis G C p hp).repr (chartNormalFrame G C p j) (2 : Fin 4) at h0
  change ∀ j : Fin 2,
    (chartAmbientBasis G C p hp).repr (actualRelativeLiftNormalFrame G C p j) (3 : Fin 4) =
      (chartAmbientBasis G C p hp).repr (chartNormalFrame G C p j) (3 : Fin 4) at h1
  rw [h0 0, h1 1, h1 0, h0 1]

/-- Exact equality on EVERY original surface pair, not only on a selected
positive basis. The pre-existing nonzero original chart form is reused. -/
theorem actualRelativeLiftOrientationForm_eq_original (G : Geometry d)
    (C : AdaptedNormalChart G) (p : Surface d)
    (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.surfaceCharts
    actualRelativeLiftOrientationForm G C p = normalOrientationForm G C p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hn : normalOrientationForm G C p (surfaceCoordinateBasis G C p hp) ≠ 0 := by
    rw [normalOrientationForm_apply]
    exact chartAmbientFrame_topForm_ne_zero G C p hp
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twoForm_ratio_formula (actualRelativeLiftOrientationForm G C p)
    (normalOrientationForm G C p) (surfaceCoordinateBasis G C p hp) hn v,
    actualRelativeLiftOrientationForm_basis G C p hp, div_self hn, one_mul]

/-- Actual G-only positive normalized quotient frames remain positive under
the SAME relative lift. The original native end frame is a separate comparison. -/
theorem actualRelativeLift_givenNormalizedFrame_positive (G : Geometry d)
    (s p : Surface d) (hp : surfaceMap d p ∈ (givenNormalizedNormalCharts G s).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (v : Fin 2 → TangentSpace (𝓡 2) p),
      0 < G.surfaceOrientation.topForm p v →
      0 < G.ambientOrientation.topForm (surfaceMap d p)
        ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 0),
          mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) p (v 1),
          actualRelativeLiftNormalFrame G (givenNormalizedNormalCharts G s) p 0,
          actualRelativeLiftNormalFrame G (givenNormalizedNormalCharts G s) p 1] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v hv
  rw [← actualRelativeLiftOrientationForm_apply,
    actualRelativeLiftOrientationForm_eq_original G (givenNormalizedNormalCharts G s) p hp,
    normalOrientationForm_apply]
  exact givenNormalizedNormalCharts_positive G s p hp v hv

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalOrientation
end

end

/- Frozen original body 05: KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalFrame -/
section

/-!
Actual normal differential of the SAME F_L-based adapted chart. The original
quotient bundle chart's fiber inverse is computed in the original normalized
quotient frame, at the same original surface point. Consequently its actual
normal affine coordinate curve is exactly the actual F_L fiber ray.

The actual ray derivative is compared, by derivative uniqueness, with the
actual differential of the actual chart. The ambient preferred coordinate
conversion is the already proved genuine preferred chart differential, not
an unrelated type-copy identification. The resulting ambient vectors equal
the constructed relative lift of the OLD chart quotient classes. Equality
between the old ambient representative and this lift is never assumed.

The actual normalized-frame orientation theorem then yields positivity of
these actual new chart normal vectors. The native end frame's metric and
isometry, a new relative gauge/metric, and the full cone/product/Raw contracts
remain separate obligations. This source is an unexecuted candidate.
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
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapDifferential
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalMap
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalSmoothInverse
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartTransitions
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeLiftNormalOrientation


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalFrame

variable {K : Representative} {d : ImmersedDisk K}

local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "EM" => (Model 2 × Model 2)

/-- Both actual splits use exactly the same ordered four coordinates. -/
theorem originalFourCoordinateSplit_eq_orderedSplit :
    originalFourCoordinateSplit = coordinateSplit := by
  apply ContinuousLinearEquiv.ext
  funext z
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  · apply PiLp.ext
    intro i
    fin_cases i <;> rfl

/-- The original normal inclusion is the second component of that SAME split. -/
theorem originalFourCoordinateSplit_normalInclusion (v : Model 2) :
    originalFourCoordinateSplit (normalInclusion v) = (0, v) := by
  rw [originalFourCoordinateSplit_eq_orderedSplit]
  exact KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge.coordinateSplit_normalInclusion v

/-- The actual selected bundle chart evaluates the original quotient frame
at the SAME original surface point. -/
theorem actualBundleChart_fiber_apply (G : Geometry d) (s p : Surface d)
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
      actualNormalBundleExtendedChart G s
        (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
          (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)) =
        (extChartAt (𝓡 2) s p, v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v
  let q := TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
    (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)
  have hq : q ∈ (actualNormalBundleExtendedChart G s).source :=
    (actualBundleChart_source_iff G s q).mpr ⟨hp, hb⟩
  rw [actualBundleChart_apply G s q hq]
  change (extChartAt (𝓡 2) s p, (actualNormalTrivialization G s q).2) = _
  rw [actualNormalTrivialization_actual_quotient G s p hp,
    LinearEquiv.symm_apply_apply]

/-- Literal fiber inverse, with no independently selected base or quotient
representative substituted for the original ones. -/
theorem actualBundleChart_symm_fiber (G : Geometry d) (s p : Surface d)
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
      (actualNormalBundleExtendedChart G s).symm (extChartAt (𝓡 2) s p, v) =
        TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
          (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v
  let q := TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
    (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)
  have hq : q ∈ (actualNormalBundleExtendedChart G s).source :=
    (actualBundleChart_source_iff G s q).mpr ⟨hp, hb⟩
  rw [← actualBundleChart_fiber_apply G s p hp hb v]
  exact (actualNormalBundleExtendedChart G s).left_inv hq

/-- Every original zero in the common base domains is retained by the actual
new chart because the same F_L realization contains the entire zero section. -/
theorem actualRelativeChart_zero_source (G : Geometry d) (s p : Surface d)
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
        (actualRelativeAdaptedNormalChart G s).chart.source := by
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
  change True ∧ originalFourCoordinateSplit
      (originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, (0 : Model 2))) ∈ c.target ∧
    c.symm (originalFourCoordinateSplit
      (originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, 0))) ∈ E.source
  rw [originalFourCoordinateSplit.apply_symm_apply]
  refine ⟨trivial, ht, ?_⟩
  rw [actualBundleChart_symm_fiber G s p hp hb 0, map_zero]
  exact (hzero p).1

theorem actualRelativeChart_zero_value (G : Geometry d) (s p : Surface d)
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
      (actualRelativeAdaptedNormalChart G s).chart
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
  rw [actualRelativeAdaptedNormalChart_formula, originalFourCoordinateSplit.apply_symm_apply,
    actualBundleChart_symm_fiber G s p hp hb 0, map_zero]
  exact relativeLiftNormalMap_zero G p

/-- Exact surface coverage domain of this particular chart. In the forward
implication, actual F_L injectivity identifies its normal point with the
literal zero over p; no new point is selected. -/
theorem actualRelativeChart_surface_target_iff (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target ↔
      p ∈ normalizedBaseSet G s ∧ p ∈ (extChartAt (𝓡 2) s).source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let C := (actualRelativeAdaptedNormalChart G s).chart
  let E := actualRelativeNormalHomeomorph G
  constructor
  · intro hp
    let z := C.symm (surfaceMap d p)
    let q := actualRelativeChartNormalPoint G s z
    have hz : z ∈ C.source := C.map_target hp
    have hq := actualRelativeChartNormalPoint_mem_sources G s z hz
    rcases actualRelativeNormalHomeomorph_properties G with
      ⟨hfun, hS, hD, hReg, hF, hI, hsurface, hzero, hend⟩
    have heq : q = zeroSection (Model 2) (ActualNormalQuotient G) p := by
      apply E.injOn hq.2 (hzero p).1
      change C (C.symm (surfaceMap d p)) = E (zeroSection (Model 2) (ActualNormalQuotient G) p)
      rw [C.right_inv hp, (hzero p).2]
    have hbase := (actualBundleChart_source_iff G s q).mp hq.1
    rw [heq] at hbase
    exact hbase
  · rintro ⟨hp, hb⟩
    rw [← actualRelativeChart_zero_value G s p hp hb]
    exact C.map_source (actualRelativeChart_zero_source G s p hp hb)

/-- The actual inverse coordinate of an original surface point has exactly
its preferred surface coordinates and zero normal coordinates. -/
theorem actualRelativeChart_surface_coordinates (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ hp : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target,
      surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p =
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
  rcases (actualRelativeChart_surface_target_iff G s p).mp hp with ⟨ho, hb⟩
  change (actualRelativeAdaptedNormalChart G s).chart.symm (surfaceMap d p) = _
  rw [← actualRelativeChart_zero_value G s p ho hb]
  exact (actualRelativeAdaptedNormalChart G s).chart.left_inv
    (actualRelativeChart_zero_source G s p ho hb)

/-- The full fiber formula, at all original model normal vectors. This is
a function identity; no claim that the whole fiber lies in F_L's domain is made. -/
theorem actualRelativeChart_fiber_formula (G : Geometry d) (s p : Surface d)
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
      (actualRelativeAdaptedNormalChart G s).chart
        (originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, v)) =
      relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v
  rw [actualRelativeAdaptedNormalChart_formula, originalFourCoordinateSplit.apply_symm_apply,
    actualBundleChart_symm_fiber G s p hp hb v]

/-- The actual affine normal coordinate curve is the SAME F_L quotient ray. -/
theorem actualRelativeChart_affine_fiber_formula (G : Geometry d) (s p : Surface d)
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
      (actualRelativeAdaptedNormalChart G s).chart
        (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p +
          t • normalInclusion v) =
      relativeLiftNormalMap G (TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) p
        (t • chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v t
  have hnew := (actualRelativeChart_surface_target_iff G s p).mpr ⟨hp, hb⟩
  have hcoords : originalFourCoordinateSplit
      (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p) =
      (extChartAt (𝓡 2) s p, (0 : Model 2)) := by
    rw [actualRelativeChart_surface_coordinates G s p hnew,
      originalFourCoordinateSplit.apply_symm_apply]
  have he : surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p +
        t • normalInclusion v =
      originalFourCoordinateSplit.symm (extChartAt (𝓡 2) s p, t • v) := by
    apply originalFourCoordinateSplit.injective
    rw [map_add, map_smul, hcoords, originalFourCoordinateSplit_normalInclusion,
      originalFourCoordinateSplit.apply_symm_apply]
    simp
  rw [he, actualRelativeChart_fiber_formula G s p hp hb, map_smul]

/-- Genuine ambient preferred-chart coordinates of an actual adapted-chart
differential. The equal target point is justified by its actual right inverse. -/
theorem chartDifferentialEquiv_preferred_fderiv (G : Geometry d)
    (C : AdaptedNormalChart G) (p : Surface d) (hp : surfaceMap d p ∈ C.chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ u : Model 4,
      preferredChartEquiv (𝓡 4) (surfaceMap d p) (chartDifferentialEquiv G C p hp u) =
        fderiv ℝ ((extChartAt (𝓡 4) (surfaceMap d p)) ∘ C.chart)
          (surfaceCoordinates G C p) u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro u
  let z := surfaceCoordinates G C p
  have hpoint : C.chart z = surfaceMap d p := C.chart.right_inv hp
  have hC : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart z :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds
      (C.chart.map_target hp))).mdifferentiableAt (by simp)
  have hW : writtenInExtChartAt 𝓘(ℝ, Model 4) (𝓡 4) z C.chart =
      (extChartAt (𝓡 4) (surfaceMap d p)) ∘ C.chart := by
    dsimp only [writtenInExtChartAt]
    simpa only [hpoint, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id]
  rw [chartDifferentialEquiv_apply, preferredChartEquiv_model_conversion,
    hC.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, hW]
  change tangentSpaceCastModel (𝓡 4) (surfaceMap d p)
    ((tangentSpaceCastModel (𝓡 4) (C.chart z)).symm
      (fderiv ℝ ((extChartAt (𝓡 4) (surfaceMap d p)) ∘ C.chart) z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)))) = _
  rw [hpoint]
  simp only [ContinuousLinearEquiv.apply_symm_apply, z]

/-- The full actual normal linear map is L on the SAME original chart
quotient frame. It follows from equality of two actual curve derivatives. -/
theorem actualRelativeChart_normalLinearMap (G : Geometry d) (s p : Surface d)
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
      chartNormalLinearMap G (actualRelativeAdaptedNormalChart G s) p
          ((actualRelativeChart_surface_target_iff G s p).mpr ⟨hp, hb⟩) v =
        actualRelativeQuotientLift G p
          (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hb v
  let C := actualRelativeAdaptedNormalChart G s
  let z := surfaceCoordinates G C p
  let a := surfaceMap d p
  let T : Model 4 → Model 4 := extChartAt (𝓡 4) a ∘ C.chart
  let eT := preferredChartEquiv (𝓡 4) a
  have hnew : a ∈ C.chart.target := (actualRelativeChart_surface_target_iff G s p).mpr ⟨hp, hb⟩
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
          (t • chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)))) := by
    funext t
    change extChartAt (𝓡 4) a (C.chart (z + t • normalInclusion v)) = _
    rw [actualRelativeChart_affine_fiber_formula G s p hp hb v t]
  have hray := relativeLiftNormalMap_ray_hasDerivAt G p
    (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)
  rw [← he] at hray
  have hrate : tangentCoordChange (𝓡 4) a a a
      (actualRelativeQuotientLift G p
        (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)) =
      eT (actualRelativeQuotientLift G p
        (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v)) := by rfl
  rw [hrate] at hray
  have hsame := hDline.unique hray
  apply eT.injective
  change eT (chartDifferentialEquiv G C p hnew (normalInclusion v)) = _
  rw [chartDifferentialEquiv_preferred_fderiv]
  exact hsame

/-- Each actual new normal frame vector equals the constructed relative
lift of the ORIGINAL normalized chart normal quotient class. -/
theorem actualRelativeChart_frame_eq_relativeLift (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hp : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target) (i : Fin 2),
      chartNormalFrame G (actualRelativeAdaptedNormalChart G s) p i =
        actualRelativeLiftNormalFrame G (givenNormalizedNormalCharts G s) p i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp i
  rcases (actualRelativeChart_surface_target_iff G s p).mp hp with ⟨ho, hb⟩
  have h := actualRelativeChart_normalLinearMap G s p ho hb
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [chartNormalLinearMap_basis] at h
  have hq : chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p ho
      (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (actualSurfaceTangentRange G p).mkQ
        (chartNormalFrame G (givenNormalizedNormalCharts G s) p i) :=
    chartNormalQuotientBasis_eq_original G (givenNormalizedNormalCharts G s) p ho i
  rw [hq] at h
  exact h

/-- Equality of actual quotient classes, without equating the old ambient
representative to the actual new lifted ambient frame. -/
theorem actualRelativeChart_frame_class (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ (hp : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target) (i : Fin 2),
      (actualSurfaceTangentRange G p).mkQ
          (chartNormalFrame G (actualRelativeAdaptedNormalChart G s) p i) =
        (actualSurfaceTangentRange G p).mkQ
          (chartNormalFrame G (givenNormalizedNormalCharts G s) p i) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro hp i
  rw [actualRelativeChart_frame_eq_relativeLift G s p hp i]
  exact actualRelativeLiftNormalFrame_class G (givenNormalizedNormalCharts G s) p i

/-- Positivity of the ACTUAL new chart normal differential with the original
surface-first orientation sign. Native end-frame isometry is not asserted. -/
theorem actualRelativeAdaptedNormalChart_positive (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    PositiveNormalChartCondition G (actualRelativeAdaptedNormalChart G s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro p hp v hv
  rw [actualRelativeChart_frame_eq_relativeLift G s p hp 0,
    actualRelativeChart_frame_eq_relativeLift G s p hp 1]
  exact actualRelativeLift_givenNormalizedFrame_positive G s p
    ((actualRelativeChart_surface_target_iff G s p).mp hp).1 v hv

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalFrame
end

end

/- Frozen original body 06: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionCurvature -/
section

/-!
The actual derivative and curvature of the SAME preferred-base pullback
connection. The map kappa is the original surface-coordinate map already
constructed, and the one-form is the actual original local normal connection.
The two derivative terms are computed with the ordinary chain/product rules;
the original definition of curvature then cancels the actual symmetric
second derivative of kappa. No curvature transformation or desired equality
is taken as an assumption.

This supplies the original localNormalCurvature convention on the entire
actual preferredNormalBaseDomain. It does not change the original quotient
metric, replace a native end frame, choose a new gauge, or assert a full
connection overlap/cone/product/Raw contract. Candidate source, unexecuted.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function
open scoped ContDiff
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionPullback


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionCurvature

variable {K : Representative} {d : ImmersedDisk K}

/-- The FULL derivative of the actual pulled-back one-form: both the derivative
of the original one-form and the second derivative of the actual base map
are retained. All coordinates and tangent directions are the original ones. -/
theorem preferredNormalConnectionPullback_fderiv_apply (G : Geometry d)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s)
    (v w : Model 2) :
    fderiv ℝ (preferredNormalConnectionPullback G s) y v w =
      fderiv ℝ (localNormalConnection G s) (preferredNormalBaseMap G s y)
          (fderiv ℝ (preferredNormalBaseMap G s) y v)
          (fderiv ℝ (preferredNormalBaseMap G s) y w) +
        localNormalConnection G s (preferredNormalBaseMap G s y)
          (fderiv ℝ (fderiv ℝ (preferredNormalBaseMap G s)) y v w) := by
  let k := preferredNormalBaseMap G s
  let a := localNormalConnection G s
  have hk : ContDiffAt ℝ ∞ k y := preferredNormalBaseMap_contDiffAt G s y hy
  have ha : ContDiffAt ℝ ∞ a (k y) :=
    localNormalConnection_contDiffAt G s (k y)
      (preferredNormalBaseMap_mem_axisDomain G s y hy)
  have hdk : DifferentiableAt ℝ (fderiv ℝ k) y :=
    (hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h := ((ha.differentiableAt (by simp)).hasFDerivAt.comp y
    (hk.differentiableAt (by simp)).hasFDerivAt).clm_comp hdk.hasFDerivAt
  have hvw := congrArg
    (fun D : Model 2 →L[ℝ] (Model 2 →L[ℝ] ℝ) => D v w) h.fderiv
  change fderiv ℝ (preferredNormalConnectionPullback G s) y v w =
    a (k y) (fderiv ℝ (fderiv ℝ k) y v w) +
      fderiv ℝ a (k y) (fderiv ℝ k y v) (fderiv ℝ k y w) at hvw
  simpa only [add_comm] using hvw

/-- The original curvature convention pulls back along the SAME actual kappa
on its whole genuine domain. The Hessian cancellation uses actual C-infinity
smoothness of that map, so no extra symmetry premise is introduced. -/
theorem preferredNormalConnectionPullback_curvature (G : Geometry d)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s)
    (v w : Model 2) :
    localNormalCurvature (preferredNormalConnectionPullback G s) y v w =
      localNormalCurvature (localNormalConnection G s) (preferredNormalBaseMap G s y)
        (fderiv ℝ (preferredNormalBaseMap G s) y v)
        (fderiv ℝ (preferredNormalBaseMap G s) y w) := by
  have hsym := (preferredNormalBaseMap_contDiffAt G s y hy).isSymmSndFDerivAt (by simp)
  unfold localNormalCurvature
  rw [preferredNormalConnectionPullback_fderiv_apply G s y hy v w,
    preferredNormalConnectionPullback_fderiv_apply G s y hy w v,
    hsym v w]
  ring

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionCurvature
end

end

/- Frozen original body 07: KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionTransition -/
section

/-!
The original derivative-defined connection law for the SAME actual F_L
adapted charts. First the actual new chart-normal quotient basis is proved
equal to the original normalized quotient basis at the same surface point.
The qualified identification of quotient change with the original
derivative-defined normalTransition then identifies the actual new
transition with old g composed with the actual kappa.

The actual base maps satisfy kappa_t o b_new = b_old o kappa_s on the entire
original chart overlap. This is differentiated on that actual overlap germ,
and the original plus-sign matrix connection law is pulled back with both
actual Jacobians. No desired transition/derivative/connection identity is
assumed. Original native-end Gram, relative gauge and metric, whole-model
extensions, full cone/product/Raw and final Euler obligations are separate.

Unexecuted candidate source. All original chart domains and surface points
are retained; no radius, time, or sign is replaced.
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
open KnotHolonomy.ContractRevision20261025.NativeGivenGeometryAdaptedCharts
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceCoordinateDerivative
open KnotHolonomy.ContractRevision20261025.NativeActualSurfaceOrientationCoefficient
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalChartGauge
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramSmooth
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGramNormalizer
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261025.NativeActualNormalConnectionCocycle
open KnotHolonomy.ContractRevision20261025.NativeActualLocalNormalConnection
open KnotHolonomy.ContractRevision20261025.NativeNormalCurvatureTensor
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalCharts
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalChartTransitions
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeAdaptedNormalFrame
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionPullback


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionTransition

variable {K : Representative} {d : ImmersedDisk K}

theorem originalFourCoordinateSplit_axisCoordinates (y : Model 2) :
    originalFourCoordinateSplit (axisCoordinates y) = (y, 0) := by
  rw [originalFourCoordinateSplit_eq_orderedSplit]
  exact coordinateSplit_axisCoordinates y

/-- The actual new chart uses precisely the preferred original surface base
coordinates at the same p, including every actual surface overlap point. -/
theorem actualRelativeChart_surface_baseCoordinates (G : Geometry d)
    (s p : Surface d)
    (hp : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target) :
    baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p) =
      fixedSurfaceChart G s p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p) =
    extChartAt (𝓡 2) s p
  rw [actualRelativeChart_surface_coordinates G s p hp,
    baseCoordinates_eq_coordinateSplit_fst, ← originalFourCoordinateSplit_eq_orderedSplit,
    originalFourCoordinateSplit.apply_symm_apply]

/-- Equality of the genuine new axis source and the full original preferred
base domain. No entire fiber or smaller domain is substituted. -/
theorem actualRelativeChart_axis_source_iff_preferredDomain (G : Geometry d)
    (s : Surface d) (y : Model 2) :
    axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source ↔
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
      actualRelativeChart_source_base_mem_preferredDomain G s (axisCoordinates y) hy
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
    exact actualRelativeChart_zero_source G s p hp hb

/-- Literal same-point axis evaluation in the actual new chart. -/
theorem actualRelativeChart_axis_point (G : Geometry d) (s : Surface d)
    (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) =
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
  exact actualRelativeChart_zero_value G s p hp hb

/-- Equality in the ORIGINAL tangent quotient, proved on the original two
basis vectors from the actual new chart differential. -/
theorem actualRelativeChart_quotientEquiv_eq_original (G : Geometry d)
    (s p : Surface d)
    (hp : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target) :
    chartNormalQuotientEquiv G (actualRelativeAdaptedNormalChart G s) p hp =
      chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p
        ((actualRelativeChart_surface_target_iff G s p).mp hp).1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext'
  intro i
  change chartNormalQuotientBasis G (actualRelativeAdaptedNormalChart G s) p hp i =
    chartNormalQuotientBasis G (givenNormalizedNormalCharts G s) p
      ((actualRelativeChart_surface_target_iff G s p).mp hp).1 i
  rw [chartNormalQuotientBasis_eq_original, chartNormalQuotientBasis_eq_original]
  exact actualRelativeChart_frame_class G s p hp i

/-- The ACTUAL derivative-defined normal transition has the same value as
the original quotient-frame transition at the SAME surface point. -/
theorem actualRelativeChart_normalTransition_at_surface (G : Geometry d)
    (s t p : Surface d)
    (hs : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target)
    (ht : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G t).chart.target) :
    normalTransition G (actualRelativeAdaptedNormalChart G s)
        (actualRelativeAdaptedNormalChart G t)
        (baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p)) =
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
  have hsold := ((actualRelativeChart_surface_target_iff G s p).mp hs).1
  have htold := ((actualRelativeChart_surface_target_iff G t p).mp ht).1
  apply ContinuousLinearMap.ext
  intro v
  rw [← chartNormalQuotientChange_eq_original G (actualRelativeAdaptedNormalChart G s)
      (actualRelativeAdaptedNormalChart G t) p hs ht v,
    ← chartNormalQuotientChange_eq_original G (givenNormalizedNormalCharts G s)
      (givenNormalizedNormalCharts G t) p hsold htold v]
  change (chartNormalQuotientEquiv G (actualRelativeAdaptedNormalChart G t) p ht).symm
      (chartNormalQuotientEquiv G (actualRelativeAdaptedNormalChart G s) p hs v) =
    (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G t) p htold).symm
      (chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hsold v)
  rw [actualRelativeChart_quotientEquiv_eq_original G s p hs,
    actualRelativeChart_quotientEquiv_eq_original G t p ht]

/-- Kappa recovers the old base coordinates of that same original p. -/
theorem preferredNormalBaseMap_actual_surface_coordinates (G : Geometry d)
    (s p : Surface d)
    (hp : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target) :
    preferredNormalBaseMap G s
        (baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p)) =
      baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s) p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := ((actualRelativeChart_surface_target_iff G s p).mp hp).2
  rw [actualRelativeChart_surface_baseCoordinates G s p hp]
  change baseCoordinates (surfaceCoordinates G (givenNormalizedNormalCharts G s)
    ((fixedSurfaceChart G s).symm (fixedSurfaceChart G s p))) = _
  rw [(fixedSurfaceChart G s).left_inv hb]

/-- The whole genuine new overlap maps into the corresponding original old
overlap. The point is exactly the original preferred-chart inverse. -/
theorem actualRelativeChart_overlap_original (G : Geometry d) (s t : Surface d)
    (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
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
  have hb := (actualRelativeChart_axis_source_iff_preferredDomain G s y).mp hy
  refine ⟨preferredNormalBaseMap_mem_axisDomain G s y hb, ?_⟩
  rw [preferredNormalBaseMap_axis_point G s y hb]
  have ht : surfaceMap d ((fixedSurfaceChart G s).symm y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target := by
    rwa [actualRelativeChart_axis_point G s y hb] at hyt
  exact ((actualRelativeChart_surface_target_iff G t _).mp ht).1

/-- The actual original derivative-defined normal transition in the new
coordinates is precisely old g composed with the same kappa. -/
theorem actualRelativeChart_normalTransition_pullback (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
    normalTransition G (actualRelativeAdaptedNormalChart G s)
        (actualRelativeAdaptedNormalChart G t) y =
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
  have hb := (actualRelativeChart_axis_source_iff_preferredDomain G s y).mp hy
  let p := (fixedSurfaceChart G s).symm y
  have hps : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target := by
    rw [← actualRelativeChart_axis_point G s y hb]
    exact (actualRelativeAdaptedNormalChart G s).chart.map_source hy
  have hpt : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G t).chart.target := by
    rwa [actualRelativeChart_axis_point G s y hb] at hyt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p) =
      y := by
    rw [actualRelativeChart_surface_baseCoordinates G s p hps]
    exact (fixedSurfaceChart G s).right_inv hb.1
  rw [← hbase, actualRelativeChart_normalTransition_at_surface G s t p hps hpt,
    preferredNormalBaseMap_actual_surface_coordinates G s p hps]

/-- The actual new base transition uses the ORIGINAL preferred surface chart
transition at every original axis overlap point. -/
theorem actualRelativeChart_baseTransition_preferred (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
    baseTransition G (actualRelativeAdaptedNormalChart G s)
        (actualRelativeAdaptedNormalChart G t) y =
      fixedSurfaceChart G t ((fixedSurfaceChart G s).symm y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb := (actualRelativeChart_axis_source_iff_preferredDomain G s y).mp hy
  let p := (fixedSurfaceChart G s).symm y
  have hps : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target := by
    rw [← actualRelativeChart_axis_point G s y hb]
    exact (actualRelativeAdaptedNormalChart G s).chart.map_source hy
  have hpt : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G t).chart.target := by
    rwa [actualRelativeChart_axis_point G s y hb] at hyt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p) =
      y := by
    rw [actualRelativeChart_surface_baseCoordinates G s p hps]
    exact (fixedSurfaceChart G s).right_inv hb.1
  calc
    baseTransition G (actualRelativeAdaptedNormalChart G s)
        (actualRelativeAdaptedNormalChart G t) y =
        baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G t) p) := by
      rw [← hbase]
      exact baseTransition_at_surface G (actualRelativeAdaptedNormalChart G s)
        (actualRelativeAdaptedNormalChart G t) p hps
    _ = fixedSurfaceChart G t p := actualRelativeChart_surface_baseCoordinates G t p hpt

/-- Exact commutation of the old and new base changes through the actual
kappa maps. Both sides represent the same original surface point. -/
theorem preferredNormalBaseMap_baseTransition_commute (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
    preferredNormalBaseMap G t
        (baseTransition G (actualRelativeAdaptedNormalChart G s)
          (actualRelativeAdaptedNormalChart G t) y) =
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
  have hb := (actualRelativeChart_axis_source_iff_preferredDomain G s y).mp hy
  let p := (fixedSurfaceChart G s).symm y
  have hps : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G s).chart.target := by
    rw [← actualRelativeChart_axis_point G s y hb]
    exact (actualRelativeAdaptedNormalChart G s).chart.map_source hy
  have hpt : surfaceMap d p ∈ (actualRelativeAdaptedNormalChart G t).chart.target := by
    rwa [actualRelativeChart_axis_point G s y hb] at hyt
  have hbase : baseCoordinates (surfaceCoordinates G (actualRelativeAdaptedNormalChart G s) p) =
      y := by
    rw [actualRelativeChart_surface_baseCoordinates G s p hps]
    exact (fixedSurfaceChart G s).right_inv hb.1
  have hpsold := ((actualRelativeChart_surface_target_iff G s p).mp hps).1
  rw [← hbase, baseTransition_at_surface G (actualRelativeAdaptedNormalChart G s)
      (actualRelativeAdaptedNormalChart G t) p hps,
    preferredNormalBaseMap_actual_surface_coordinates G t p hpt,
    preferredNormalBaseMap_actual_surface_coordinates G s p hps,
    baseTransition_at_surface G (givenNormalizedNormalCharts G s)
      (givenNormalizedNormalCharts G t) p hpsold]

/-- Differentiate the actual normal-transition germ, with the full original
Jacobian of kappa. No derivative identity is supplied as a premise. -/
theorem actualRelativeChart_normalTransition_fderiv (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
    fderiv ℝ (normalTransition G (actualRelativeAdaptedNormalChart G s)
        (actualRelativeAdaptedNormalChart G t)) y =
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
  let C := actualRelativeAdaptedNormalChart G s
  let D := actualRelativeAdaptedNormalChart G t
  let Co := givenNormalizedNormalCharts G s
  let Do := givenNormalizedNormalCharts G t
  have he : normalTransition G C D =ᶠ[𝓝 y]
      (normalTransition G Co Do ∘ preferredNormalBaseMap G s) := by
    filter_upwards [transition_overlap_eventually G C D y hy hyt] with z hz
    exact actualRelativeChart_normalTransition_pullback G s t z hz.1 hz.2
  have hold := actualRelativeChart_overlap_original G s t y hy hyt
  have hg : DifferentiableAt ℝ (normalTransition G Co Do) (preferredNormalBaseMap G s y) :=
    (normalTransition_smoothAt G Co Do (preferredNormalBaseMap G s y)
      hold.1 hold.2).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ (preferredNormalBaseMap G s) y :=
    (preferredNormalBaseMap_contDiffAt G s y
      ((actualRelativeChart_axis_source_iff_preferredDomain G s y).mp hy)).differentiableAt (by simp)
  have h : fderiv ℝ (normalTransition G C D) y =
      fderiv ℝ (normalTransition G Co Do ∘ preferredNormalBaseMap G s) y := he.fderiv_eq
  rw [fderiv_comp y hg hk] at h
  exact h

/-- Differentiate the actual commutative base-coordinate square on its
entire actual overlap, retaining both full actual Jacobians. -/
theorem preferredNormalBaseMap_baseTransition_fderiv (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
    (fderiv ℝ (preferredNormalBaseMap G t)
        (baseTransition G (actualRelativeAdaptedNormalChart G s)
          (actualRelativeAdaptedNormalChart G t) y)).comp
        (fderiv ℝ (baseTransition G (actualRelativeAdaptedNormalChart G s)
          (actualRelativeAdaptedNormalChart G t)) y) =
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
  let C := actualRelativeAdaptedNormalChart G s
  let D := actualRelativeAdaptedNormalChart G t
  let Co := givenNormalizedNormalCharts G s
  let Do := givenNormalizedNormalCharts G t
  let b := baseTransition G C D
  let bo := baseTransition G Co Do
  have he : (preferredNormalBaseMap G t ∘ b) =ᶠ[𝓝 y]
      (bo ∘ preferredNormalBaseMap G s) := by
    filter_upwards [transition_overlap_eventually G C D y hy hyt] with z hz
    exact preferredNormalBaseMap_baseTransition_commute G s t z hz.1 hz.2
  have hold := actualRelativeChart_overlap_original G s t y hy hyt
  have hb : DifferentiableAt ℝ b y :=
    (baseTransition_smoothAt G C D y hy hyt).differentiableAt (by simp)
  have hbo : DifferentiableAt ℝ bo (preferredNormalBaseMap G s y) :=
    (baseTransition_smoothAt G Co Do (preferredNormalBaseMap G s y)
      hold.1 hold.2).differentiableAt (by simp)
  have hks : DifferentiableAt ℝ (preferredNormalBaseMap G s) y :=
    (preferredNormalBaseMap_contDiffAt G s y
      ((actualRelativeChart_axis_source_iff_preferredDomain G s y).mp hy)).differentiableAt (by simp)
  have htarget : b y ∈ preferredNormalBaseDomain G t :=
    (actualRelativeChart_axis_source_iff_preferredDomain G t (b y)).mp
      (baseTransition_overlap_source G C D y hy hyt)
  have hkt : DifferentiableAt ℝ (preferredNormalBaseMap G t) (b y) :=
    (preferredNormalBaseMap_contDiffAt G t (b y) htarget).differentiableAt (by simp)
  have h : fderiv ℝ (preferredNormalBaseMap G t ∘ b) y =
      fderiv ℝ (bo ∘ preferredNormalBaseMap G s) y := he.fderiv_eq
  rw [fderiv_comp y hkt hb, fderiv_comp y hbo hks] at h
  exact h

/-- The full original plus-sign connection law for the ACTUAL new chart
normalTransition, its ACTUAL derivative, and its ACTUAL baseTransition.
The one-forms are precisely the constructed kappa pullbacks. -/
theorem preferredNormalConnectionPullback_original_transition (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeAdaptedNormalChart G s).chart.source)
    (hyt : (actualRelativeAdaptedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeAdaptedNormalChart G t).chart.target) :
    let g := normalTransition G (actualRelativeAdaptedNormalChart G s)
      (actualRelativeAdaptedNormalChart G t)
    let b := baseTransition G (actualRelativeAdaptedNormalChart G s)
      (actualRelativeAdaptedNormalChart G t)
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
  have hold := actualRelativeChart_overlap_original G s t y hy hyt
  have horiginal := localNormalConnection_original_transition G s t
    (preferredNormalBaseMap G s y) hold.1 hold.2
  refine ⟨?_, ?_⟩
  · rw [actualRelativeChart_normalTransition_pullback G s t y hy hyt]
    exact horiginal.1
  · intro v w
    have hbderiv := congrArg (fun D : Model 2 →L[ℝ] Model 2 => D v)
      (preferredNormalBaseMap_baseTransition_fderiv G s t y hy hyt)
    simp only [ContinuousLinearMap.comp_apply] at hbderiv
    simp only [actualRelativeChart_normalTransition_fderiv G s t y hy hyt,
      actualRelativeChart_normalTransition_pullback G s t y hy hyt,
      preferredNormalConnectionPullback_apply, ContinuousLinearMap.comp_apply]
    rw [preferredNormalBaseMap_baseTransition_commute G s t y hy hyt, hbderiv]
    exact horiginal.2 (fderiv ℝ (preferredNormalBaseMap G s) y v) w

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalConnectionTransition
end

end

