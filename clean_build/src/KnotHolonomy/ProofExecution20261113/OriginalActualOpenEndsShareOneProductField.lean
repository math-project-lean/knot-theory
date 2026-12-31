import KnotHolonomy.ProofExecution20261113.OriginalOpenEndCarriesTheFullPatchedProductMetric
import KnotHolonomy.ProofExecution20261113.OriginalGluingAtTheActualConeOrder
import KnotHolonomy.ProofExecution20261113.OriginalClosedSubtubesCarryAllPrescribedAdaptedCharts
import KnotHolonomy.ProofExecution20261113.OriginalRelativeNormalMetricGivesASmoothSquaredRadius

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open CompletionNativeEndNormalMetric
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open CompletionRelativeNormalMetric
open CompletionOrientedNormalFrame
open OriginalRelativeNormalDisksShareOnePositiveTubularRadius
open OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius
open OriginalRelativeTubeCarriesAdaptedNormalChartsOfOneRadius
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDGeometry

open OriginalOpenEndCarriesTheFullPatchedProductMetric
open OriginalGluingAtTheActualConeOrder

namespace KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndsShareOneProductField

-- At positive time, equality in the attached space forces equality of
-- boundary representatives. The two global collars have disjoint ranges.
set_option maxHeartbeats 900000 in
private theorem oppositeEnds {K : Representative} (d : ImmersedDisk K)
    (P Q : UnitS3 × Completion.PositiveTime) :
    openEndMap (d := d) true P ≠ openEndMap (d := d) false Q := by
  intro he
  rw [actual_openEnd_eq_attached_boundary, actual_openEnd_eq_attached_boundary] at he
  have ht : (0 : ℝ) < P.2.val := P.2.property
  have hu := positive_attachment_representative_is_unique
    (Completion.AmbientBoundary d) (Quotient.exact he) ht
  have hb : Completion.outerBoundary d P.1 = Completion.innerBoundary d Q.1 :=
    congrArg Prod.fst (Sum.inr.inj hu)
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
    ⟨(P.1, globalCollarTimeZero d), rfl⟩
    ⟨(Q.1, globalCollarTimeZero d), (congrArg Subtype.val hb).symm⟩

set_option maxHeartbeats 900000 in
private theorem readSide {K : Representative} (d : ImmersedDisk K)
    (e b : Bool) (P Q : UnitS3 × Completion.PositiveTime)
    (he : openEndMap (d := d) e P = openEndMap (d := d) b Q) : e = b := by
  cases e <;> cases b
  · rfl
  · exact (oppositeEnds d Q P he.symm).elim
  · exact (oppositeEnds d P Q he).elim
  · rfl

-- Pull disjointness back along the actual complement inclusion. We will
-- use this on all of both cylinders, even over the low part of the tube.
set_option maxHeartbeats 900000 in
private theorem separateSides :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let V : Bool → Set P := fun e => {q | q.val ∈ range (openEndMap (d := d) e)}
  Disjoint (V true) (V false) := by
  intro K d G P V
  apply Set.disjoint_left.mpr
  intro q hq hr
  obtain ⟨p, hp⟩ := hq
  obtain ⟨r, hr⟩ := hr
  exact oppositeEnds d p r (hp.trans hr.symm)

set_option maxHeartbeats 900000 in
private theorem highCoordinates :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let h : P → ℝ := fun q => actualCompletedHeight d q.val
  let O : Set P := {q | 1 / 2 < h q}
  let H : Set P := {q | 1 ≤ h q}
  IsClosed H ∧ IsOpen O ∧ H ⊆ O ∧
  ∀ q ∈ O, ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
    q.val = openEndMap (d := d) e p ∧ 1 / 2 < p.2.val := by
  intro K d G P h O H
  have hc : Continuous h :=
    (actualCompletedHeight_continuous d).comp continuous_subtype_val
  refine ⟨isClosed_le continuous_const hc, isOpen_lt continuous_const hc, ?_, ?_⟩
  · intro q hq
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1) hq
  · intro q hq
    obtain ⟨e, p, ht, he⟩ :=
      actual_completed_height_above_core_is_on_an_original_end d (1 / 2)
        (by norm_num) q.val hq
    exact ⟨e, p, he.symm, ht⟩

-- The compatibility premise of the open-union theorem refers to the
-- actual dependent fibres. Once the sides agree no comparison of
-- different representatives or different derivatives is needed.
set_option maxHeartbeats 900000 in
private theorem compatibleOnBothEnds :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let V : Bool → Set P := fun e => {q | q.val ∈ range (openEndMap (d := d) e)}
  ∀ C : Bool → ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    ∀ e b, ∀ q ∈ V e ∩ V b, ∀ u v, C e q u v = C b q u v := by
  intro K d G P V C e b q hq
  obtain ⟨p, hp⟩ := hq.1
  obtain ⟨r, hr⟩ := hq.2
  have heb : e = b := readSide d e b p r (hp.trans hr.symm)
  subst b
  exact fun _ _ => rfl

-- Keep the full union until the product identity has been transported.
-- Restricting the local sections to high points before this step would
-- lose the hypothesis demanded by the chart comparison.
set_option maxHeartbeats 900000 in
private theorem productOnUnion :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let V : Bool → Set P := fun e => {q | q.val ∈ range (openEndMap (d := d) e)}
  let O := ⋃ e, V e
  ∃ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ e, IsOpen (V e)) ∧
    (∀ q ∈ O, ∀ u v, B q u v = B q v u) ∧
    (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < B q u u) ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := by
  intro K d ν hν G P V O
  have hlocal : ∀ e : Bool, ∃ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen (V e) ∧
      (∀ q ∈ V e, ∀ u v, B q u v = B q v u) ∧
      (∀ q ∈ V e, ∀ u, u ≠ 0 → 0 < B q u u) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V e) ∧
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) :=
    fun e => openEndProductMetric d e ν hν
  choose C hC using hlocal
  have ho : ∀ e, IsOpen (V e) := fun e => (hC e).1
  obtain ⟨B, hsym, hpos, hsm, hrestrict⟩ :=
    (gluingAtConeOrder d ν hν).1.2 Bool V ho C
      (fun e => (hC e).2.1)
      (fun e => (hC e).2.2.1)
      (fun e => (hC e).2.2.2.1)
      (compatibleOnBothEnds d C)
  refine ⟨B, ho, hsym, hpos, hsm, ?_⟩
  intro e p hp v w
  have hmem : endPoint G e p hp ∈ V e := ⟨p, rfl⟩
  rw [hrestrict e _ hmem]
  exact (hC e).2.2.2.2 p hp v w

-- The restriction changes only the smoothness and positivity domain.
-- The field itself stays fixed at every point of the complement.
set_option maxHeartbeats 900000 in
private theorem restrictQuadratic
    (P : Type) [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (O U : Set P) (hOU : O ⊆ U)
    (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (hs : ∀ q ∈ U, ∀ u v, B q u v = B q v u)
    (hp : ∀ q ∈ U, ∀ u, u ≠ 0 → 0 < B q u u)
    (hm : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' U)) :
    (∀ q ∈ O, ∀ u v, B q u v = B q v u) ∧
    (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < B q u u) ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) := by
  refine ⟨fun q hq => hs q (hOU hq), fun q hq => hp q (hOU hq), ?_⟩
  exact hm.mono (Set.preimage_mono hOU)

-- Include the time-one slice in the prescribed closed set. The same
-- point also lies in the open set where the quadratic field is smooth.
set_option maxHeartbeats 900000 in
private theorem closedTailMembership :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let h : P → ℝ := fun q => actualCompletedHeight d q.val
  let H : Set P := {q | 1 ≤ h q}
  ∀ O : Set P, H ⊆ O →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 ≤ p.2.val)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      endPoint G e p hp ∈ H ∩ O := by
  intro K d G P h H O hsub e p ht hp
  have hh : endPoint G e p hp ∈ H := by
    change 1 ≤ actualCompletedHeight d (openEndMap (d := d) e p)
    rw [actualCompletedHeight_openEnd d e p]
    exact ht
  exact ⟨hh, hsub hh⟩

set_option maxHeartbeats 900000 in
theorem actualOpenEndsShareOneProductField :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let V : Bool → Set P := fun e => {q | q.val ∈ range (openEndMap (d := d) e)}
  let h : P → ℝ := fun q => actualCompletedHeight d q.val
  let O : Set P := {q | 1 / 2 < h q}
  let H : Set P := {q | 1 ≤ h q}
  (∀ e, IsOpen (V e)) ∧ Disjoint (V true) (V false) ∧
  (∀ q ∈ O, ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
       q.val = openEndMap (d := d) e p ∧ 1 / 2 < p.2.val) ∧
  (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 ≤ p.2.val)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      endPoint G e p hp ∈ H ∩ O) ∧
  ∃ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    IsClosed H ∧ IsOpen O ∧ H ⊆ O ∧
    (∀ q ∈ O, ∀ u v, B q u v = B q v u) ∧
    (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < B q u u) ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := by
  intro K d ν hν G P V h O H
  obtain ⟨hc, ho, hsub, hw⟩ := highCoordinates d
  obtain ⟨B, hV, hs, hp, hm, he⟩ := productOnUnion d ν hν
  have hcover : O ⊆ ⋃ e, V e := by
    intro q hq
    obtain ⟨e, p, heq, _⟩ := hw q hq
    exact Set.mem_iUnion.mpr ⟨e, p, heq.symm⟩
  obtain ⟨hs', hp', hm'⟩ :=
    restrictQuadratic P O (⋃ e, V e) hcover B hs hp hm
  exact ⟨hV, separateSides d, hw, closedTailMembership d O hsub,
    B, hc, ho, hsub, hs', hp', hm', he⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let V : Bool → Set P := fun e => {q | q.val ∈ range (openEndMap (d := d) e)}
  let h : P → ℝ := fun q => actualCompletedHeight d q.val
  let O : Set P := {q | 1 / 2 < h q}
  let H : Set P := {q | 1 ≤ h q}
  (∀ e, IsOpen (V e)) ∧ Disjoint (V true) (V false) ∧
  (∀ q ∈ O, ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
       q.val = openEndMap (d := d) e p ∧ 1 / 2 < p.2.val) ∧
  (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 ≤ p.2.val)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      endPoint G e p hp ∈ H ∩ O) ∧
  ∃ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    IsClosed H ∧ IsOpen O ∧ H ⊆ O ∧
    (∀ q ∈ O, ∀ u v, B q u v = B q v u) ∧
    (∀ q ∈ O, ∀ u, u ≠ 0 → 0 < B q u u) ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O) ∧
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := actualOpenEndsShareOneProductField

end KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndsShareOneProductField
