import KnotHolonomy.ProofExecution20261113.OriginalActualOpenEndsShareOneProductField
import KnotHolonomy.ProofExecution20261113.OriginalClosedMetricDataExtendFromCompatibleLocalQuadratics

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
open OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SphereIntegration
open ASDGeometry

open OriginalActualOpenEndsShareOneProductField
open OriginalClosedMetricDataExtendFromCompatibleLocalQuadratics

namespace KnotHolonomy.ProofExecution20261113.OriginalClosedTubeAndProductTailsShareOneSmoothMetric

-- Pull the closed set back to the complement. No closedness of the
-- complement in the completed ambient manifold is used here.
set_option maxHeartbeats 900000 in
private theorem tubeDomains :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (D : Completion.Surface d → AdaptedNormalChart G)
    (H₁ : Set (Completion.Ambient d)),
    IsClosed H₁ → H₁ ⊆ (⋃ a, (D a).chart.target) →
    let K₁ : Set P := {q | q.val ∈ H₁}
    let O₁ := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    IsClosed K₁ ∧ IsOpen O₁ ∧ K₁ ⊆ O₁ := by
  intro K d G P D H₁ hc hsub K₁ O₁
  have hi : Continuous (Subtype.val : P → Completion.Ambient d) :=
    continuous_subtype_val
  have hopen : IsOpen O₁ := by
    apply isOpen_iUnion
    intro a
    exact (D a).chart.open_target.preimage hi
  refine ⟨hc.preimage hi, hopen, ?_⟩
  intro q hq
  have hm : q.val ∈ ⋃ a, (D a).chart.target := hsub hq
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
  exact Set.mem_iUnion.mpr ⟨a, ha⟩

-- Recover the chart point with its two proofs. The off-axis condition
-- comes from the defining property of the complement, via surface_iff.
set_option maxHeartbeats 900000 in
private theorem recoverChartPoint :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (D : Completion.Surface d → AdaptedNormalChart G),
    let O₁ := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    ∀ q ∈ O₁, ∃ (a : Completion.Surface d) (z : Model 4)
        (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)),
      (D a).chart z = q.val ∧ normalChartPoint G (D a) z hz hn = q := by
  intro K d G P D O₁ q hq
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hq
  have ht : q.val ∈ (D a).chart.target := ha
  let z := (D a).chart.symm q.val
  have hz : z ∈ (D a).chart.source := (D a).chart.map_target ht
  have he : (D a).chart z = q.val := (D a).chart.right_inv ht
  have hn : ¬ (z 2 = 0 ∧ z 3 = 0) := by
    intro hzero
    have hsurf := ((D a).surface_iff z hz).mpr hzero
    rw [he] at hsurf
    exact q.property hsurf
  exact ⟨a, z, hz, hn, he, Subtype.ext he⟩

-- Compare the two bilinear forms in a single tangent fibre. Taking
-- preimages separately allows the two test vectors to be arbitrary.
set_option maxHeartbeats 900000 in
private theorem compareFibre
    {T : Type} (L : Model 4 → T) (hL : Bijective L)
    (f g : T → T → ℝ) (c : Model 4 → Model 4 → ℝ)
    (hf : ∀ u v, f (L u) (L v) = c u v)
    (hg : ∀ u v, g (L u) (L v) = c u v) :
    ∀ u v, f u v = g u v := by
  intro u v
  obtain ⟨x, hx⟩ := hL.surjective u
  obtain ⟨y, hy⟩ := hL.surjective v
  subst u
  subst v
  exact (hf x y).trans (hg x y).symm

-- This is the pointwise bridge between the two independent local
-- constructions. The comparison law receives the unrestricted product
-- identity for the chosen side, and the time bound only for p itself.
set_option maxHeartbeats 900000 in
private theorem agreeAtChartPoint :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G),
    ∀ B₁ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B₁ (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v)) →
    (∀ (a : Completion.Surface d) (e : Bool)
      (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u) (normalChartVector G (D a) z hz hn v) =
            coneTensor ν (b a) (A a) z u v) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
    ∀ (a : Completion.Surface d) (z : Model 4)
      (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      (D a).chart z = openEndMap (d := d) e p → 1 / 2 < p.2.val →
      let x := normalChartPoint G (D a) z hz hn
      ∀ u v : TangentSpace (𝓡 4) x, B₁ x u v = B x u v := by
  intro K d ν G P b A D B₁ B hcone hcompare hprod a z hz hn e p he ht x
  obtain ⟨hbij, hread⟩ := hcone a z hz hn
  have hread' := hcompare a e B (hprod e) z hz hn p he ht
  exact compareFibre (normalChartVector G (D a) z hz hn) hbij
    (fun u v => B₁ x u v) (fun u v => B x u v)
    (coneTensor ν (b a) (A a) z) hread hread'

-- First identify the two base points, then transport the entire
-- universally quantified assertion. No definitional identification of
-- tangent vectors over different chart representatives is required.
set_option maxHeartbeats 900000 in
private theorem agreeOnIntersection :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (D : Completion.Surface d → AdaptedNormalChart G),
    let O₁ := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    ∀ (O : Set P) (B₁ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q ∈ O, ∃ (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      q.val = openEndMap (d := d) e p ∧ 1 / 2 < p.2.val) →
    (∀ (a : Completion.Surface d) (z : Model 4)
      (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (e : Bool) (p : UnitS3 × Completion.PositiveTime),
      (D a).chart z = openEndMap (d := d) e p → 1 / 2 < p.2.val →
      let x := normalChartPoint G (D a) z hz hn
      ∀ u v : TangentSpace (𝓡 4) x, B₁ x u v = B x u v) →
    ∀ q ∈ O₁ ∩ O, ∀ u v : TangentSpace (𝓡 4) q, B₁ q u v = B q u v := by
  intro K d G P D O₁ O B₁ B hhigh hagree q hq
  obtain ⟨a, z, hz, hn, hval, hx⟩ := recoverChartPoint d D q hq.1
  obtain ⟨e, p, he, ht⟩ := hhigh q hq.2
  let agree : P → Prop := fun x =>
    ∀ u v : TangentSpace (𝓡 4) x, B₁ x u v = B x u v
  have hlocal : agree (normalChartPoint G (D a) z hz hn) :=
    hagree a z hz hn e p (hval.trans he) ht
  exact (congrArg agree hx).mp hlocal

-- Height on the closed prescribed set includes time one. Restricting
-- to the strict tail here gives the binders of ProductEndNormalForm.
set_option maxHeartbeats 900000 in
private theorem productOnTails :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ),
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  let H : Set P := {q | 1 ≤ actualCompletedHeight d q.val}
  let O : Set P := {q | 1 / 2 < actualCompletedHeight d q.val}
  (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 ≤ p.2.val)
      (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      endPoint G e p hp ∈ H ∩ O) →
  ∀ (g : SmoothMetric (n := 4) P) (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q ∈ H, ∀ u v, g.tensor q u v = B q u v) →
    (∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (_ht : 1 < p.2.val)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := by
  intro K d ν G P H O htail g B heq hprod e p ht hp v w
  have hh : endPoint G e p hp ∈ H := (htail e p ht.le hp).1
  have hread := heq (endPoint G e p hp) hh
    (endVector G e p hp v) (endVector G e p hp w)
  exact hread.trans (hprod e p hp v w)

set_option maxHeartbeats 900000 in
theorem closed_tube_and_product_tails_share_one_smooth_metric :
∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H₁ : Set (Completion.Ambient d)),
    IsClosed H₁ → H₁ ⊆ (⋃ a, (D a).chart.target) →
    let O₁ := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    ∀ B₁ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ q ∈ O₁, ∀ u v, B₁ q u v = B₁ q v u) →
    (∀ q ∈ O₁, ∀ u, u ≠ 0 → 0 < B₁ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₁ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₁) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B₁ (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v)) →
    (∀ (a : Completion.Surface d) (e : Bool)
      (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u) (normalChartVector G (D a) z hz hn v) =
            coneTensor ν (b a) (A a) z u v) →
    ∃ g : SmoothMetric (n := 4) P,
      (∀ q : P, q.val ∈ H₁ → ∀ u v, g.tensor q u v = B₁ q u v) ∧
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (_ht : 1 < p.2.val)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := by
  intro K d ν hν G P b A D H₁ hc₁ hsub₁ O₁ B₁ hs₁ hp₁ hm₁ hcone hcompare
  let K₁ : Set P := {q | q.val ∈ H₁}
  let h : P → ℝ := fun q => actualCompletedHeight d q.val
  let O : Set P := {q | 1 / 2 < h q}
  let H : Set P := {q | 1 ≤ h q}
  obtain ⟨hclosed, hopen, hinside⟩ := tubeDomains d D H₁ hc₁ hsub₁
  obtain ⟨_, _, hhigh, htail, B, hc, ho, hsub, hs, hp, hm, hprod⟩ :=
    actualOpenEndsShareOneProductField d ν hν
  have hagree : ∀ q ∈ O₁ ∩ O, ∀ u v : TangentSpace (𝓡 4) q,
      B₁ q u v = B q u v :=
    agreeOnIntersection d D O B₁ B hhigh
      (agreeAtChartPoint d ν b A D B₁ B hcone hcompare hprod)
  obtain ⟨g, hg₁, hg⟩ :=
    closed_metric_data_extend_from_compatible_local_quadratics.2 d
      K₁ H O₁ O hclosed hc hopen ho hinside hsub B₁ B
      hs₁ hp₁ hm₁ hs hp hm hagree
  exact ⟨g, hg₁, productOnTails d ν htail g B hg hprod⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (ν : ℕ), 0 < ν →
  let G := CompletionGeometryAssembly.geometryData d
  let P := ASDGeometry.Complement G
  ∀ (b : Completion.Surface d → SmoothMetric (n := 2) (Model 2))
    (A : Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ)
    (D : Completion.Surface d → AdaptedNormalChart G)
    (H₁ : Set (Completion.Ambient d)),
    IsClosed H₁ → H₁ ⊆ (⋃ a, (D a).chart.target) →
    let O₁ := ⋃ a, {q : P | q.val ∈ (D a).chart.target}
    ∀ B₁ : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
    (∀ q ∈ O₁, ∀ u v, B₁ q u v = B₁ q v u) →
    (∀ q ∈ O₁, ∀ u, u ≠ 0 → 0 < B₁ q u u) →
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) P => B₁ t.proj t.2 t.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' O₁) →
    (∀ (a : Completion.Surface d) (x : Model 4)
        (hx : x ∈ (D a).chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0)),
        Bijective (normalChartVector G (D a) x hx hn) ∧
        (∀ u v, B₁ (normalChartPoint G (D a) x hx hn)
          (normalChartVector G (D a) x hx hn u)
          (normalChartVector G (D a) x hx hn v) = coneTensor ν (b a) (A a) x u v)) →
    (∀ (a : Completion.Surface d) (e : Bool)
      (B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)) →
      ∀ (z : Model 4) (hz : z ∈ (D a).chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
        (p : UnitS3 × Completion.PositiveTime),
        (D a).chart z = openEndMap (d := d) e p →
        1 / 2 < p.2.val →
        ∀ u v, B (normalChartPoint G (D a) z hz hn)
          (normalChartVector G (D a) z hz hn u) (normalChartVector G (D a) z hz hn v) =
            coneTensor ν (b a) (A a) z u v) →
    ∃ g : SmoothMetric (n := 4) P,
      (∀ q : P, q.val ∈ H₁ → ∀ u v, g.tensor q u v = B₁ q u v) ∧
      ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
        (_ht : 1 < p.2.val)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        g.tensor (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := closed_tube_and_product_tails_share_one_smooth_metric

end KnotHolonomy.ProofExecution20261113.OriginalClosedTubeAndProductTailsShareOneSmoothMetric
