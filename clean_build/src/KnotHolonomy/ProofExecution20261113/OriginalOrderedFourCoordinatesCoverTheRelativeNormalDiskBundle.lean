import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
import KnotHolonomy.ProofExecution20261113.OriginalOrientedSurfaceChartsParametrizeEveryRelativeNormalDisk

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open OriginalOrientedSurfaceChartsParametrizeEveryRelativeNormalDisk

open private blockSplit blockChart base_value from
  KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle

private theorem normal_value (z : Model 4) :
    ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;> simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_left]

private theorem split_base (z : Model 4) :
    (blockSplit z).1 = ASDGeometry.baseCoordinates z := by
  rw [base_value]
  rfl

private theorem split_normal (z : Model 4) :
    (blockSplit z).2 = ASDGeometry.normalProjection z := by
  rw [normal_value]
  rfl

private theorem split_radius (z : Model 4) :
    ‖(blockSplit z).2‖ = ASDGeometry.normalRadius z := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private theorem split_axis (z : Model 4) :
    (blockSplit z).2 = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  constructor
  · intro h
    exact ⟨congrArg (fun v : Model 2 => v 0) h,
      congrArg (fun v : Model 2 => v 1) h⟩
  · rintro ⟨ha, hb⟩
    rw [split_normal, normal_value]
    ext i
    fin_cases i <;> simp [ha, hb]

private theorem inverse_base (w : Model 2 × Model 2) :
    ASDGeometry.baseCoordinates (blockSplit.symm w) = w.1 := by
  rw [← split_base, blockSplit.apply_symm_apply]

private theorem inverse_normal (w : Model 2 × Model 2) :
    ASDGeometry.normalProjection (blockSplit.symm w) = w.2 := by
  rw [← split_normal, blockSplit.apply_symm_apply]

private theorem inverse_radius (w : Model 2 × Model 2) :
    ASDGeometry.normalRadius (blockSplit.symm w) = ‖w.2‖ := by
  rw [← split_radius, blockSplit.apply_symm_apply]

private theorem split_mem (s : Set (Model 2)) (r : ℝ) (z : Model 4) :
    blockSplit z ∈ s ×ˢ Metric.ball (0 : Model 2) r ↔
      ASDGeometry.baseCoordinates z ∈ s ∧ ASDGeometry.normalRadius z < r := by
  change (blockSplit z).1 ∈ s ∧ (blockSplit z).2 ∈ Metric.ball (0 : Model 2) r ↔ _
  rw [split_base, Metric.mem_ball, dist_zero_right, split_radius]

-- Compose the already restricted product chart with the fixed ordered
-- splitting. The latter is global, so the inverse target does not shrink.
set_option maxHeartbeats 700000 in
private theorem oneChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (r : ℝ), 0 < r → ∀ a : Completion.Surface d,
  ∃ L : PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞,
    L.source = {z | ASDGeometry.baseCoordinates z ∈ (surfaceChart d a).source ∧
      ASDGeometry.normalRadius z < r} ∧
    L.target = {x | x.proj ∈ localBaseSet d a ∧ q x < r ^ 2} ∧
    (∀ z,
      let p := surfaceChart d a (ASDGeometry.baseCoordinates z)
      L z = ⟨p, normalVector d a p (ASDGeometry.normalProjection z)⟩) ∧
    (∀ z ∈ L.source, q (L z) = ASDGeometry.normalRadius z ^ 2 ∧
      ((L z).snd = 0 ↔ z 2 = 0 ∧ z 3 = 0)) ∧
    (∀ x, ASDGeometry.baseCoordinates (L.symm x) = (surfaceChart d a).symm x.proj ∧
      ASDGeometry.normalProjection (L.symm x) = normalCoordinates d a x.proj x.snd) ∧
    (∀ x ∈ L.target, ASDGeometry.normalRadius (L.symm x) ^ 2 = q x ∧
      (ASDGeometry.normalProjection (L.symm x) = 0 ↔ x.snd = 0)) ∧
    (∀ p ∈ localBaseSet d a, (⟨p, 0⟩ : NormalTotal d) ∈ L.target ∧
      ASDGeometry.normalProjection (L.symm ⟨p, 0⟩) = 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro r hr a
  obtain ⟨P, _, _, hf, hg, hn, hn', hrestrict, _⟩ :=
    oriented_surface_charts_parametrize_every_relative_normal_disk d a
  obtain ⟨R, hs, ht, hR, hRi, _, _, _, hzero, haxis, hinvAxis⟩ := hrestrict r hr
  let L := blockChart.trans R
  have hsource (z : Model 4) : z ∈ L.source ↔ blockSplit z ∈ R.source := by
    change (z ∈ (univ : Set (Model 4)) ∧ blockSplit z ∈ R.source) ↔ _
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have htarget : L.target = R.target := by
    ext x
    change (x ∈ R.target ∧ R.symm x ∈ (univ : Set (Model 2 × Model 2))) ↔ _
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have hval (z : Model 4) : L z = P (blockSplit z) := hR _
  have hsymm (x : NormalTotal d) : L.symm x = blockSplit.symm (P.symm x) :=
    congrArg blockSplit.symm (hRi x)
  have hcoords (x : NormalTotal d) :
      ASDGeometry.baseCoordinates (L.symm x) = (surfaceChart d a).symm x.proj ∧
      ASDGeometry.normalProjection (L.symm x) = normalCoordinates d a x.proj x.snd := by
    rw [hsymm, inverse_base, inverse_normal, hg]
    exact ⟨rfl, rfl⟩
  refine ⟨L, ?_, htarget.trans ht, ?_, ?_, hcoords, ?_, ?_⟩
  · ext z
    rw [hsource, hs]
    exact split_mem _ _ _
  · intro z
    rw [hval, hf, split_base, split_normal]
  · intro z hz
    have hw := (hsource z).mp hz
    constructor
    · have hfull : blockSplit z ∈ (surfaceChart d a).source ×ˢ
          (Set.univ : Set (Model 2)) := by
        rw [hs] at hw
        exact ⟨hw.1, mem_univ _⟩
      rw [hval, ← split_radius z]
      exact hn (blockSplit z) hfull
    · exact (haxis _ hw).trans (split_axis z)
  · intro x hx
    rw [htarget] at hx
    constructor
    · have hp : x.proj ∈ localBaseSet d a := by
        rw [ht] at hx
        exact hx.1
      rw [hsymm, inverse_radius]
      exact hn' x hp
    · change ASDGeometry.normalProjection (blockSplit.symm (R.symm x)) = 0 ↔ _
      rw [inverse_normal]
      exact hinvAxis x hx
  · intro p hp
    obtain ⟨hx, h⟩ := hzero p hp
    rw [htarget]
    refine ⟨hx, ?_⟩
    change ASDGeometry.normalProjection (blockSplit.symm (R.symm ⟨p, 0⟩)) = 0
    rw [inverse_normal, h]

-- Coverage uses the base point of the given normal vector itself. This
-- works even when there is no single globally preferred surface chart.
set_option maxHeartbeats 700000 in
private theorem cover :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ (r : ℝ) (L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞),
    (∀ a, (L a).target = {x | x.proj ∈ localBaseSet d a ∧ q x < r ^ 2}) →
    (⋃ a, (L a).target) = {x | q x < r ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro r L ht
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    rw [ht] at ha
    exact ha.2
  · intro hx
    apply Set.mem_iUnion.mpr
    refine ⟨x.proj, ?_⟩
    rw [ht]
    exact ⟨localBaseSet_self d x.proj, hx⟩

set_option maxHeartbeats 700000 in
theorem ordered_four_coordinates_cover_the_relative_normal_disk_bundle :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ r : ℝ, 0 < r →
  ∃ L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞,
    (∀ a : Completion.Surface d,
      (L a).source = {z | ASDGeometry.baseCoordinates z ∈ (surfaceChart d a).source ∧
        ASDGeometry.normalRadius z < r} ∧
      (L a).target = {x | x.proj ∈ localBaseSet d a ∧ q x < r ^ 2} ∧
      (∀ z,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates z)
        (L a) z = ⟨p, normalVector d a p (ASDGeometry.normalProjection z)⟩) ∧
      (∀ z ∈ (L a).source, q ((L a) z) = ASDGeometry.normalRadius z ^ 2 ∧
        (((L a) z).snd = 0 ↔ z 2 = 0 ∧ z 3 = 0)) ∧
      (∀ x, ASDGeometry.baseCoordinates ((L a).symm x) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((L a).symm x) = normalCoordinates d a x.proj x.snd) ∧
      (∀ x ∈ (L a).target, ASDGeometry.normalRadius ((L a).symm x) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((L a).symm x) = 0 ↔ x.snd = 0)) ∧
      (∀ p ∈ localBaseSet d a, (⟨p, 0⟩ : NormalTotal d) ∈ (L a).target ∧
        ASDGeometry.normalProjection ((L a).symm ⟨p, 0⟩) = 0)) ∧
    (⋃ a, (L a).target) = {x | q x < r ^ 2} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro r hr
  choose L hL using oneChart d r hr
  exact ⟨L, hL, cover d r L (fun a => (hL a).2.1)⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ r : ℝ, 0 < r →
  ∃ L : Completion.Surface d → PartialDiffeomorph 𝓘(ℝ, Model 4) J (Model 4) (NormalTotal d) ∞,
    (∀ a : Completion.Surface d,
      (L a).source = {z | ASDGeometry.baseCoordinates z ∈ (surfaceChart d a).source ∧
        ASDGeometry.normalRadius z < r} ∧
      (L a).target = {x | x.proj ∈ localBaseSet d a ∧ q x < r ^ 2} ∧
      (∀ z,
        let p := surfaceChart d a (ASDGeometry.baseCoordinates z)
        (L a) z = ⟨p, normalVector d a p (ASDGeometry.normalProjection z)⟩) ∧
      (∀ z ∈ (L a).source, q ((L a) z) = ASDGeometry.normalRadius z ^ 2 ∧
        (((L a) z).snd = 0 ↔ z 2 = 0 ∧ z 3 = 0)) ∧
      (∀ x, ASDGeometry.baseCoordinates ((L a).symm x) = (surfaceChart d a).symm x.proj ∧
        ASDGeometry.normalProjection ((L a).symm x) = normalCoordinates d a x.proj x.snd) ∧
      (∀ x ∈ (L a).target, ASDGeometry.normalRadius ((L a).symm x) ^ 2 = q x ∧
        (ASDGeometry.normalProjection ((L a).symm x) = 0 ↔ x.snd = 0)) ∧
      (∀ p ∈ localBaseSet d a, (⟨p, 0⟩ : NormalTotal d) ∈ (L a).target ∧
        ASDGeometry.normalProjection ((L a).symm ⟨p, 0⟩) = 0)) ∧
    (⋃ a, (L a).target) = {x | q x < r ^ 2} := ordered_four_coordinates_cover_the_relative_normal_disk_bundle

end KnotHolonomy.ProofExecution20261113.OriginalOrderedFourCoordinatesCoverTheRelativeNormalDiskBundle
