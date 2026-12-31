import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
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
open OriginalCompletedNormalBundleHasSmoothQuotientCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalWeightedNormalCoordinatesHaveTheirVerticalDerivative

-- Vanishing on a base neighborhood pulls back to a neighborhood of
-- every point in its fiber, even where this particular chart is absent.
private theorem outsideSupport {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (ρ : Completion.Surface d → ℝ)
    (x : NormalTotal d) (hx : x.proj ∉ tsupport ρ) :
    (fun y : NormalTotal d =>
      ρ y.proj • localQuotientCoordinate d a y.proj y.snd) =ᶠ[𝓝 x] 0 := by
  have hρ : ρ =ᶠ[𝓝 x.proj] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hπ : Tendsto (TotalSpace.proj : NormalTotal d → Completion.Surface d)
      (𝓝 x) (𝓝 x.proj) := (normalTotal_proj_continuous d).continuousAt
  filter_upwards [hρ.comp_tendsto hπ] with y hy
  change ρ y.proj = 0 at hy
  change ρ y.proj • localQuotientCoordinate d a y.proj y.snd = 0
  rw [hy, zero_smul]

private theorem weightedSmooth :
    ∀ {K : Representative} (d : ImmersedDisk K)
      (a : Completion.Surface d) (ρ : Completion.Surface d → ℝ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ →
  tsupport ρ ⊆ localBaseSet d a →
  ContMDiff J 𝓘(ℝ, Model 2) ∞
    (fun x : NormalTotal d => ρ x.proj • localQuotientCoordinate d a x.proj x.snd) := by
  intro K d a ρ
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro hρ hs
  obtain ⟨_, _, hπ, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  obtain ⟨_, _, _, _, _, _, _, _, hc, _, _⟩ := hcharts a
  intro x
  by_cases hx : x.proj ∈ tsupport ρ
  · exact ((hρ.comp hπ).contMDiffAt (x := x)).smul (hc x (hs hx))
  · exact (contMDiffAt_const (c := (0 : Model 2))).congr_of_eventuallyEq
      (outsideSupport d a ρ x hx)

-- The third assertion below is the chart-domain hypothesis for a
-- translation. It is obtained from support control, without requiring
-- the unweighted coordinates to be continuous at the chart boundary.
private theorem sectionValues :
    ∀ {K : Representative} (d : ImmersedDisk K)
      (a : Completion.Surface d) (ρ : Completion.Surface d → ℝ),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let R := fun x : NormalTotal d => ρ x.proj • localQuotientCoordinate d a x.proj x.snd
  tsupport ρ ⊆ localBaseSet d a →
  (∀ p, R (z p) = 0) ∧
  (∀ p, p ∉ tsupport ρ → R =ᶠ[𝓝 (z p)] 0) ∧
  (∀ p, p ∉ localBaseSet d a → R =ᶠ[𝓝 (z p)] 0) := by
  intro K d a ρ
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro hs
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p
    change ρ p • localQuotientCoordinate d a p 0 = 0
    rw [map_zero, smul_zero]
  · intro p hp
    exact outsideSupport d a ρ (z p) hp
  · intro p hp
    exact outsideSupport d a ρ (z p) (fun h => hp (hs h))

-- A vertical slice uses an arbitrary chart b through p. It need not
-- be one of the charts chosen for the weighted coordinate family.
private theorem smoothSlice :
    ∀ {K : Representative} (d : ImmersedDisk K)
      (p b : Completion.Surface d) (hb : p ∈ localBaseSet d b),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d b p hb).symm v⟩
  ContMDiff 𝓘(ℝ, Model 2) J ∞ γ ∧
    γ 0 = (⟨p, 0⟩ : NormalTotal d) ∧
    (∀ v, (γ v).proj = p) ∧
    (∀ v, quotientTrivialization d b (γ v) = (p, v)) := by
  intro K d p b hb
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let e := quotientTrivialization d b
  let L := localFiberEquiv d b p hb
  let γ : Model 2 → NormalTotal d := fun v => ⟨p, L.symm v⟩
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  obtain ⟨_, _, _, _, _, _, _, _, _, hi, hvalues⟩ := hcharts b
  obtain ⟨hf, hγ, _, hzero⟩ := hvalues p hb
  have hcomp : γ = e.toOpenPartialHomeomorph.symm ∘ (fun v : Model 2 => (p, v)) :=
    funext fun v => (hγ v).symm
  have hpair : ContMDiff 𝓘(ℝ, Model 2) J ∞ (fun v : Model 2 => (p, v)) :=
    (contMDiff_const (c := p)).prodMk contMDiff_id
  refine ⟨?_, (hγ 0).symm.trans hzero, fun _ => rfl, ?_⟩
  · change ContMDiff 𝓘(ℝ, Model 2) J ∞ γ
    rw [hcomp]
    intro v
    exact (hi p hb v).comp v (hpair.contMDiffAt (x := v))
  · intro v
    exact (hf (L.symm v)).trans (congrArg (fun w => (p, w)) (L.apply_symm_apply v))

-- As a map on the model fiber the full composite is continuous linear.
-- This gives the derivative as a map, and not only on basis directions.
private theorem sliceDerivative :
    ∀ {K : Representative} (d : ImmersedDisk K)
      (a : Completion.Surface d) (ρ : Completion.Surface d → ℝ)
      (p b : Completion.Surface d) (hb : p ∈ localBaseSet d b),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let R := fun x : NormalTotal d => ρ x.proj • localQuotientCoordinate d a x.proj x.snd
  let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d b p hb).symm v⟩
  let D := ρ p • (localQuotientCoordinate d a p).comp
    (localFiberEquiv d b p hb).symm.toContinuousLinearMap
  R ∘ γ = ⇑D ∧ fderiv ℝ (R ∘ γ) 0 = D ∧
    ∀ v : Model 2, fderiv ℝ (R ∘ γ) 0 v =
      ρ p • localQuotientCoordinate d a p ((localFiberEquiv d b p hb).symm v) := by
  intro K d a ρ p b hb
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let D : Model 2 →L[ℝ] Model 2 := ρ p • (localQuotientCoordinate d a p).comp
    (localFiberEquiv d b p hb).symm.toContinuousLinearMap
  have hD : fderiv ℝ D 0 = D := D.fderiv
  exact ⟨rfl, hD, fun v => congrArg (fun L : Model 2 →L[ℝ] Model 2 => L v) hD⟩

-- The lift at a represents the original quotient vector. Its projection
-- into the chart b therefore reads the vector in b, independently of a.
private theorem readLiftInChart :
    ∀ {K : Representative} (d : ImmersedDisk K) (p a b : Completion.Surface d)
      (_ha : p ∈ localBaseSet d a) (hb : p ∈ localBaseSet d b),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∀ q : CompletedNormalFiber d p,
    localProjection d b p (localLift d a p (localQuotientCoordinate d a p q)) =
      localFiberEquiv d b p hb q := by
  intro K d p a b ha hb
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro q
  have hc : localQuotientCoordinate d a p q = localFiberEquiv d a p ha q :=
    congrArg Prod.snd (quotientTrivialization_fiber d a p ha q)
  have hq : (completedTangentImage d p).mkQ
      (localLift d a p (localQuotientCoordinate d a p q)) = q := by
    apply (localFiberEquiv d a p ha).injective
    rw [localFiberEquiv_mkQ, localProjection_lift d a p ha, hc]
  rw [← localFiberEquiv_mkQ d b p hb, hq]

-- At a point outside the selected base set, the weight vanishes. Thus
-- this single formula applies to every summand of a finite translation.
private theorem projectedDerivative :
    ∀ {K : Representative} (d : ImmersedDisk K)
      (a : Completion.Surface d) (ρ : Completion.Surface d → ℝ)
      (p b : Completion.Surface d) (hb : p ∈ localBaseSet d b),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let R := fun x : NormalTotal d => ρ x.proj • localQuotientCoordinate d a x.proj x.snd
  let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d b p hb).symm v⟩
  tsupport ρ ⊆ localBaseSet d a →
  ∀ v : Model 2, localProjection d b p (localLift d a p (fderiv ℝ (R ∘ γ) 0 v)) =
    ρ p • v := by
  intro K d a ρ p b hb
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro hs v
  have hd := (sliceDerivative d a ρ p b hb).2.2 v
  rw [hd, map_smul, map_smul]
  by_cases ha : p ∈ localBaseSet d a
  · rw [readLiftInChart d p a b ha hb, ContinuousLinearEquiv.apply_symm_apply]
  · have hz : ρ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => ha (hs h))
    rw [hz, zero_smul, zero_smul]

-- The index type is unrestricted. The last equality can be specialized
-- to any finite subfamily, including a partition with total weight one.
theorem weighted_normal_coordinates_have_their_vertical_derivative :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ {ι : Type} (a : ι → Completion.Surface d) (ρ : ι → Completion.Surface d → ℝ),
    (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ i)) →
    (∀ i, tsupport (ρ i) ⊆ localBaseSet d (a i)) →
    let R := fun (i : ι) (x : NormalTotal d) =>
      ρ i x.proj • localQuotientCoordinate d (a i) x.proj x.snd
    (∀ i, ContMDiff J 𝓘(ℝ, Model 2) ∞ (R i)) ∧
    (∀ i p, R i (z p) = 0) ∧
    (∀ i p, ContMDiffAt J 𝓘(ℝ, Model 2) ∞ (R i) (z p)) ∧
    (∀ i p, p ∉ tsupport (ρ i) → R i =ᶠ[𝓝 (z p)] 0) ∧
    (∀ i p, p ∉ localBaseSet d (a i) → R i =ᶠ[𝓝 (z p)] 0) ∧
    (∀ i p, p ∉ localBaseSet d (a i) → ρ i p = 0) ∧
    ∀ (p b : Completion.Surface d) (hb : p ∈ localBaseSet d b),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d b p hb).symm v⟩
      ContMDiff 𝓘(ℝ, Model 2) J ∞ γ ∧
      γ 0 = z p ∧
      (∀ v, (γ v).proj = p) ∧
      (∀ v, quotientTrivialization d b (γ v) = (p, v)) ∧
      (∀ i,
        let D := ρ i p • (localQuotientCoordinate d (a i) p).comp
          (localFiberEquiv d b p hb).symm.toContinuousLinearMap
        R i ∘ γ = ⇑D ∧ fderiv ℝ (R i ∘ γ) 0 = D ∧
          ∀ v : Model 2, fderiv ℝ (R i ∘ γ) 0 v =
            ρ i p • localQuotientCoordinate d (a i) p ((localFiberEquiv d b p hb).symm v)) ∧
      (∀ i (hi : p ∈ localBaseSet d (a i)) (v : Model 2),
        fderiv ℝ (R i ∘ γ) 0 v = ρ i p • localFiberEquiv d (a i) p hi
          ((localFiberEquiv d b p hb).symm v)) ∧
      (∀ i (v : Model 2),
        localProjection d b p (localLift d (a i) p (fderiv ℝ (R i ∘ γ) 0 v)) = ρ i p • v) ∧
      ∀ (s : Finset ι) (v : Model 2),
        (∑ i ∈ s, localProjection d b p
          (localLift d (a i) p (fderiv ℝ (R i ∘ γ) 0 v))) = (∑ i ∈ s, ρ i p) • v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro ι a ρ hρ hs
  have smooth := fun i => weightedSmooth d (a i) (ρ i) (hρ i) (hs i)
  have axis := fun i => sectionValues d (a i) (ρ i) (hs i)
  refine ⟨smooth, fun i => (axis i).1, fun i _ => (smooth i).contMDiffAt,
    fun i => (axis i).2.1, fun i => (axis i).2.2, ?_, ?_⟩
  · intro i p hp
    exact image_eq_zero_of_notMem_tsupport (fun h => hp (hs i h))
  intro p b hb
  obtain ⟨hγ, hzero, hbase, hchart⟩ := smoothSlice d p b hb
  have hterm := fun i => projectedDerivative d (a i) (ρ i) p b hb (hs i)
  refine ⟨hγ, hzero, hbase, hchart, fun i => sliceDerivative d (a i) (ρ i) p b hb,
    ?_, hterm, ?_⟩
  · intro i hi v
    have hd := (sliceDerivative d (a i) (ρ i) p b hb).2.2 v
    have hc := congrArg Prod.snd (quotientTrivialization_fiber d (a i) p hi
      ((localFiberEquiv d b p hb).symm v))
    exact hd.trans (congrArg (fun u : Model 2 => ρ i p • u) hc)
  intro s v
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => hterm i v

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ {ι : Type} (a : ι → Completion.Surface d) (ρ : ι → Completion.Surface d → ℝ),
    (∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ρ i)) →
    (∀ i, tsupport (ρ i) ⊆ localBaseSet d (a i)) →
    let R := fun (i : ι) (x : NormalTotal d) =>
      ρ i x.proj • localQuotientCoordinate d (a i) x.proj x.snd
    (∀ i, ContMDiff J 𝓘(ℝ, Model 2) ∞ (R i)) ∧
    (∀ i p, R i (z p) = 0) ∧
    (∀ i p, ContMDiffAt J 𝓘(ℝ, Model 2) ∞ (R i) (z p)) ∧
    (∀ i p, p ∉ tsupport (ρ i) → R i =ᶠ[𝓝 (z p)] 0) ∧
    (∀ i p, p ∉ localBaseSet d (a i) → R i =ᶠ[𝓝 (z p)] 0) ∧
    (∀ i p, p ∉ localBaseSet d (a i) → ρ i p = 0) ∧
    ∀ (p b : Completion.Surface d) (hb : p ∈ localBaseSet d b),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d b p hb).symm v⟩
      ContMDiff 𝓘(ℝ, Model 2) J ∞ γ ∧
      γ 0 = z p ∧
      (∀ v, (γ v).proj = p) ∧
      (∀ v, quotientTrivialization d b (γ v) = (p, v)) ∧
      (∀ i,
        let D := ρ i p • (localQuotientCoordinate d (a i) p).comp
          (localFiberEquiv d b p hb).symm.toContinuousLinearMap
        R i ∘ γ = ⇑D ∧ fderiv ℝ (R i ∘ γ) 0 = D ∧
          ∀ v : Model 2, fderiv ℝ (R i ∘ γ) 0 v =
            ρ i p • localQuotientCoordinate d (a i) p ((localFiberEquiv d b p hb).symm v)) ∧
      (∀ i (hi : p ∈ localBaseSet d (a i)) (v : Model 2),
        fderiv ℝ (R i ∘ γ) 0 v = ρ i p • localFiberEquiv d (a i) p hi
          ((localFiberEquiv d b p hb).symm v)) ∧
      (∀ i (v : Model 2),
        localProjection d b p (localLift d (a i) p (fderiv ℝ (R i ∘ γ) 0 v)) = ρ i p • v) ∧
      ∀ (s : Finset ι) (v : Model 2),
        (∑ i ∈ s, localProjection d b p
          (localLift d (a i) p (fderiv ℝ (R i ∘ γ) 0 v))) = (∑ i ∈ s, ρ i p) • v := weighted_normal_coordinates_have_their_vertical_derivative

end KnotHolonomy.ProofExecution20261113.OriginalWeightedNormalCoordinatesHaveTheirVerticalDerivative
