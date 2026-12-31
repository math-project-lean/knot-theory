import KnotHolonomy.ProofExecution20261113.OriginalFiniteNormalChartTranslationsRecoverThePrescribedDerivative
import KnotHolonomy.ProofExecution20261113.OriginalWeightedNormalCoordinatesHaveTheirVerticalDerivative
import KnotHolonomy.ProofExecution20261113.OriginalCutoffSeamDisksAreSmoothOnTheNormalAxis
import KnotHolonomy.ProofExecution20261113.OriginalNormalChartWeightsCompleteTheSeamCutoff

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
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open OriginalFiniteNormalChartTranslationsRecoverThePrescribedDerivative
open OriginalWeightedNormalCoordinatesHaveTheirVerticalDerivative
open OriginalCutoffSeamDisksAreSmoothOnTheNormalAxis
open OriginalNormalChartWeightsCompleteTheSeamCutoff

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalDisksHaveIdentityQuotientDerivative

-- Keep the weights at all centres, including the discarded ones. The
-- parameter of the finite translations will be the identity on the
-- surface. In particular no change of index can alter a fibre chart.
set_option maxHeartbeats 750000 in
private theorem finiteDisplacements :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∃ (s : Finset (Completion.Surface d))
    (ρ : Completion.Surface d → Completion.Surface d → ℝ)
    (R : Completion.Surface d → NormalTotal d → Model 2),
    (∀ i, ContMDiff J 𝓘(ℝ, Model 2) ∞ (R i)) ∧
    (∀ i p, R i (z p) = 0) ∧
    (∀ i p, p ∉ localBaseSet d i → R i =ᶠ[𝓝 (z p)] 0) ∧
    (∀ i p, p ∉ localBaseSet d i → ρ i p = 0) ∧
    (∀ p, τ p + ∑ i ∈ s, ρ i p = 1) ∧
    (∀ x : NormalTotal d, τ x.proj = 1 → ∀ i, R i x = 0) ∧
    ∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      ContMDiff 𝓘(ℝ, Model 2) J ∞ γ ∧
      γ 0 = z p ∧
      ∀ i (hi : p ∈ localBaseSet d i) (v : Model 2),
        fderiv ℝ (R i ∘ γ) 0 v = ρ i p • localFiberEquiv d i p hi
          ((localFiberEquiv d a p hp).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let τ : Completion.Surface d → ℝ := normalCutoff d
  obtain ⟨_, _, _, _, _, _, _, _, _, s, ρ,
    hρ, _, _, hsupp, _, _, _, _, _, _, hsum, hfixed, _⟩ :=
    the_normal_chart_weights_complete_the_seam_cutoff d
  let R : Completion.Surface d → NormalTotal d → Model 2 := fun i x =>
    ρ i x.proj • localQuotientCoordinate d i x.proj x.snd
  obtain ⟨hsmooth, hzero, _, _, hoff, hvanish, hslices⟩ :=
    weighted_normal_coordinates_have_their_vertical_derivative d
      (id : Completion.Surface d → Completion.Surface d) ρ hρ hsupp
  -- The equality here holds on the whole fibre. Smoothness of the
  -- translations themselves will only be needed on an open neighborhood.
  have hstop : ∀ x : NormalTotal d, τ x.proj = 1 → ∀ i, R i x = 0 := by
    intro x hx i
    change ρ i x.proj • localQuotientCoordinate d i x.proj x.snd = 0
    rw [hfixed x.proj hx i, zero_smul]
  refine ⟨s, ρ, R, hsmooth, hzero, hoff, hvanish, hsum, hstop, ?_⟩
  intro p a hp
  obtain ⟨hγ, hγ0, _, _, _, hderiv, _⟩ := hslices p a hp
  exact ⟨hγ, hγ0, hderiv⟩

-- Apply the chart translations once, before taking any vertical slice.
-- This gives one and the same map for every choice of observation chart.
set_option maxHeartbeats 1400000 in
private theorem translateCutoffMap :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∀ F₀ : NormalTotal d → Completion.Ambient d,
    (∀ p, F₀ (z p) = Completion.surfaceMap d p) →
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F₀ x) →
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      ∀ v, fderiv ℝ (localDefiningMap d a ∘ F₀ ∘ γ) 0 v = τ p • v) →
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    ∀ x : NormalTotal d, τ x.proj = 1 → F x = F₀ x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  dsimp only
  intro F₀ haxis hnear hstart
  obtain ⟨s, ρ, R, hsmooth, hzero, hoff, hvanish, hsum, hstop, hslices⟩ :=
    finiteDisplacements d
  have hR : ∀ i ∈ s, ∀ p, ∀ᶠ x in 𝓝 (z p),
      ContMDiffAt J 𝓘(ℝ, Model 2) ∞ (R i) x := by
    intro i _ p
    exact Eventually.of_forall (fun x => hsmooth i x)
  obtain ⟨F, hfix, haxis', hnear', hread⟩ :=
    finite_normal_chart_translations_recover_the_prescribed_derivative d
      J z F₀ haxis hnear s (id : Completion.Surface d → Completion.Surface d)
      R (fun i _ => hzero i) hR (fun i _ => hoff i)
  have hkeep : ∀ x : NormalTotal d, τ x.proj = 1 → F x = F₀ x := by
    intro x hx
    exact hfix x fun i _ => hstop x hx i
  refine ⟨F, haxis', hnear', ?_, hkeep⟩
  intro p a hp
  let γ : Model 2 → NormalTotal d :=
    fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
  let w : Completion.Surface d → ℝ := fun i => ρ i p
  obtain ⟨hγ, hγ0, hdiff⟩ := hslices p a hp
  have hw : ∀ i ∈ s, p ∉ localBaseSet d i → w i = 0 :=
    fun i _ => hvanish i p
  have hd : ∀ i ∈ s, ∀ hi : p ∈ localBaseSet d i, ∀ v : Model 2,
      fderiv ℝ (R i ∘ γ) 0 v = w i • localFiberEquiv d i p hi
        ((localFiberEquiv d a p hp).symm v) :=
    fun i _ => hdiff i
  have hone : τ p + ∑ i ∈ s, w i = 1 := hsum p
  have hγat : ContMDiffAt 𝓘(ℝ, Model 2) J ∞ γ 0 := hγ.contMDiffAt
  exact (hread p γ hγ0 hγat a hp).2.2.2 (τ p) w (hstart p a hp) hw hd hone

-- The open set witnessing the end conditions is chosen on the surface.
-- Its choice is independent of both the end label and the disk parameter.
set_option maxHeartbeats 750000 in
private theorem preservedSeam :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∀ F₀ F : NormalTotal d → Completion.Ambient d,
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d) (v : Model 2),
      F₀ ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t (τ (seamSurface d e t) • v)) →
    (∀ x : NormalTotal d, τ x.proj = 1 → F x = F₀ x) →
    ∀ U : Set (Completion.Surface d),
      IsOpen U → closedEnds d ⊆ U → U ⊆ seamDomain d →
      (∀ p ∈ U, τ p = 1) →
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    ∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let τ : Completion.Surface d → ℝ := normalCutoff d
  dsimp only
  intro F₀ F hdisk hkeep U hopen hends hsub hone
  have unchanged : ∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v := by
    intro e t ht v
    let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
    have hbase : τ x.proj = 1 := ht
    calc
      F x = F₀ x := hkeep x hbase
      _ = seamDiskMap d e t (τ (seamSurface d e t) • v) := hdisk e t v
      _ = seamDiskMap d e t v := by rw [ht, one_smul]
  refine ⟨unchanged, U, hopen, hends, hsub, hone, ?_⟩
  intro e t ht
  exact unchanged e t (hone _ ht)

set_option maxHeartbeats 750000 in
/-- The completed map on the total normal bundle agrees with the embedded
surface on its zero section. All the quotient charts read the identity
vertical derivative, and both prescribed families of end disks survive. -/
theorem completed_normal_disks_have_identity_quotient_derivative :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    ∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  obtain ⟨F₀, _, _, hdisk, haxis, _, hnear, hnormal,
    U, hopen, hends, hsub, hone, _⟩ :=
    cutoff_seam_disks_are_smooth_on_the_normal_axis d
  obtain ⟨F, hsurface, hsmooth, hidentity, hkeep⟩ :=
    translateCutoffMap d F₀ haxis hnear hnormal
  exact ⟨F, hsurface, hsmooth, hidentity,
    preservedSeam d F₀ F hdisk hkeep U hopen hends hsub hone⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  let τ : Completion.Surface d → ℝ := normalCutoff d
  ∃ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) ∧
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) ∧
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) ∧
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d),
      τ (seamSurface d e t) = 1 → ∀ v : Model 2,
      F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ = seamDiskMap d e t v) ∧
    ∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v := completed_normal_disks_have_identity_quotient_derivative

end KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalDisksHaveIdentityQuotientDerivative
