import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasASmoothTubularNeighborhood
import KnotHolonomy.ProofExecution20261113.OriginalClosedEndsDetectTheAmbientEndRegion
import KnotHolonomy.ProofExecution20261113.OriginalSmoothInverseExtendsAlongBothOpenEnds
import KnotHolonomy.ProofExecution20261113.OriginalBothSeamTubesGiveOneInjectiveOpenNeighborhood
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
open OriginalCompletedNormalBundleHasASmoothTubularNeighborhood
open OriginalClosedEndsDetectTheAmbientEndRegion
open OriginalSmoothInverseExtendsAlongBothOpenEnds
open OriginalBothSeamTubesGiveOneInjectiveOpenNeighborhood
open OriginalCompletedNormalBundleHasSmoothQuotientCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalTubularInverseReadsBothFullOpenEndDisks

-- The coordinate on the glued surface is a seam coordinate. Keep this
-- point unchanged in the fiber and transport only its projected value.
set_option maxHeartbeats 600000 in
private theorem readPositiveTime :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (U : Set (Completion.Surface d)), closedEnds d ⊆ U →
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
      ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t v) →
    ∀ E : Set (NormalTotal d),
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
      ∀ v : Model 2, ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) ∈ E) →
    ∀ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
    (∀ x ∈ E, F x ∈ interior (range (Completion.ambientEnd d)) →
      x ∈ T.source ∧ F x ∈ T.target ∧ T.symm (F x) = x) →
      ∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  dsimp only
  intro F U hclosed hseam E hE T hread e p v hv
  let t := (p.1, positiveToSeam d p.2)
  let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
  obtain ⟨hbase, hmem, hmap, hint⟩ :=
    (closed_ends_detect_the_ambient_end_region d).2.2.1 e p
  have ht : seamSurface d e t ∈ U := hclosed hmem
  have hx : x ∈ E := hE e t ht v hv
  have hval : F x = endDiskMap d e p v :=
    (hseam e t ht v).trans (congrFun hmap v)
  have hy : F x ∈ interior (range (Completion.ambientEnd d)) := by
    rw [hval]
    exact (hint v).1
  obtain ⟨hs, htarget, hinv⟩ := hread x hx hy
  rw [hval] at htarget hinv
  refine ⟨hs, hval, htarget, hinv, ?_⟩
  change projBase (T.symm (endDiskMap d e p v)) = endSurface d e p
  rw [hinv]
  exact hbase

-- The inverse at the surface is enough to rule out every other preimage
-- in the enlarged source, even where the old source did not contain x.
private theorem exactAxis {P X Y : Type} (z : P → X) (g : P → Y)
    (F : X → Y) (R : Y → X) (S : Set X)
    (hz : ∀ p, F (z p) = g p)
    (hg : ∀ p, R (g p) = z p)
    (hr : ∀ x ∈ S, R (F x) = x) :
    ∀ x ∈ S, ∀ p, F x = g p ↔ x = z p := by
  intro x hx p
  constructor
  · intro h
    exact (hr x hx).symm.trans ((congrArg R h).trans (hg p))
  · intro h
    exact (congrArg F h).trans (hz p)

-- Use the open set over the seam and the initial inverse for the same
-- map. Restricting the initial inverse alone could lose large end disks.
set_option maxHeartbeats 600000 in
private theorem enlargeInverse :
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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  ∀ (F : NormalTotal d → Completion.Ambient d)
    (U : Set (Completion.Surface d)), closedEnds d ⊆ U →
    (∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
      ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
        seamDiskMap d e t v) →
    IsOpen U → U ⊆ seamDomain d →
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    ∀ D : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
    range z ⊆ D.source → EqOn D F D.source →
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      ∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p := by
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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
  dsimp only
  intro F U hclosed hseam ho hdom haxis D hzero hD
  obtain ⟨_, hT₂, hproj, _, hfix, _, _⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  let : T2Space (NormalTotal d) := hT₂
  obtain ⟨E, hE, hinj, hloc, hends, hdisks⟩ :=
    both_seam_tubes_give_one_injective_open_neighborhood d U ho hclosed hdom F hseam
  obtain ⟨T, _, hz, heq, htarget, himage, hinv, hleft, hright, hinside, _, hread⟩ :=
    smooth_inverse_extends_along_both_open_ends d G J z F haxis D hzero hD
      E hE hinj hloc hends
  obtain ⟨hsmooth, hbase, hrecover, _⟩ := hread projBase hproj hfix
  have hpre := exactAxis z (Completion.surfaceMap d) F T.symm T.source
    haxis hinv hleft
  exact ⟨T, hz, heq, htarget, himage, hinv, hleft, hright, hpre, hsmooth,
    hbase, hrecover, readPositiveTime d F U hclosed hseam E hdisks T hinside⟩

-- The extended tubular inverse recovers the prescribed normal vectors
-- throughout each open end disk, with the original vertical derivative and
-- cutoff identities still valid for the same forward map.
set_option maxHeartbeats 600000 in
theorem tubular_inverse_reads_both_full_open_end_disks :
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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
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
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      ∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  obtain ⟨F, haxis, hnear, hnormal, hfixed, hU, hlocal, D, hz, heq, _⟩ :=
    completed_normal_bundle_has_a_smooth_tubular_neighborhood d
  refine ⟨F, haxis, hnear, hnormal, hfixed, hU, hlocal, ?_⟩
  obtain ⟨U, ho, hc, hd, _, hseam⟩ := hU
  exact enlargeInverse d F U hc hseam ho hd haxis D hz heq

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
  let projBase : NormalTotal d → Completion.Surface d := TotalSpace.proj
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
    (∃ U : Set (Completion.Surface d),
      IsOpen U ∧ closedEnds d ⊆ U ∧ U ⊆ seamDomain d ∧
      (∀ p ∈ U, τ p = 1) ∧
      ∀ (e : Bool) (t : Circle × Completion.SeamTime d), seamSurface d e t ∈ U →
        ∀ v : Model 2, F ⟨seamSurface d e t, seamNormalFrame d e t v⟩ =
          seamDiskMap d e t v) ∧
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) ∧
    ∃ T : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ T.source ∧
      EqOn T F T.source ∧
      T.target = F '' T.source ∧
      range (Completion.surfaceMap d) ⊆ T.target ∧
      (∀ p, T.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ T.source, T.symm (F x) = x) ∧
      (∀ y ∈ T.target, F (T.symm y) = y) ∧
      (∀ x ∈ T.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ T.symm) T.target ∧
      (∀ p, (projBase ∘ T.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ T.source, (projBase ∘ T.symm) (F x) = projBase x) ∧
      ∀ (e : Bool) (p : Circle × Completion.PositiveTime) (v : Model 2),
        ‖v‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
        let t := (p.1, positiveToSeam d p.2)
        let x : NormalTotal d := ⟨seamSurface d e t, seamNormalFrame d e t v⟩
        x ∈ T.source ∧ F x = endDiskMap d e p v ∧ endDiskMap d e p v ∈ T.target ∧
          T.symm (endDiskMap d e p v) = x ∧
          (projBase ∘ T.symm) (endDiskMap d e p v) = endSurface d e p := tubular_inverse_reads_both_full_open_end_disks

end KnotHolonomy.ProofExecution20261113.OriginalTubularInverseReadsBothFullOpenEndDisks
