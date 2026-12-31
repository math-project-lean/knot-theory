import KnotHolonomy.ProofExecution20261113.OriginalRelativeClosedNormalDisksOverCompactBasesAreCompact
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open OriginalASDLinearizationToNativeFredholm
open OriginalRelativeClosedNormalDisksOverCompactBasesAreCompact
open OriginalRelativeNormalMetricGivesASmoothSquaredRadius

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformRelativeTubeHasClosedSmallerImages

-- The bad part of a closed disk is cut out by a weak inequality.  Only
-- continuity on this disk is needed.  The compact minimum lemma also
-- covers the case in which the bad part is empty.
private theorem positiveGap {X : Type} [TopologicalSpace X]
    (D : Set X) (hD : IsCompact D) (q H : X → ℝ)
    (hq : Continuous q) (hH : ContinuousOn H D)
    (hpos : ∀ x ∈ D, 1 / 2 ≤ H x → 0 < q x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ D, q x < b → H x < 1 / 2 := by
  let A := D ∩ H ⁻¹' Ici (1 / 2 : ℝ)
  have hc : IsCompact A :=
    hH.upperSemicontinuousOn.isCompact_inter_preimage_Ici hD _
  have ha : ∀ x ∈ A, 0 < q x := fun x hx => hpos x hx.1 hx.2
  obtain ⟨b, hb, hmin⟩ := hc.exists_forall_le' hq.continuousOn ha
  refine ⟨b, hb, ?_⟩
  intro x hx hxb
  exact lt_of_not_ge fun hbad => (hmin x ⟨hx, hbad⟩).not_gt hxb

-- Convert a strict bound for the squared radius to a closed interval
-- of admissible (unsquared) radii inside the initial half disk.
private theorem chooseRadius {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ s : ℝ, 0 < s → s ≤ t →
      s ^ 2 ≤ (r / 2) ^ 2 ∧ s ^ 2 < b := by
  let t := min (r / 2) (Real.sqrt b / 2)
  have hsqrt := Real.sqrt_pos.2 hb
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hsqrt)
  have htr : t ≤ r / 2 := min_le_left _ _
  have htb : t < Real.sqrt b := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hsqrt)
  refine ⟨t, ht, htr.trans_lt (half_lt_self hr), ?_⟩
  intro s hs hst
  refine ⟨pow_le_pow_left₀ hs.le (hst.trans htr) 2, ?_⟩
  exact ((sq_lt_sq₀ hs.le hsqrt.le).mpr (hst.trans_lt htb)).trans_eq
    (Real.sq_sqrt hb.le)

-- On an ambient open sublevel it suffices to know a compact part of
-- the image which contains every point there.  Its complement gives
-- a neighborhood of every missing point in the sublevel.
private theorem closedByHeight {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (A : Set Y) (h : Y → ℝ) (hc : Continuous h)
    (hcover : ∀ L : ℝ, ∃ B : Set Y, IsCompact B ∧ B ⊆ A ∧
      ∀ y ∈ A, h y < L → y ∈ B) :
    IsClosed A := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨L, hL⟩ := exists_gt (h y)
  obtain ⟨B, hB, hBA, hAB⟩ := hcover L
  have hyB : y ∈ Bᶜ := fun hmem => hy (hBA hmem)
  have hneigh : h ⁻¹' Iio L ∈ 𝓝 y :=
    (isOpen_Iio.preimage hc).mem_nhds hL
  have havoid : Bᶜ ∈ 𝓝 y := hB.isClosed.isOpen_compl.mem_nhds hyB
  refine mem_of_superset (inter_mem hneigh havoid) ?_
  intro w hw hwA
  exact hw.2 (hAB w hwA hw.1)

-- A point over the core with nonzero height cannot be a zero vector.
-- This uses the actual value of the map on the zero section and the
-- original core formula for completed height.
set_option maxHeartbeats 600000 in
private theorem smallCoreHeight :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    ∀ r : ℝ, 0 < r → ContinuousOn F {x | q x < r ^ 2} →
    ∃ t : ℝ, 0 < t ∧ t < r ∧ ∀ s : ℝ, 0 < s → s ≤ t →
      ∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let C := range (Completion.surfaceCore d)
  dsimp only
  intro F hz r hr hF
  obtain ⟨_, hq, _, _, hpos, _, _, _, _, hc, _⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  obtain ⟨hdisk, _, hcore, _⟩ :=
    relative_closed_normal_disks_over_compact_bases_are_compact d
  let D := {x : NormalTotal d | x.proj ∈ C ∧ q x ≤ (r / 2) ^ 2}
  have hD : IsCompact D := hdisk C hc (r / 2) (half_pos hr).le
  have hhalf : (r / 2) ^ 2 < r ^ 2 :=
    (sq_lt_sq₀ (half_pos hr).le hr.le).mpr (half_lt_self hr)
  have hsub : D ⊆ {x | q x < r ^ 2} := fun _ hx => hx.2.trans_lt hhalf
  have hcont : ContinuousOn (h ∘ F) D :=
    (actualCompletedHeight_continuous d).comp_continuousOn (hF.mono hsub)
  have hbad (x : NormalTotal d) (hx : x ∈ D)
      (hh : 1 / 2 ≤ (h ∘ F) x) : 0 < q x := by
    apply (hpos x).mpr
    intro hsnd
    have heq : x = (⟨x.proj, 0⟩ : NormalTotal d) :=
      congrArg (fun v : CompletedNormalFiber d x.proj =>
        (⟨x.proj, v⟩ : NormalTotal d)) hsnd
    have hfx : F x = Completion.surfaceMap d x.proj := (congrArg F heq).trans (hz x.proj)
    have hv : h (F x) = 0 := (congrArg h hfx).trans (hcore x.proj hx.1)
    exact (show (0 : ℝ) < 1 / 2 by norm_num).not_ge (hh.trans_eq hv)
  obtain ⟨b, hb, hgap⟩ := positiveGap D hD q (h ∘ F) hq hcont hbad
  obtain ⟨t, ht, htr, htbound⟩ := chooseRadius hr hb
  refine ⟨t, ht, htr, ?_⟩
  intro s hs hst x hx hxs
  obtain ⟨hsmall, hstrict⟩ := htbound s hs hst
  exact hgap x ⟨hx, hxs.trans hsmall⟩ (hxs.trans_lt hstrict)

-- On the noncompact part of the base the assumed height equality
-- sends every point below L back to the surface sublevel at L.
-- No height identity is required on the core.
set_option maxHeartbeats 600000 in
private theorem closedAtRadius :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  ∀ F : NormalTotal d → Completion.Ambient d,
    ∀ r : ℝ, 0 < r → ContinuousOn F {x | q x < r ^ 2} →
    (∀ x : NormalTotal d, x.proj ∉ range (Completion.surfaceCore d) → q x < r ^ 2 →
      h (F x) = h (Completion.surfaceMap d x.proj)) →
    ∀ s : ℝ, 0 < s → s < r →
      IsClosed (F '' {x | q x ≤ s ^ 2}) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let C := range (Completion.surfaceCore d)
  dsimp only
  intro F r hr hF hheight s hs hsr
  let := G.ambientT2
  obtain ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ :=
    relative_normal_metric_gives_a_smooth_squared_radius d
  obtain ⟨hdisk, hlevels, _, _⟩ :=
    relative_closed_normal_disks_over_compact_bases_are_compact d
  let A := {x : NormalTotal d | q x ≤ s ^ 2}
  have hsq : s ^ 2 < r ^ 2 := (sq_lt_sq₀ hs.le hr.le).mpr hsr
  have hin : A ⊆ {x | q x < r ^ 2} := by
    intro x hx
    exact lt_of_le_of_lt hx hsq
  refine closedByHeight (F '' A) h (actualCompletedHeight_continuous d) ?_
  intro L
  let P := {p : Completion.Surface d | h (Completion.surfaceMap d p) ≤ L}
  let D := {x : NormalTotal d | x.proj ∈ C ∪ P ∧ q x ≤ s ^ 2}
  have hbase : IsCompact (C ∪ P) := hc.union (hlevels L)
  have hD : IsCompact D := hdisk (C ∪ P) hbase s hs.le
  have hDA : D ⊆ A := fun _ hx => hx.2
  have hFD : ContinuousOn F D := hF.mono (hDA.trans hin)
  refine ⟨F '' D, hD.image_of_continuousOn hFD, image_mono hDA, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hL
  refine ⟨x, ⟨?_, hx⟩, rfl⟩
  by_cases hxc : x.proj ∈ C
  · exact Or.inl hxc
  · have heq : h (F x) = h (Completion.surfaceMap d x.proj) :=
      hheight x hxc (hin hx)
    exact Or.inr (show h (Completion.surfaceMap d x.proj) ≤ L from heq.ge.trans hL.le)

set_option maxHeartbeats 600000 in
theorem uniform_relative_tube_has_closed_smaller_images :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    ∀ r : ℝ, 0 < r → ContinuousOn F {x | q x < r ^ 2} →
    (∀ x : NormalTotal d, x.proj ∉ range (Completion.surfaceCore d) → q x < r ^ 2 →
      h (F x) = h (Completion.surfaceMap d x.proj)) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧ ∀ s : ℝ, 0 < s → s ≤ r₀ →
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      IsClosed (F '' {x | q x ≤ s ^ 2}) := by
  intro K d
  dsimp only
  intro F hz r hr hF hheight
  obtain ⟨r₀, hpos, hlt, hsmall⟩ := smallCoreHeight d F hz r hr hF
  refine ⟨r₀, hpos, hlt, ?_⟩
  intro s hs hsr
  exact ⟨hsmall s hs hsr, closedAtRadius d F r hr hF hheight s hs (hsr.trans_lt hlt)⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  let h := actualCompletedHeight d
  let z : Completion.Surface d → NormalTotal d := fun p => ⟨p, 0⟩
  ∀ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    ∀ r : ℝ, 0 < r → ContinuousOn F {x | q x < r ^ 2} →
    (∀ x : NormalTotal d, x.proj ∉ range (Completion.surfaceCore d) → q x < r ^ 2 →
      h (F x) = h (Completion.surfaceMap d x.proj)) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧ ∀ s : ℝ, 0 < s → s ≤ r₀ →
      (∀ x : NormalTotal d, x.proj ∈ range (Completion.surfaceCore d) →
        q x ≤ s ^ 2 → h (F x) < 1 / 2) ∧
      IsClosed (F '' {x | q x ≤ s ^ 2}) := uniform_relative_tube_has_closed_smaller_images

end KnotHolonomy.ProofExecution20261113.OriginalUniformRelativeTubeHasClosedSmallerImages
