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
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionNormalMetricSeam
open OriginalCompletedNormalBundleHasSmoothQuotientCharts

namespace KnotHolonomy.ProofExecution20261113.OriginalEachSeamParametrizesItsEntireNormalBundle

local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)

-- These are the same ordered variables as for the ambient tube map.
-- In the normal bundle no restriction on the disk variable is needed.
private def lifted {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (z : Source × Completion.SeamTime d) : NormalTotal d :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ⟨seamSurface d e (z.1.1, z.2), seamNormalFrame d e (z.1.1, z.2) z.1.2⟩

-- Equality of the projections first identifies both circle and time.
-- The remaining equality lives in a single quotient fiber. Conversely
-- every point over this seam admits such a representative.
private theorem liftedImage {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (ho : IsOpenEmbedding (seamSurface d e)) :
    Function.Injective (lifted d e) ∧
    Set.range (lifted d e) =
      (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹'
        Set.range (seamSurface d e) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  constructor
  · rintro ⟨⟨s, v⟩, t⟩ ⟨⟨s', v'⟩, t'⟩ h
    have hp : seamSurface d e (s, t) = seamSurface d e (s', t') :=
      congrArg (TotalSpace.proj : NormalTotal d → Completion.Surface d) h
    have ht : (s, t) = (s', t') := ho.injective hp
    obtain ⟨hs, ht'⟩ := Prod.mk.inj ht
    subst s'
    subst t'
    have hq : seamNormalFrame d e (s, t) v = seamNormalFrame d e (s, t) v' :=
      (TotalSpace.mk_injective (F := Model 2) (E := CompletedNormalFiber d)
        (seamSurface d e (s, t))) h
    have hv := (seamNormalFrame d e (s, t)).injective hq
    subst v'
    rfl
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨(z.1.1, z.2), rfl⟩
    · rintro ⟨p, q⟩ hp
      change p ∈ Set.range (seamSurface d e) at hp
      obtain ⟨t, rfl⟩ := hp
      let v := (seamNormalFrame d e t).symm q
      refine ⟨((t.1, v), t.2), ?_⟩
      change (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) =
        ⟨seamSurface d e t, q⟩
      have hv : seamNormalFrame d e t v = q :=
        (seamNormalFrame d e t).apply_symm_apply q
      rw [hv]

-- In the chart at a, the second coordinate of the lifted point is
-- the actual chart frame applied to the original disk variable.
-- Expressing the lift by the inverse trivialization avoids any need
-- to compare derivatives of dependent pairs.
private theorem liftedSmooth :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ e : Bool, ContMDiff IT J ∞ (lifted d e) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro e
  let t : Source × Completion.SeamTime d → Circle × Completion.SeamTime d :=
    fun z => (z.1.1, z.2)
  let v : Source × Completion.SeamTime d → Model 2 := fun z => z.1.2
  let p := seamSurface d e ∘ t
  have ht : ContMDiff IT Completion.surfaceEndModel ∞ t :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hv : ContMDiff IT 𝓘(ℝ, Model 2) ∞ v := contMDiff_snd.comp contMDiff_fst
  have hp : ContMDiff IT (𝓡 2) ∞ p := (seamSurface_smooth d e).comp ht
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  intro x
  let a := p x
  let b := quotientTrivialization d a
  obtain ⟨_, hopen, ha, _, _, _, _, _, _, hs, hvalues⟩ := hcharts a
  have hbase : t x ∈ (seamSurface d e) ⁻¹' localBaseSet d a := ha
  have ho : IsOpen ((seamSurface d e) ⁻¹' localBaseSet d a) :=
    hopen.preimage (seamSurface_smooth d e).continuous
  have hL : ContMDiffAt IT 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (chartSeamLift d e a ∘ t) x :=
    ((chartSeamLift_smoothOn d e a).contMDiffAt (ho.mem_nhds hbase)).comp x (ht x)
  let w := fun z => chartSeamLift d e a (t z) (v z)
  have hw : ContMDiffAt IT 𝓘(ℝ, Model 2) ∞ w x := hL.clm_apply (hv x)
  have hb : ContMDiffAt J J ∞ b.toOpenPartialHomeomorph.symm (p x, w x) :=
    hs (p x) ha (w x)
  have hlocal : ContMDiffAt IT J ∞
      (fun z => b.toOpenPartialHomeomorph.symm (p z, w z)) x :=
    hb.comp x ((hp x).prodMk hw)
  have hnear : ∀ᶠ z in 𝓝 x, p z ∈ localBaseSet d a :=
    (hp x).continuousAt (hopen.mem_nhds ha)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnear] with z hz
  have hvz : w z = localFiberEquiv d a (p z) hz (seamNormalFrame d e (t z) (v z)) := by
    change chartSeamLift d e a (t z) (v z) = _
    rw [chartSeamLift_actual d e a (t z) hz]; rfl
  change lifted d e z = b.toOpenPartialHomeomorph.symm (p z, w z)
  have hval := (hvalues (p z) hz).2.1 (w z)
  change b.toOpenPartialHomeomorph.symm (p z, w z) =
    (⟨p z, (localFiberEquiv d a (p z) hz).symm (w z)⟩ : NormalTotal d) at hval
  rw [hval, hvz, ContinuousLinearEquiv.symm_apply_apply]; rfl

-- Here the equality of base points is eliminated before computing
-- the vector. The result has ordinary product coordinates and no
-- transports, so it can be used as a smooth local formula.
private theorem inverseFormula :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (e : Bool) (g : NormalTotal d → Source × Completion.SeamTime d),
    Function.LeftInverse g (lifted d e) →
    ∀ (a p : Completion.Surface d) (t : Circle × Completion.SeamTime d),
      seamSurface d e t = p → p ∈ localBaseSet d a →
      ∀ q : CompletedNormalFiber d p,
        g ⟨p, q⟩ =
          ((t.1, chartSeamInverse d e a t (localQuotientCoordinate d a p q)), t.2) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  dsimp only
  intro e g hg a p t ht hp q
  subst p
  let v := chartSeamInverse d e a t
    (localQuotientCoordinate d a (seamSurface d e t) q)
  have hv : seamNormalFrame d e t v = q := by
    change seamNormalFrame d e t
      ((chartSeamLift d e a t).inverse
        (localQuotientCoordinate d a (seamSurface d e t) q)) = q
    rw [chartSeamLift_actual d e a t hp, ContinuousLinearMap.inverse_equiv]
    simp [chartSeamFrame, localQuotientCoordinate, hp]
  have he : lifted d e ((t.1, v), t.2) = ⟨seamSurface d e t, q⟩ := by
    change (⟨seamSurface d e t, seamNormalFrame d e t v⟩ : NormalTotal d) = _
    rw [hv]
  exact (congrArg g he.symm).trans (hg ((t.1, v), t.2))

-- First invert the immersion on its open image. For a neighboring
-- normal vector take its projection, apply this inverse, and then
-- invert the chart frame at the recovered parameter.
private theorem inverseSmooth :
    ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (e : Bool) (g : NormalTotal d → Source × Completion.SeamTime d),
    IsOpenEmbedding (seamSurface d e) →
    Function.LeftInverse g (lifted d e) →
    ContMDiffOn J IT ∞ g
      ((TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹'
        Set.range (seamSurface d e)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro e g ho hg
  let φ := seamSurface d e
  have hi : IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ φ := by
    cases e
    · exact G.innerSurfaceSeam_immersion
    · exact G.outerSurfaceSeam_immersion
  obtain ⟨_, _, hproj, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  intro x hx
  change x.proj ∈ Set.range φ at hx
  obtain ⟨s, hs⟩ := hx
  let : Nonempty (Circle × Completion.SeamTime d) := ⟨s⟩
  let c := ho.toOpenPartialHomeomorph φ
  let χ : Completion.Surface d → Circle × Completion.SeamTime d := c.symm
  have htarget : x.proj ∈ c.target := by
    have hr : x.proj ∈ Set.range φ := ⟨s, hs⟩
    simpa [c, φ] using hr
  have hright : (φ ∘ χ) =ᶠ[𝓝 x.proj] id := by
    filter_upwards [c.open_target.mem_nhds htarget] with p hp
    exact c.right_inv hp
  have hχ : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ χ x.proj :=
    (ContMDiffAt.iff_comp_isImmersionAt (hi.isImmersionAt (χ x.proj))).2
      ⟨c.continuousAt_symm htarget, contMDiffAt_id.congr_of_eventuallyEq hright⟩
  let π₀ : NormalTotal d → Completion.Surface d := TotalSpace.proj
  let t := χ ∘ π₀
  let a := x.proj
  let q : NormalTotal d → Model 2 := fun y => localQuotientCoordinate d a y.proj y.snd
  obtain ⟨_, hopen, ha, _, _, _, _, _, hquot, _, _⟩ := hcharts a
  have hπ : ContMDiffAt J (𝓡 2) ∞ π₀ x := hproj x
  have ht : ContMDiffAt J Completion.surfaceEndModel ∞ t x := hχ.comp x hπ
  have hq : ContMDiffAt J 𝓘(ℝ, Model 2) ∞ q x := hquot x ha
  have hparam : ∀ᶠ y in 𝓝 x, seamSurface d e (t y) = y.proj :=
    hπ.continuousAt.eventually hright
  have hbase : ∀ᶠ y in 𝓝 x, y.proj ∈ localBaseSet d a :=
    hπ.continuousAt (hopen.mem_nhds ha)
  have htx : t x ∈ (seamSurface d e) ⁻¹' localBaseSet d a := by
    change seamSurface d e (t x) ∈ localBaseSet d a
    rw [hparam.self_of_nhds]
    exact ha
  have hset : IsOpen ((seamSurface d e) ⁻¹' localBaseSet d a) :=
    hopen.preimage (seamSurface_smooth d e).continuous
  have hL : ContMDiffAt J 𝓘(ℝ, Model 2 →L[ℝ] Model 2) ∞
      (chartSeamInverse d e a ∘ t) x :=
    ((chartSeamInverse_smoothOn d e a).contMDiffAt (hset.mem_nhds htx)).comp x ht
  let v := fun y => chartSeamInverse d e a (t y) (q y)
  have hv : ContMDiffAt J 𝓘(ℝ, Model 2) ∞ v x := hL.clm_apply hq
  have hlocal : ContMDiffAt J IT ∞
      (fun y => (((t y).1, v y), (t y).2)) x :=
    (ht.fst.prodMk hv).prodMk ht.snd
  suffices ContMDiffAt J IT ∞ g x from this.contMDiffWithinAt
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hbase, hparam] with y hy hty
  exact inverseFormula d e g hg a y.proj (t y) hty hy y.snd

-- Both the source and target are specified as sets. In particular
-- the chart is surjective onto every fiber of the indicated seam.
theorem the_seam_parametrizes_its_entire_normal_bundle :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ e : Bool,
    ∃ j : PartialDiffeomorph (sourceModel.prod 𝓘(ℝ, ℝ)) J
        (Source × Completion.SeamTime d) (NormalTotal d) ∞,
      j.source = Set.univ ∧
      j.target = (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹'
        Set.range (seamSurface d e) ∧
      ∀ z : Source × Completion.SeamTime d,
        j z = ⟨seamSurface d e (z.1.1, z.2), seamNormalFrame d e (z.1.1, z.2) z.1.2⟩ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro e
  have ho : IsOpenEmbedding (seamSurface d e) := by
    cases e
    · exact G.innerSurfaceSeam_openEmbedding
    · exact G.outerSurfaceSeam_openEmbedding
  obtain ⟨hinj, hrange⟩ := liftedImage d e ho
  obtain ⟨_, _, hproj, _, _, _, _⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹'
    Set.range (seamSurface d e)
  have hT : IsOpen T := ho.isOpen_range.preimage hproj.continuous
  let : Nonempty (Source × Completion.SeamTime d) :=
    ⟨((1, 0), positiveToSeam d ⟨1, show (0 : ℝ) < 1 from zero_lt_one⟩)⟩
  let g := Function.invFun (lifted d e)
  have hg : Function.LeftInverse g (lifted d e) := Function.leftInverse_invFun hinj
  have hinto : ∀ z, lifted d e z ∈ T := by
    intro z
    exact ⟨(z.1.1, z.2), rfl⟩
  have hback : ∀ x ∈ T, lifted d e (g x) = x := by
    intro x hx
    have hr : x ∈ Set.range (lifted d e) := by rw [hrange]; exact hx
    exact Function.invFun_eq hr
  let j : PartialDiffeomorph IT J (Source × Completion.SeamTime d) (NormalTotal d) ∞ :=
    { toFun := lifted d e
      invFun := g
      source := Set.univ
      target := T
      map_source' := fun ⦃z⦄ _ => hinto z
      map_target' := fun ⦃_⦄ _ => Set.mem_univ _
      left_inv' := fun ⦃z⦄ _ => hg z
      right_inv' := fun ⦃x⦄ hx => hback x hx
      open_source := isOpen_univ
      open_target := hT
      contMDiffOn_toFun := (liftedSmooth d e).contMDiffOn
      contMDiffOn_invFun := inverseSmooth d e g ho hg }
  exact ⟨j, rfl, rfl, fun _ => rfl⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ e : Bool,
    ∃ j : PartialDiffeomorph (sourceModel.prod 𝓘(ℝ, ℝ)) J
        (Source × Completion.SeamTime d) (NormalTotal d) ∞,
      j.source = Set.univ ∧
      j.target = (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹'
        Set.range (seamSurface d e) ∧
      ∀ z : Source × Completion.SeamTime d,
        j z = ⟨seamSurface d e (z.1.1, z.2), seamNormalFrame d e (z.1.1, z.2) z.1.2⟩ := the_seam_parametrizes_its_entire_normal_bundle

end KnotHolonomy.ProofExecution20261113.OriginalEachSeamParametrizesItsEntireNormalBundle
