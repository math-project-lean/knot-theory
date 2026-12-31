import KnotHolonomy.ProofExecution20261113.OriginalOrientedNormalFramesTrivializeTheRelativeMetric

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
open OriginalCompletedNormalBundleHasSmoothQuotientCharts
open OriginalOrientedNormalFramesTrivializeTheRelativeMetric

namespace KnotHolonomy.ProofExecution20261113.OriginalOrientedSurfaceChartsParametrizeEveryRelativeNormalDisk


-- First change just the base coordinate.  Keeping the fiber variable
-- fixed makes both maps smooth for the product models, with no claim
-- of smoothness outside the source or target of the surface chart.
set_option maxHeartbeats 700000 in
private theorem changeBase :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    let U := localBaseSet d a
    let S := χ.source ×ˢ (Set.univ : Set (Model 2))
    let P := U ×ˢ (Set.univ : Set (Model 2))
    let h : Model 2 × Model 2 → Completion.Surface d × Model 2 :=
      fun z => (χ z.1, z.2)
    let k : Completion.Surface d × Model 2 → Model 2 × Model 2 :=
      fun y => (χ.symm y.1, y.2)
    MapsTo h S P ∧ MapsTo k P S ∧
    LeftInvOn k h S ∧ RightInvOn k h P ∧
    ContMDiffOn (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J ∞ h S ∧ ContMDiffOn J (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞ k P := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a
  let χ := surfaceChart d a
  let U := localBaseSet d a
  let S := χ.source ×ˢ (Set.univ : Set (Model 2))
  let P := U ×ˢ (Set.univ : Set (Model 2))
  obtain ⟨ht, _, hf, hg⟩ := surfaceChart_spec d a
  change χ.target = U at ht
  have h₁ : MapsTo (Prod.fst : Model 2 × Model 2 → Model 2) S χ.source :=
    fun ⦃_⦄ hz => hz.1
  have h₂ : MapsTo (Prod.fst : Completion.Surface d × Model 2 → Completion.Surface d)
      P χ.target := by
    rw [ht]
    exact fun ⦃_⦄ hy => hy.1
  have h₃ : ContMDiffOn (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
      (Prod.fst : Model 2 × Model 2 → Model 2) S :=
    contMDiff_fst.contMDiffOn
  have h₄ : ContMDiffOn J (𝓡 2) ∞
      (Prod.fst : Completion.Surface d × Model 2 → Completion.Surface d) P :=
    contMDiff_fst.contMDiffOn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨ht.subset (χ.map_source (h₁ hz)), mem_univ _⟩
  · intro y hy
    exact ⟨χ.map_target (h₂ hy), mem_univ _⟩
  · intro z hz
    exact Prod.ext (χ.left_inv (h₁ hz)) rfl
  · intro y hy
    exact Prod.ext (χ.right_inv (h₂ hy)) rfl
  · exact (hf.comp h₃ h₁).prodMk contMDiff_snd.contMDiffOn
  · exact (hg.comp h₄ h₂).prodMk contMDiff_snd.contMDiffOn

-- The oriented metric trivialization is used in both directions.  Its
-- domain is exactly the product that occurs after changing the base.
set_option maxHeartbeats 700000 in
private theorem wholeChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    let U := localBaseSet d a
    let S := χ.source ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    ∃ L : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
      L.source = S ∧ L.target = T ∧
      (∀ z, L z = ⟨χ z.1, normalVector d a (χ z.1) z.2⟩) ∧
      (∀ x, L.symm x = (χ.symm x.proj, normalCoordinates d a x.proj x.snd)) ∧
      (∀ z ∈ S, q (L z) = ‖z.2‖ ^ 2) ∧
      (∀ x ∈ T, ‖(L.symm x).2‖ ^ 2 = q x) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a
  let χ := surfaceChart d a
  let U := localBaseSet d a
  let S := χ.source ×ˢ (Set.univ : Set (Model 2))
  let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
  let f : Completion.Surface d × Model 2 → NormalTotal d :=
    fun z => ⟨z.1, normalVector d a z.1 z.2⟩
  let g : NormalTotal d → Completion.Surface d × Model 2 :=
    fun x => (x.proj, normalCoordinates d a x.proj x.snd)
  let h : Model 2 × Model 2 → Completion.Surface d × Model 2 :=
    fun z => (χ z.1, z.2)
  let k : Completion.Surface d × Model 2 → Model 2 × Model 2 :=
    fun y => (χ.symm y.1, y.2)
  obtain ⟨mh, mk, lh, rh, dh, dk⟩ := changeBase d a
  obtain ⟨_, _, _, _, df, dg, lf, rf, nf, ng, _⟩ :=
    oriented_normal_frames_trivialize_the_relative_metric d a
  have mg : MapsTo g T (U ×ˢ (Set.univ : Set (Model 2))) :=
    fun ⦃_⦄ hx => ⟨hx, mem_univ _⟩
  have hleft : LeftInvOn (k ∘ g) (f ∘ h) S := by
    intro z hz
    exact (congrArg k (lf (mh hz))).trans (lh hz)
  have hright : RightInvOn (k ∘ g) (f ∘ h) T := by
    intro x hx
    exact (congrArg f (rh (mg hx))).trans (rf hx)
  let L : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞ :=
    { toFun := f ∘ h
      invFun := k ∘ g
      source := S
      target := T
      map_source' := fun ⦃_⦄ hz => (mh hz).1
      map_target' := fun ⦃_⦄ hx => mk (mg hx)
      left_inv' := hleft
      right_inv' := hright
      open_source := χ.open_source.prod isOpen_univ
      open_target := (localBaseSet_isOpen d a).preimage (normalTotal_proj_continuous d)
      contMDiffOn_toFun := df.comp dh mh
      contMDiffOn_invFun := dk.comp dg mg }
  exact ⟨L, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun z hz => nf (h z) (mh hz), fun x hx => ng x hx⟩

-- Use positivity only when comparing the norm to the radius.  The
-- strict inequality excludes every vector on the boundary sphere.
private theorem inBall (v : Model 2) (r : ℝ) (hr : 0 < r) :
    v ∈ Metric.ball (0 : Model 2) r ↔ ‖v‖ ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, sq_lt_sq₀ (norm_nonneg _) hr.le]

set_option maxHeartbeats 700000 in
private theorem restrictChart :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    let U := localBaseSet d a
    let S := χ.source ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    ∀ L : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
      L.source = S → L.target = T →
      (∀ x ∈ T, ‖(L.symm x).2‖ ^ 2 = q x) →
      ∀ r : ℝ, 0 < r →
        ∃ R : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
          R.source = χ.source ×ˢ Metric.ball (0 : Model 2) r ∧
          R.target = {x : NormalTotal d | x.proj ∈ U ∧ q x < r ^ 2} ∧
          (∀ z, R z = L z) ∧ (∀ x, R.symm x = L.symm x) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro a
  let χ := surfaceChart d a
  let U := localBaseSet d a
  let S := χ.source ×ˢ (Set.univ : Set (Model 2))
  let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
  intro L hs ht hn r hr
  let A := χ.source ×ˢ Metric.ball (0 : Model 2) r
  let B := {x : NormalTotal d | x.proj ∈ U ∧ q x < r ^ 2}
  have ha : IsOpen A := χ.open_source.prod Metric.isOpen_ball
  have has : A ⊆ L.source := by
    rw [hs]
    exact fun ⦃_⦄ hz => ⟨hz.1, mem_univ _⟩
  have hbt : B ⊆ L.target := by
    rw [ht]
    exact fun ⦃_⦄ hx => hx.1
  have hmem (x : NormalTotal d) (hx : x ∈ L.target) :
      x ∈ B ↔ L.symm x ∈ A := by
    have hx' : x ∈ T := ht.subset hx
    have hy : L.symm x ∈ L.source := L.toPartialEquiv.map_target hx
    rw [hs] at hy
    have hn' : ‖(L.symm x).2‖ ^ 2 = q x := hn x hx'
    constructor
    · intro h
      refine ⟨hy.1, (inBall _ r hr).mpr ?_⟩
      rw [hn']
      exact h.2
    · intro h
      refine ⟨hx', ?_⟩
      rw [← hn']
      exact (inBall _ r hr).mp h.2
  have heq : B = L.target ∩ L.symm ⁻¹' A := by
    ext x
    exact ⟨fun hx => ⟨hbt hx, (hmem x (hbt hx)).mp hx⟩,
      fun hx => (hmem x hx.1).mpr hx.2⟩
  have hb : IsOpen B := by
    rw [heq]
    exact L.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage L.open_target ha
  have hm : MapsTo L A B := by
    intro z hz
    have hL : L.symm (L z) = z := L.toPartialEquiv.left_inv (has hz)
    apply (hmem _ (L.toPartialEquiv.map_source (has hz))).mpr
    rw [hL]
    exact hz
  let R : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞ :=
    { toFun := L
      invFun := L.symm
      source := A
      target := B
      map_source' := hm
      map_target' := fun ⦃x⦄ hx => (hmem x (hbt hx)).mp hx
      left_inv' := fun ⦃_⦄ hz => L.toPartialEquiv.left_inv (has hz)
      right_inv' := fun ⦃_⦄ hx => L.toPartialEquiv.right_inv (hbt hx)
      open_source := ha
      open_target := hb
      contMDiffOn_toFun := L.contMDiffOn_toFun.mono has
      contMDiffOn_invFun := L.contMDiffOn_invFun.mono hbt }
  exact ⟨R, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

-- Both zero tests use the inverse laws at a single point of U.  There
-- is no need to identify vectors in fibers over propositionally equal
-- points of the surface.
set_option maxHeartbeats 700000 in
private theorem zeroSection :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    let U := localBaseSet d a
    ∀ (r : ℝ), 0 < r →
    ∀ R : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
      R.source = χ.source ×ˢ Metric.ball (0 : Model 2) r →
      R.target = {x : NormalTotal d | x.proj ∈ U ∧ q x < r ^ 2} →
      (∀ z, R z = ⟨χ z.1, normalVector d a (χ z.1) z.2⟩) →
      (∀ x, R.symm x = (χ.symm x.proj, normalCoordinates d a x.proj x.snd)) →
          (∀ z, (R z).proj = χ z.1) ∧
          (∀ x, (R.symm x).1 = χ.symm x.proj) ∧
          (∀ u ∈ χ.source, (u, (0 : Model 2)) ∈ R.source ∧
            R (u, 0) = (⟨χ u, 0⟩ : NormalTotal d)) ∧
          (∀ p ∈ U, (⟨p, 0⟩ : NormalTotal d) ∈ R.target ∧
            R.symm ⟨p, 0⟩ = (χ.symm p, 0)) ∧
          (∀ z ∈ R.source, (R z).snd = 0 ↔ z.2 = 0) ∧
          (∀ x ∈ R.target, (R.symm x).2 = 0 ↔ x.snd = 0) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  dsimp only
  intro a
  let χ := surfaceChart d a
  let U := localBaseSet d a
  intro r hr R hs ht hf hg
  have hχ : χ.target = U := (surfaceChart_spec d a).1
  have hbase (u : Model 2) (hu : u ∈ χ.source) : χ u ∈ U := by
    rw [← hχ]
    exact χ.map_source hu
  have hzero (p : Completion.Surface d) : q ⟨p, 0⟩ = 0 := by
    change relativeInner d p 0 0 = 0
    rw [← relativeInnerCLM_apply, map_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    rw [hf]
  · intro x
    rw [hg]
  · intro u hu
    constructor
    · rw [hs]
      exact ⟨hu, Metric.mem_ball_self hr⟩
    · rw [hf]
      exact congrArg (fun v => (⟨χ u, v⟩ : NormalTotal d))
        (map_zero (normalVector d a (χ u)))
  · intro p hp
    constructor
    · rw [ht]
      refine ⟨hp, ?_⟩
      change q ⟨p, 0⟩ < r ^ 2
      rw [hzero]
      exact pow_pos hr _
    · rw [hg]
      exact Prod.ext rfl (map_zero (normalCoordinates d a p))
  · intro z hz
    rw [hs] at hz
    rw [hf]
    change normalVector d a (χ z.1) z.2 = 0 ↔ z.2 = 0
    constructor
    · intro hv
      have hi := (normalCoordinates_spec d a (χ z.1) (hbase _ hz.1)).1 z.2
      rw [hv, map_zero] at hi
      exact hi.symm
    · intro hv
      rw [hv, map_zero]
  · intro x hx
    rw [ht] at hx
    rw [hg]
    change normalCoordinates d a x.proj x.snd = 0 ↔ x.snd = 0
    constructor
    · intro hv
      have hi := (normalCoordinates_spec d a x.proj hx.1).2.1 x.snd
      rw [hv, map_zero] at hi
      exact hi.symm
    · intro hv
      rw [hv, map_zero]

set_option maxHeartbeats 700000 in
theorem oriented_surface_charts_parametrize_every_relative_normal_disk :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    let U := localBaseSet d a
    let S := χ.source ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    ∃ L : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
      L.source = S ∧ L.target = T ∧
      (∀ z, L z = ⟨χ z.1, normalVector d a (χ z.1) z.2⟩) ∧
      (∀ x, L.symm x = (χ.symm x.proj, normalCoordinates d a x.proj x.snd)) ∧
      (∀ z ∈ S, q (L z) = ‖z.2‖ ^ 2) ∧
      (∀ x ∈ T, ‖(L.symm x).2‖ ^ 2 = q x) ∧
      (∀ r : ℝ, 0 < r →
        ∃ R : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
          R.source = χ.source ×ˢ Metric.ball (0 : Model 2) r ∧
          R.target = {x : NormalTotal d | x.proj ∈ U ∧ q x < r ^ 2} ∧
          (∀ z, R z = L z) ∧ (∀ x, R.symm x = L.symm x) ∧
          (∀ z, (R z).proj = χ z.1) ∧
          (∀ x, (R.symm x).1 = χ.symm x.proj) ∧
          (∀ u ∈ χ.source, (u, (0 : Model 2)) ∈ R.source ∧
            R (u, 0) = (⟨χ u, 0⟩ : NormalTotal d)) ∧
          (∀ p ∈ U, (⟨p, 0⟩ : NormalTotal d) ∈ R.target ∧
            R.symm ⟨p, 0⟩ = (χ.symm p, 0)) ∧
          (∀ z ∈ R.source, (R z).snd = 0 ↔ z.2 = 0) ∧
          (∀ x ∈ R.target, (R.symm x).2 = 0 ↔ x.snd = 0)) ∧
      (∀ r : ℝ, 0 < r →
        (⋃ b : Completion.Surface d,
          {x : NormalTotal d | x.proj ∈ localBaseSet d b ∧ q x < r ^ 2}) =
            {x : NormalTotal d | q x < r ^ 2}) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a
  obtain ⟨L, hs, ht, hf, hg, hn, hn'⟩ := wholeChart d a
  refine ⟨L, hs, ht, hf, hg, hn, hn', ?_, ?_⟩
  · intro r hr
    obtain ⟨R, hA, hB, hR, hRi⟩ := restrictChart d a L hs ht hn' r hr
    refine ⟨R, hA, hB, hR, hRi, ?_⟩
    exact zeroSection d a r hr R hA hB (fun z => (hR z).trans (hf z))
      (fun x => (hRi x).trans (hg x))
  · intro r _
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hx
      exact hb.2
    · intro hx
      exact Set.mem_iUnion.mpr ⟨x.proj, localBaseSet_self d x.proj, hx⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let χ := surfaceChart d a
    let U := localBaseSet d a
    let S := χ.source ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    ∃ L : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
      L.source = S ∧ L.target = T ∧
      (∀ z, L z = ⟨χ z.1, normalVector d a (χ z.1) z.2⟩) ∧
      (∀ x, L.symm x = (χ.symm x.proj, normalCoordinates d a x.proj x.snd)) ∧
      (∀ z ∈ S, q (L z) = ‖z.2‖ ^ 2) ∧
      (∀ x ∈ T, ‖(L.symm x).2‖ ^ 2 = q x) ∧
      (∀ r : ℝ, 0 < r →
        ∃ R : PartialDiffeomorph (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) J (Model 2 × Model 2) (NormalTotal d) ∞,
          R.source = χ.source ×ˢ Metric.ball (0 : Model 2) r ∧
          R.target = {x : NormalTotal d | x.proj ∈ U ∧ q x < r ^ 2} ∧
          (∀ z, R z = L z) ∧ (∀ x, R.symm x = L.symm x) ∧
          (∀ z, (R z).proj = χ z.1) ∧
          (∀ x, (R.symm x).1 = χ.symm x.proj) ∧
          (∀ u ∈ χ.source, (u, (0 : Model 2)) ∈ R.source ∧
            R (u, 0) = (⟨χ u, 0⟩ : NormalTotal d)) ∧
          (∀ p ∈ U, (⟨p, 0⟩ : NormalTotal d) ∈ R.target ∧
            R.symm ⟨p, 0⟩ = (χ.symm p, 0)) ∧
          (∀ z ∈ R.source, (R z).snd = 0 ↔ z.2 = 0) ∧
          (∀ x ∈ R.target, (R.symm x).2 = 0 ↔ x.snd = 0)) ∧
      (∀ r : ℝ, 0 < r →
        (⋃ b : Completion.Surface d,
          {x : NormalTotal d | x.proj ∈ localBaseSet d b ∧ q x < r ^ 2}) =
            {x : NormalTotal d | q x < r ^ 2}) := oriented_surface_charts_parametrize_every_relative_normal_disk

end KnotHolonomy.ProofExecution20261113.OriginalOrientedSurfaceChartsParametrizeEveryRelativeNormalDisk
