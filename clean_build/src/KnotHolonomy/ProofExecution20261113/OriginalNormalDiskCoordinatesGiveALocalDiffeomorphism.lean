import KnotHolonomy.ProofExecution20261113.OriginalNormalDiskCoordinatesHaveAnInvertibleTriangularDerivative
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTopology
open OriginalNormalDiskCoordinatesHaveAnInvertibleTriangularDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalDiskCoordinatesGiveALocalDiffeomorphism

section Inverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

-- The inverse function theorem first gives an open partial homeomorphism.
-- Restrict its source to the open set of regular points in the prescribed
-- neighborhood. This gives inverse smoothness at every target point.
private theorem smooth_local_inverse_on
    (g : E → E) (x : E) (U : Set E) (hU : IsOpen U) (hx : x ∈ U)
    (hg : ContDiffOn ℝ ∞ g U) (hreg : (fderiv ℝ g x).IsInvertible) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      x ∈ Φ.source ∧ Φ.source ⊆ U ∧ (Φ : E → E) = g := by
  have hs := hg.contDiffAt (hU.mem_nhds hx)
  obtain ⟨A, hA⟩ := hreg
  have hD : HasFDerivAt g (A : E →L[ℝ] E) x := by
    rw [hA]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  let e₀ := hs.toOpenPartialHomeomorph g hD (by simp)
  let T := {z ∈ U | (fderiv ℝ g z).IsInvertible}
  have hT : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzd := hg.contDiffAt (hU.mem_nhds hz.1)
    have hc := hzd.continuousAt_fderiv (by simp)
    filter_upwards [hU.mem_nhds hz.1, hc.tendsto.eventually hz.2.eventually_nhds]
      with w hw hwreg
    exact ⟨hw, hwreg⟩
  have hxT : x ∈ T := ⟨hx, ⟨A, hA⟩⟩
  let e := e₀.restrOpen T hT
  have he : (e : E → E) = g := rfl
  have hsrc : e.source = e₀.source ∩ T := e₀.restrOpen_source T hT
  have hxsrc : x ∈ e.source := by
    rw [hsrc]
    exact ⟨hs.mem_toOpenPartialHomeomorph_source hD (by simp), hxT⟩
  have hsub : e.source ⊆ T := by
    rw [hsrc]
    exact inter_subset_right
  have hsubU : e.source ⊆ U := fun _ hz => (hsub hz).1
  have hfwd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source := by
    intro z hz
    have hzsm := hg.contDiffAt (hU.mem_nhds (hsubU hz))
    exact hzsm.contMDiffAt.contMDiffWithinAt
  have hbwd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := by
    intro y hy
    have hpre : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨B, hB⟩ := (hsub hpre).2
    have hpreSm := hg.contDiffAt (hU.mem_nhds (hsubU hpre))
    have hder : HasFDerivAt e (B : E →L[ℝ] E) (e.symm y) := by
      rw [he, hB]
      exact (hpreSm.differentiableAt (by simp)).hasFDerivAt
    have hinv : ContDiffAt ℝ ∞ e.symm y :=
      e.contDiffAt_symm hy hder (by simpa only [he] using hpreSm)
    exact hinv.contMDiffAt.contMDiffWithinAt
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hfwd
      contMDiffOn_invFun := hbwd }
  exact ⟨Φ, hxsrc, hsubU, he⟩

end Inverse

section Ambient

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

-- Undo the linear splitting and the ambient chart on the restricted
-- inverse domain. In particular c.symm is only applied to c.source images.
private theorem ambient_local_diffeomorphism
    (c : OpenPartialHomeomorph P (Model 4))
    (hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c c.source)
    (hi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target)
    (L : (Model 2 × Model 2) ≃L[ℝ] Model 4)
    (f : Model 2 × Model 2 → P)
    (g : Model 2 × Model 2 → Model 2 × Model 2)
    (he : ∀ z, g z = L.symm (c (f z)))
    (x : Model 2 × Model 2) (U : Set (Model 2 × Model 2))
    (hU : IsOpen U) (hx : x ∈ U) (hmap : MapsTo f U c.source)
    (hg : ContDiffOn ℝ ∞ g U) (hreg : (fderiv ℝ g x).IsInvertible) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f x := by
  obtain ⟨Φ, hxΦ, hsub, hΦ⟩ := smooth_local_inverse_on g x U hU hx hg hreg
  let C : PartialDiffeomorph (𝓡 4) (𝓡 4) P (Model 4) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hc
      contMDiffOn_invFun := hi }
  let B : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2) (𝓡 4)
      (Model 2 × Model 2) (Model 4) ∞ :=
    L.toDiffeomorph.toPartialDiffeomorph
  have hB : ∀ u, u ∈ B.source := fun _ => Set.mem_univ _
  let Ψ := Φ.trans B
  have hxΨ : x ∈ Ψ.source := ⟨hxΦ, hB (Φ x)⟩
  have hΨ : ∀ z, Ψ z = c (f z) := by
    intro z
    change L (Φ z) = c (f z)
    rw [hΦ, he, L.apply_symm_apply]
  have htarget : Ψ x ∈ C.symm.source := by
    change Ψ x ∈ c.target
    rw [hΨ]
    exact c.map_source (hmap hx)
  refine ⟨Ψ.trans C.symm, ⟨hxΨ, htarget⟩, ?_⟩
  intro z hz
  have hzΦ : z ∈ Φ.source := hz.1.1
  have hzsrc : f z ∈ c.source := hmap (hsub hzΦ)
  change f z = c.symm (Ψ z)
  rw [hΨ, c.left_inv hzsrc]

end Ambient

section Parameters

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (Model 2) S]
variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]

-- The input is a single normed vector space. Its projections are ordinary
-- smooth linear maps. The output carries the product manifold structure.
private theorem disk_over_surface_chart
    (a : OpenPartialHomeomorph S (Model 2))
    (ha : ∀ q ∈ a.source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ a q)
    (hi : ∀ y ∈ a.target, ContMDiffAt (𝓡 2) (𝓡 2) ∞ a.symm y) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (Model 2 × Model 2) (S × Model 2) ∞,
      D.source = a.target ×ˢ univ ∧ D.target = a.source ×ˢ univ ∧
      (∀ x, D x = (a.symm x.1, x.2)) ∧
      (∀ z, D.symm z = (a z.1, z.2)) := by
  let e := a.symm.prod (OpenPartialHomeomorph.refl (Model 2))
  have hfwd : ContMDiffOn 𝓘(ℝ, Model 2 × Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2))
      ∞ e e.source := by
    intro x hx
    have htarget : x.1 ∈ a.target := hx.1
    have hfst : ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 2) ∞
        (@Prod.fst (Model 2) (Model 2)) x :=
      contDiff_fst.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) 𝓘(ℝ, Model 2) ∞
        (@Prod.snd (Model 2) (Model 2)) x :=
      contDiff_snd.contMDiff.contMDiffAt
    have hfirst : ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 2) ∞
        (fun w : Model 2 × Model 2 => a.symm w.1) x :=
      (hi _ htarget).comp x hfst
    exact (hfirst.prodMk hsnd).contMDiffWithinAt
  have hbwd : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2 × Model 2)
      ∞ e.symm e.target := by
    intro z hz
    have hsource : z.1 ∈ a.source := hz.1
    have hfst : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 2)) (𝓡 2) ∞
        (@Prod.fst S (Model 2)) z :=
      contMDiffAt_fst
    have hsnd : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
        (@Prod.snd S (Model 2)) z :=
      contMDiffAt_snd
    have hfirst : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 2)) (𝓡 2) ∞
        (fun w : S × Model 2 => a w.1) z :=
      (ha _ hsource).comp z hfst
    exact (hfirst.prodMk_space hsnd).contMDiffWithinAt
  let D : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2))
      (Model 2 × Model 2) (S × Model 2) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := hfwd
      contMDiffOn_invFun := hbwd }
  exact ⟨D, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

-- Retain the same witness for the source change in both directions. A
-- subsequent map from the total space can now precompose with D.symm.
private theorem return_to_surface_parameters
    (a : OpenPartialHomeomorph S (Model 2))
    (ha : ∀ q ∈ a.source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ a q)
    (hi : ∀ y ∈ a.target, ContMDiffAt (𝓡 2) (𝓡 2) ∞ a.symm y)
    (p : S) (hp : p ∈ a.source)
    (f : Model 2 × Model 2 → P)
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f (a p, 0)) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (Model 2 × Model 2) (S × Model 2) ∞,
      (a p, 0) ∈ D.source ∧
      D (a p, 0) = (p, 0) ∧
      (∀ x ∈ D.source, D x = (a.symm x.1, x.2)) ∧
      (p, 0) ∈ D.target ∧
      D.symm (p, 0) = (a p, 0) ∧
      (∀ z ∈ D.target, D.symm z = (a z.1, z.2)) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
        𝓘(ℝ, Model 2 × Model 2) ∞ D.symm (p, 0) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (𝓡 4) ∞ (f ∘ D.symm) (p, 0) ∧
      D.source = a.target ×ˢ univ ∧ D.target = a.source ×ˢ univ := by
  obtain ⟨D, hs, ht, hD, hback⟩ := disk_over_surface_chart a ha hi
  have hx : (a p, 0) ∈ D.source := by
    rw [hs]
    exact ⟨a.map_source hp, Set.mem_univ _⟩
  have hz : (p, 0) ∈ D.target := by
    rw [ht]
    exact ⟨hp, Set.mem_univ _⟩
  have hDx : D (a p, 0) = (p, 0) := by
    rw [hD]
    exact Prod.ext (a.left_inv hp) rfl
  have hDz : D.symm (p, 0) = (a p, 0) := hback (p, 0)
  have hsymm : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
      𝓘(ℝ, Model 2 × Model 2) ∞ D.symm (p, 0) :=
    ⟨D.symm, hz, Set.eqOn_refl _ _⟩
  refine ⟨D, hx, hDx, fun x _ => hD x, hz, hDz, fun z _ => hback z,
    hsymm, ?_, hs, ht⟩
  obtain ⟨Φ, hΦ, heq⟩ := hf
  have hmem : D.symm (p, 0) ∈ Φ.source := by
    rw [hDz]
    exact hΦ
  refine ⟨D.symm.trans Φ, ⟨hz, hmem⟩, ?_⟩
  intro z hz'
  exact heq (show D.symm z ∈ Φ.source from hz'.2)

end Parameters

/-- The tubular map in disk coordinates is a local diffeomorphism at the
zero section. The same conclusion holds after changing the first input
back to a surface point, with explicit domains and formulas on both sides. -/
theorem normal_disk_coordinates_give_a_local_diffeomorphism :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ (p : Completion.Surface d) (f : Model 2 × Model 2 → Completion.Ambient d),
    let h := fixedRankTwoImmersionChart d p
    let y₀ := h.domChart p
    (∀ᶠ x in 𝓝 (y₀, (0 : Model 2)),
      ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f x) →
    (∀ᶠ y in 𝓝 y₀, f (y, 0) = Completion.surfaceMap d (h.domChart.symm y)) →
    (∀ v : Model 2,
      fderiv ℝ (fun u : Model 2 => localDefiningMap d p (f (y₀, u))) 0 v = v) →
    IsLocalDiffeomorphAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f (y₀, 0) ∧
    ∃ D : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (Model 2 × Model 2) (Completion.Surface d × Model 2) ∞,
      (y₀, 0) ∈ D.source ∧
      D (y₀, 0) = (p, 0) ∧
      (∀ x ∈ D.source, D x = (h.domChart.symm x.1, x.2)) ∧
      (p, 0) ∈ D.target ∧
      D.symm (p, 0) = (y₀, 0) ∧
      (∀ z ∈ D.target, D.symm z = (h.domChart z.1, z.2)) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
        𝓘(ℝ, Model 2 × Model 2) ∞ D.symm (p, 0) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (𝓡 4) ∞ (f ∘ D.symm) (p, 0) ∧
      D.source = h.domChart.target ×ˢ univ ∧
      D.target = h.domChart.source ×ˢ univ := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro p f
  let h := fixedRankTwoImmersionChart d p
  let y₀ := h.domChart p
  let x₀ : Model 2 × Model 2 := (y₀, 0)
  intro hsmooth haxis hnormal
  let g := fun x => h.equiv.symm (h.codChart (f x))
  obtain ⟨_, _, _, _, ⟨U, hU, hx, hmap, hg⟩, hreg, _⟩ :=
    normal_disk_coordinates_have_an_invertible_triangular_derivative d p f
      hsmooth haxis hnormal
  have hc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ h.codChart h.codChart.source :=
    contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ h.codChart.symm h.codChart.target :=
    contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
  have hf : IsLocalDiffeomorphAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f x₀ :=
    ambient_local_diffeomorphism h.codChart hc hi h.equiv f g (fun _ => rfl)
      x₀ U hU hx hmap hg hreg
  have ha : ∀ q ∈ h.domChart.source, ContMDiffAt (𝓡 2) (𝓡 2) ∞ h.domChart q :=
    fun _ hq => contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hq
  have hai : ∀ y ∈ h.domChart.target, ContMDiffAt (𝓡 2) (𝓡 2) ∞ h.domChart.symm y :=
    fun _ hy => contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hy
  exact ⟨hf, return_to_surface_parameters h.domChart ha hai p (localBaseSet_self d p) f hf⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ∀ (p : Completion.Surface d) (f : Model 2 × Model 2 → Completion.Ambient d),
    let h := fixedRankTwoImmersionChart d p
    let y₀ := h.domChart p
    (∀ᶠ x in 𝓝 (y₀, (0 : Model 2)),
      ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f x) →
    (∀ᶠ y in 𝓝 y₀, f (y, 0) = Completion.surfaceMap d (h.domChart.symm y)) →
    (∀ v : Model 2,
      fderiv ℝ (fun u : Model 2 => localDefiningMap d p (f (y₀, u))) 0 v = v) →
    IsLocalDiffeomorphAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f (y₀, 0) ∧
    ∃ D : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2) ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (Model 2 × Model 2) (Completion.Surface d × Model 2) ∞,
      (y₀, 0) ∈ D.source ∧
      D (y₀, 0) = (p, 0) ∧
      (∀ x ∈ D.source, D x = (h.domChart.symm x.1, x.2)) ∧
      (p, 0) ∈ D.target ∧
      D.symm (p, 0) = (y₀, 0) ∧
      (∀ z ∈ D.target, D.symm z = (h.domChart z.1, z.2)) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
        𝓘(ℝ, Model 2 × Model 2) ∞ D.symm (p, 0) ∧
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
        (𝓡 4) ∞ (f ∘ D.symm) (p, 0) ∧
      D.source = h.domChart.target ×ˢ univ ∧
      D.target = h.domChart.source ×ˢ univ := normal_disk_coordinates_give_a_local_diffeomorphism

end KnotHolonomy.ProofExecution20261113.OriginalNormalDiskCoordinatesGiveALocalDiffeomorphism
