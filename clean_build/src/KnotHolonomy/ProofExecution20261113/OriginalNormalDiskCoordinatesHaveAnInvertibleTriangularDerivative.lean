import KnotHolonomy.ProofExecution20261113.OriginalSeamParametersCarryTheirOrderedNormalDisk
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

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalDiskCoordinatesHaveAnInvertibleTriangularDerivative

section Blocks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Differentiate the two slices at their respective base points.
-- We only know the second component of the derivative on the fibre.
private theorem derivative_on_slices
    (g : E × E → E × E) (a : E)
    (hd : DifferentiableAt ℝ g (a, 0))
    (hbase : ∀ᶠ y in 𝓝 a, g (y, 0) = (y, 0))
    (hfibre : ∀ v : E, fderiv ℝ (fun u : E => (g (a, u)).2) 0 v = v) :
    (∀ v : E, fderiv ℝ g (a, 0) (v, 0) = (v, 0)) ∧
    (∀ v : E, (fderiv ℝ g (a, 0) (0, v)).2 = v) := by
  let A := fderiv ℝ g (a, 0)
  have hA : HasFDerivAt g A (a, 0) := hd.hasFDerivAt
  have hL : HasFDerivAt (fun y : E => (y, (0 : E)))
      (ContinuousLinearMap.inl ℝ E E) a :=
    hasFDerivAt_prodMk_left a 0
  have hR : HasFDerivAt (fun u : E => (a, u))
      (ContinuousLinearMap.inr ℝ E E) 0 :=
    hasFDerivAt_prodMk_right a 0
  constructor
  · have hcomp : HasFDerivAt (fun y : E => g (y, 0))
        (A.comp (ContinuousLinearMap.inl ℝ E E)) a :=
      hA.comp a hL
    have hsame : HasFDerivAt (fun y : E => g (y, 0))
        (ContinuousLinearMap.inl ℝ E E) a :=
      hL.congr_of_eventuallyEq hbase
    have hlin : A.comp (ContinuousLinearMap.inl ℝ E E) =
        ContinuousLinearMap.inl ℝ E E :=
      hcomp.unique hsame
    intro v
    exact DFunLike.congr_fun hlin v
  · have hcomp : HasFDerivAt (fun u : E => g (a, u))
        (A.comp (ContinuousLinearMap.inr ℝ E E)) 0 :=
      hA.comp 0 hR
    have hsnd : fderiv ℝ (fun u : E => (g (a, u)).2) 0 =
        (ContinuousLinearMap.snd ℝ E E).comp
          (A.comp (ContinuousLinearMap.inr ℝ E E)) :=
      hcomp.snd.fderiv
    intro v
    have hv := hfibre v
    rw [hsnd] at hv
    exact hv

-- The missing upper right block may depend on every previous translation.
-- Keep it as the first component of the actual vertical derivative.
private theorem invert_triangular_derivative
    (A : E × E →L[ℝ] E × E)
    (hL : ∀ v : E, A (v, 0) = (v, 0))
    (hR : ∀ v : E, (A (0, v)).2 = v) :
    A.IsInvertible ∧
    ∃ B : E →L[ℝ] E,
      (∀ w : E × E, A w = (w.1 + B w.2, w.2)) ∧
      (∀ w : E × E, A.inverse w = (w.1 - B w.2, w.2)) := by
  let P := ContinuousLinearMap.fst ℝ E E
  let Q := ContinuousLinearMap.snd ℝ E E
  let B := P.comp (A.comp (ContinuousLinearMap.inr ℝ E E))
  have hr : ∀ v : E, A (0, v) = (B v, v) := by
    intro v
    exact Prod.ext rfl (hR v)
  have hA : ∀ w : E × E, A w = (w.1 + B w.2, w.2) := by
    rintro ⟨u, v⟩
    calc
      A (u, v) = A ((u, 0) + (0, v)) := by
        simp only [Prod.mk_add_mk, add_zero, zero_add]
      _ = (u, 0) + (B v, v) := by rw [map_add, hL, hr]
      _ = (u + B v, v) := by simp only [Prod.mk_add_mk, zero_add]
  let R : E × E →L[ℝ] E × E := (P - B.comp Q).prod Q
  have hRval : ∀ w : E × E, R w = (w.1 - B w.2, w.2) := fun _ => rfl
  have hAR : A.comp R = ContinuousLinearMap.id ℝ (E × E) := by
    apply ContinuousLinearMap.ext
    intro w
    change A (R w) = w
    rw [hA, hRval]
    exact Prod.ext (sub_add_cancel _ _) rfl
  have hRA : R.comp A = ContinuousLinearMap.id ℝ (E × E) := by
    apply ContinuousLinearMap.ext
    intro w
    change R (A w) = w
    rw [hRval, hA]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  have hinv : A.IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hAR hRA
  refine ⟨hinv, B, hA, ?_⟩
  rw [ContinuousLinearMap.inverse_eq hAR hRA]
  exact hRval

end Blocks

section Coordinates

variable {S P : Type*} [TopologicalSpace S] [ChartedSpace (Model 2) S]
    [TopologicalSpace P] [ChartedSpace (Model 4) P]

-- The immersion theorem is stated using extended charts. On the self models
-- the underlying functions are exactly the original charts. Use the extension
-- at a source point so that the inverse law has its domain hypothesis.
private theorem axis_in_immersion_coordinates
    (i : S → P) (p : S)
    (h : IsImmersionAtOfComplement (Model 2) (𝓡 2) (𝓡 4) ∞ i p)
    (hp : p ∈ h.domChart.source)
    (f : Model 2 × Model 2 → P)
    (haxis : ∀ᶠ y in 𝓝 (h.domChart p), f (y, 0) = i (h.domChart.symm y)) :
    f (h.domChart p, 0) = i p ∧
    f (h.domChart p, 0) ∈ h.codChart.source ∧
    ∀ᶠ y in 𝓝 (h.domChart p),
      h.equiv.symm (h.codChart (f (y, 0))) = (y, 0) := by
  have hcentre : f (h.domChart p, 0) = i p := by
    have ht := haxis.self_of_nhds
    rw [h.domChart.left_inv hp] at ht
    exact ht
  have hsource : f (h.domChart p, 0) ∈ h.codChart.source := by
    rw [hcentre]
    exact h.source_subset_preimage_source hp
  refine ⟨hcentre, hsource, ?_⟩
  have htarget : ∀ᶠ y in 𝓝 (h.domChart p), y ∈ h.domChart.target :=
    h.domChart.open_target.mem_nhds (h.domChart.map_source hp)
  filter_upwards [haxis, htarget] with y hfy hy
  let q := h.domChart.symm y
  have hq : q ∈ (h.domChart.extend (𝓡 2)).source := by
    rw [OpenPartialHomeomorph.extend_source]
    exact h.domChart.map_target hy
  have hw := h.writtenInCharts ((h.domChart.extend (𝓡 2)).map_source hq)
  have he : (h.codChart.extend (𝓡 4)) (i q) =
      h.equiv ((h.domChart.extend (𝓡 2)) q, 0) := by
    simpa only [Function.comp_apply, (h.domChart.extend (𝓡 2)).left_inv hq] using hw
  change h.codChart (i (h.domChart.symm y)) =
    h.equiv (h.domChart (h.domChart.symm y), 0) at he
  rw [h.domChart.right_inv hy] at he
  rw [hfy, he, h.equiv.symm_apply_apply]

-- Work on one open set throughout. The inverse function theorem will later
-- restrict this set to points where the derivative remains invertible.
private theorem smooth_coordinate_neighborhood
    (c : OpenPartialHomeomorph P (Model 4))
    (hc : ∀ q ∈ c.source, ContMDiffAt (𝓡 4) (𝓡 4) ∞ c q)
    (e : Model 4 ≃L[ℝ] Model 2 × Model 2)
    (f : Model 2 × Model 2 → P) (x₀ : Model 2 × Model 2)
    (hx : f x₀ ∈ c.source)
    (hs : ∀ᶠ x in 𝓝 x₀, ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f x) :
    ∃ U : Set (Model 2 × Model 2), IsOpen U ∧ x₀ ∈ U ∧
      MapsTo f U c.source ∧ ContDiffOn ℝ ∞ (fun x => e (c (f x))) U := by
  have hstay : ∀ᶠ x in 𝓝 x₀, f x ∈ c.source :=
    hs.self_of_nhds.continuousAt (c.open_source.mem_nhds hx)
  let W := {x | ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f x ∧ f x ∈ c.source}
  have hW : W ∈ 𝓝 x₀ := hs.and hstay
  obtain ⟨U, hUW, hU, h₀⟩ := mem_nhds_iff.mp hW
  have hmap : MapsTo f U c.source := fun _ hu => (hUW hu).2
  refine ⟨U, hU, h₀, hmap, ?_⟩
  intro u hu
  have hf : ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f u := (hUW hu).1
  have hcf : ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ (c ∘ f) u :=
    (hc _ (hmap hu)).comp u hf
  have he : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2 × Model 2) ∞ e (c (f u)) :=
    (e.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.contMDiffAt
  exact (he.comp u hcf).contDiffAt.contDiffWithinAt

end Coordinates

/-- At a point of the actual surface the differential is an upper triangular
shear. Both diagonal blocks are identities and the inverse uses the negative
of the same upper right block. The chart is valid on the smooth open set. -/
theorem normal_disk_coordinates_have_an_invertible_triangular_derivative :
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
    let g := fun x => h.equiv.symm (h.codChart (f x))
    let x₀ : Model 2 × Model 2 := (y₀, 0)
    f x₀ = Completion.surfaceMap d p ∧
    g x₀ = x₀ ∧
    (∀ᶠ y in 𝓝 y₀, g (y, 0) = (y, 0)) ∧
    (∀ x, (g x).2 = localDefiningMap d p (f x)) ∧
    (∃ U : Set (Model 2 × Model 2), IsOpen U ∧ x₀ ∈ U ∧
      MapsTo f U h.codChart.source ∧ ContDiffOn ℝ ∞ g U) ∧
    (fderiv ℝ g x₀).IsInvertible ∧
    ∃ B : Model 2 →L[ℝ] Model 2,
      (∀ w : Model 2 × Model 2, fderiv ℝ g x₀ w = (w.1 + B w.2, w.2)) ∧
      (∀ w : Model 2 × Model 2, (fderiv ℝ g x₀).inverse w = (w.1 - B w.2, w.2)) := by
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
  have hp : p ∈ h.domChart.source := localBaseSet_self d p
  obtain ⟨hcentre, hsource, hbase⟩ :=
    axis_in_immersion_coordinates (Completion.surfaceMap d) p h hp f haxis
  have hzero : g x₀ = x₀ := hbase.self_of_nhds
  have hsnd : ∀ x, (g x).2 = localDefiningMap d p (f x) := by
    intro x
    change (h.equiv.symm (h.codChart (f x))).2 =
      (ContinuousLinearMap.snd ℝ (Model 2) (Model 2))
        (h.equiv.symm ((h.codChart.extend (𝓡 4)) (f x)))
    rfl
  have hc : ∀ q ∈ h.codChart.source, ContMDiffAt (𝓡 4) (𝓡 4) ∞ h.codChart q :=
    fun _ hq => contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hq
  obtain ⟨U, hU, h₀, hmap, hg⟩ :=
    smooth_coordinate_neighborhood h.codChart hc h.equiv.symm f x₀ hsource hsmooth
  have hd : DifferentiableAt ℝ g x₀ :=
    (hg.contDiffAt (hU.mem_nhds h₀)).differentiableAt (by simp)
  have hvertical : ∀ v : Model 2,
      fderiv ℝ (fun u : Model 2 => (g (y₀, u)).2) 0 v = v := by
    have hslices : (fun u : Model 2 => (g (y₀, u)).2) =
        (fun u : Model 2 => localDefiningMap d p (f (y₀, u))) :=
      funext fun u => hsnd (y₀, u)
    rw [hslices]
    exact hnormal
  obtain ⟨hL, hR⟩ := derivative_on_slices g y₀ hd hbase hvertical
  exact ⟨hcentre, hzero, hbase, hsnd, ⟨U, hU, h₀, hmap, hg⟩,
    invert_triangular_derivative (fderiv ℝ g x₀) hL hR⟩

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
    let g := fun x => h.equiv.symm (h.codChart (f x))
    let x₀ : Model 2 × Model 2 := (y₀, 0)
    f x₀ = Completion.surfaceMap d p ∧
    g x₀ = x₀ ∧
    (∀ᶠ y in 𝓝 y₀, g (y, 0) = (y, 0)) ∧
    (∀ x, (g x).2 = localDefiningMap d p (f x)) ∧
    (∃ U : Set (Model 2 × Model 2), IsOpen U ∧ x₀ ∈ U ∧
      MapsTo f U h.codChart.source ∧ ContDiffOn ℝ ∞ g U) ∧
    (fderiv ℝ g x₀).IsInvertible ∧
    ∃ B : Model 2 →L[ℝ] Model 2,
      (∀ w : Model 2 × Model 2, fderiv ℝ g x₀ w = (w.1 + B w.2, w.2)) ∧
      (∀ w : Model 2 × Model 2, (fderiv ℝ g x₀).inverse w = (w.1 - B w.2, w.2)) := normal_disk_coordinates_have_an_invertible_triangular_derivative

end KnotHolonomy.ProofExecution20261113.OriginalNormalDiskCoordinatesHaveAnInvertibleTriangularDerivative
