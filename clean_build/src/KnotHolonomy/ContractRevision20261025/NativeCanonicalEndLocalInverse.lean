import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube

/-!
Actual smooth inverse charts for the GIVEN completion's original open ends and
the actual original uniform end tube.

The original completion supplies an arbitrary smooth atlas. Its chart targets
are not assumed to be entire Euclidean spaces. The local inverse construction
therefore keeps both actual chart-target neighborhoods when applying the
already proved Euclidean inverse-function theorem.

No inverse, metric, normal connection, desired graph equality or infinite-end
integrability is supplied as an input. Model4 coordinate ordering and positive
normal orientation remain subsequent obligations of the joint construction.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube

section ActualOpenChartInverse

variable {A B M N : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace M] [ChartedSpace A M]
  [TopologicalSpace N] [ChartedSpace B N]

/-- Actual inverse-function construction through the real chart neighborhoods.
In particular there is no full-target-chart assumption. -/
theorem local_inverse_of_actual_charts (f : M → N)
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f) (x : M)
    (hbij : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) f x))
    (c : OpenPartialHomeomorph M A) (d : OpenPartialHomeomorph N B)
    (hcx : x ∈ c.source) (hdx : f x ∈ d.source)
    (hc : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ d d.source)
    (hdi : ContMDiffOn 𝓘(ℝ, B) 𝓘(ℝ, B) ∞ d.symm d.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x := by
  let a : A := c x
  let g : A → B := d ∘ f ∘ c.symm
  let U : Set A := c.target ∩ (f ∘ c.symm) ⁻¹' d.source
  have hca : a ∈ c.target := c.map_source hcx
  have hda : f (c.symm a) ∈ d.source := by
    simpa only [a, c.left_inv hcx] using hdx
  have hinside : ContMDiffOn 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ (f ∘ c.symm) c.target :=
    hf.comp_contMDiffOn hci
  have hU : U ∈ 𝓝 a :=
    inter_mem (c.open_target.mem_nhds hca)
      ((hinside.contMDiffAt (c.open_target.mem_nhds hca)).continuousAt.preimage_mem_nhds
        (d.open_source.mem_nhds hda))
  have hg : ContDiffOn ℝ ∞ g U :=
    (hd.comp (hinside.mono inter_subset_left) (fun _ hz => hz.2)).contDiffOn
  have hcD : c.MDifferentiable 𝓘(ℝ, A) 𝓘(ℝ, A) :=
    ⟨hc.mdifferentiableOn (by simp), hci.mdifferentiableOn (by simp)⟩
  have hdD : d.MDifferentiable 𝓘(ℝ, B) 𝓘(ℝ, B) :=
    ⟨hd.mdifferentiableOn (by simp), hdi.mdifferentiableOn (by simp)⟩
  have hcf : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, A) c.symm a :=
    hcD.mdifferentiableAt_symm hca
  have hff : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, B) f (c.symm a) :=
    hf.mdifferentiable (by simp) _
  have hdf : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, B) d (f (c.symm a)) :=
    hdD.mdifferentiableAt hda
  have hgb : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) g a) := by
    change Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) (d ∘ (f ∘ c.symm)) a)
    rw [mfderiv_comp a hdf (hff.comp a hcf), mfderiv_comp a hff hcf]
    have hfb : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) f (c.symm a)) := by
      have hx0 : c.symm a = x := c.left_inv hcx
      rw [hx0]
      exact hbij
    exact (hdD.mfderiv_bijective hda).comp (hfb.comp (hcD.symm.mfderiv_bijective hca))
  have hgf : Bijective (fderiv ℝ g a) := by
    rw [mfderiv_eq_fderiv] at hgb
    convert hgb using 1 <;> rfl
  let L : A ≃L[ℝ] B :=
    (LinearEquiv.ofBijective (fderiv ℝ g a).toLinearMap hgf).toContinuousLinearEquiv
  obtain ⟨G, hG, -, hGg⟩ := hg.exists_contDiff_eventuallyEq_of_finiteDimensional hU
  have hGD : HasFDerivAt G (L : A →L[ℝ] B) a := by
    have hh := (hG.differentiable (by simp) a).hasFDerivAt
    rw [hGg.fderiv_eq] at hh
    exact hh
  obtain ⟨e, he, hea, hes, het⟩ := exists_smooth_inverse_chart hG L hGD
  have hgood : {y : A | G y = g y} ∩ U ∈ 𝓝 a := inter_mem hGg hU
  obtain ⟨V, hVsub, hVopen, haV⟩ := mem_nhds_iff.mp hgood
  let e' := e.restrOpen V hVopen
  let pc : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, A) M A ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := hc
      contMDiffOn_invFun := hci }
  let pe : PartialDiffeomorph 𝓘(ℝ, A) 𝓘(ℝ, B) A B ∞ :=
    { toPartialEquiv := e'.toPartialEquiv
      open_source := e'.open_source
      open_target := e'.open_target
      contMDiffOn_toFun := (hes.mono (fun _ hy => hy.1)).contMDiffOn
      contMDiffOn_invFun := (het.mono (fun _ hy => hy.1)).contMDiffOn }
  let pd : PartialDiffeomorph 𝓘(ℝ, B) 𝓘(ℝ, B) N B ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := hd
      contMDiffOn_invFun := hdi }
  let Φ := pc.trans (pe.trans pd.symm)
  refine ⟨Φ, ?_, ?_⟩
  · change x ∈ c.source ∧ c x ∈ e'.source ∧ e' (c x) ∈ d.target
    refine ⟨hcx, ⟨hea, haV⟩, ?_⟩
    have heq : e' a = g a := (he a).trans hGg.eq_of_nhds
    change e' a ∈ d.target
    rw [heq]
    exact d.map_source hda
  · intro p hp
    change p ∈ c.source ∧ c p ∈ e'.source ∧ e' (c p) ∈ d.target at hp
    have hVp := hVsub hp.2.1.2
    have hfp : f p ∈ d.source := by
      have hh : f (c.symm (c p)) ∈ d.source := hVp.2.2
      rw [c.left_inv hp.1] at hh
      exact hh
    change f p = d.symm (e' (c p))
    rw [show e' (c p) = G (c p) from he _, hVp.1]
    change f p = d.symm (d (f (c.symm (c p))))
    rw [c.left_inv hp.1]
    exact (d.left_inv hfp).symm

/-- Use the supplied manifold atlases without changing either manifold. -/
theorem local_inverse_of_actual_derivative
    [IsManifold 𝓘(ℝ, A) ∞ M] [IsManifold 𝓘(ℝ, B) ∞ N]
    (f : M → N) (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f) (x : M)
    (hbij : Bijective (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, B) f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, A) 𝓘(ℝ, B) ∞ f x := by
  exact local_inverse_of_actual_charts f hf x hbij (chartAt A x) (chartAt B (f x))
    (mem_chart_source A x) (mem_chart_source B (f x))
    contMDiffOn_chart contMDiffOn_chart_symm contMDiffOn_chart contMDiffOn_chart_symm

end ActualOpenChartInverse

variable {K : Representative} {d : ImmersedDisk K}

/-- The original GIVEN completion end has actual smooth local inverse charts. -/
theorem original_openEnd_isLocalDiffeomorphAt (G : Completion.Geometry d)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsLocalDiffeomorphAt Completion.ambientEndModel (𝓡 4) ∞ (openEndMap (d := d) side) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ChartedSpace (Model 3 × ℝ) (UnitS3 × Completion.PositiveTime) :=
    inferInstanceAs (ChartedSpace (ModelProd (Model 3) ℝ)
      (UnitS3 × Completion.PositiveTime))
  letI nativeEndManifold :
      IsManifold Completion.ambientEndModel ∞ (UnitS3 × Completion.PositiveTime) :=
    IsManifold.prod UnitS3 Completion.PositiveTime
  have hmodel : Completion.ambientEndModel = 𝓘(ℝ, Model 3 × ℝ) :=
    modelWithCornersSelf_prod.symm
  letI : IsManifold 𝓘(ℝ, Model 3 × ℝ) ∞ (UnitS3 × Completion.PositiveTime) := by
    rw [← hmodel]
    exact nativeEndManifold
  have hs : ContMDiff 𝓘(ℝ, Model 3 × ℝ) (𝓡 4) ∞ (openEndMap (d := d) side) := by
    simpa only [hmodel] using (original_openEnd_immersion G side).contMDiff
  have hb : Bijective (mfderiv 𝓘(ℝ, Model 3 × ℝ) (𝓡 4) (openEndMap (d := d) side) p) := by
    have h := original_openEnd_mfderiv_bijective G side p
    rw [hmodel] at h
    exact h
  rw [hmodel]
  exact local_inverse_of_actual_derivative _ hs p hb

/-- The actual uniform tube admits actual smooth local inverses at every point
of its proved normal-radius domain, including the true zero section. -/
theorem endTube_isLocalDiffeomorphAt (G : Completion.Geometry d)
    (side : Bool) (q : EndTubeSource)
    (hq : q.1 ∈ tubeDomainOpen (endKnot (K := K) side)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsLocalDiffeomorphAt endTubeModel (𝓡 4) ∞ (endTube d side) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ChartedSpace ((E1 × Model 2) × ℝ) EndTubeSource :=
    inferInstanceAs (ChartedSpace (ModelProd (ModelProd E1 (Model 2)) ℝ)
      EndTubeSource)
  letI nativeTubeSourceManifold : IsManifold sourceModel ∞ Source :=
    IsManifold.prod Circle (Model 2)
  letI nativeTubeManifold : IsManifold endTubeModel ∞ EndTubeSource :=
    IsManifold.prod Source Completion.PositiveTime
  have hmodel : endTubeModel = 𝓘(ℝ, (E1 × Model 2) × ℝ) := by
    unfold endTubeModel
    rw [sourceModel_eq]
    exact modelWithCornersSelf_prod.symm
  letI : IsManifold 𝓘(ℝ, (E1 × Model 2) × ℝ) ∞ EndTubeSource := by
    rw [← hmodel]
    exact nativeTubeManifold
  have hs : ContMDiff 𝓘(ℝ, (E1 × Model 2) × ℝ) (𝓡 4) ∞ (endTube d side) := by
    simpa only [hmodel] using endTube_smooth G side
  have hb : Bijective (mfderiv 𝓘(ℝ, (E1 × Model 2) × ℝ) (𝓡 4) (endTube d side) q) := by
    have h := endTube_mfderiv_bijective G side q hq
    rw [hmodel] at h
    exact h
  rw [hmodel]
  exact local_inverse_of_actual_derivative _ hs q hb

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndLocalInverse
