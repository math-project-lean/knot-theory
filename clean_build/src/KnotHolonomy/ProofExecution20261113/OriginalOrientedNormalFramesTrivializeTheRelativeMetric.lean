import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame
import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrientedNormalFramesTrivializeTheRelativeMetric

-- Read the two columns of the oriented frame in the original quotient
-- chart.  The smoothness statement is restricted to its base set.
set_option maxHeartbeats 700000 in
private theorem column :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  ∀ (a : Completion.Surface d) (i : Fin 2),
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞
      (fun p => (quotientTrivialization d a
        (⟨p, orientedNormalFrame d a i p⟩ : NormalTotal d)).2)
      (localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a i
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let e := quotientTrivialization d a
  let s : Completion.Surface d → NormalTotal d :=
    fun p => ⟨p, orientedNormalFrame d a i p⟩
  have hs : ContMDiffOn (𝓡 2) J ∞ s (localBaseSet d a) :=
    (orientedNormalFrame_spec d a).1 i
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  obtain ⟨_, _, _, _, _, he, _⟩ := hcharts a
  have hm : MapsTo s (localBaseSet d a) e.source := fun ⦃_⦄ hp => hp
  have h : ContMDiffOn (𝓡 2) J ∞ (e ∘ s) (localBaseSet d a) :=
    he.comp hs hm
  exact fun p hp => (h p hp).snd

-- Reconstruction is a linear combination of columns in the *same*
-- chart.  In particular no transition between the two bases is assumed.
set_option maxHeartbeats 700000 in
private theorem forwardSmooth :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ a : Completion.Surface d,
    let U := localBaseSet d a
    let S := U ×ˢ (Set.univ : Set (Model 2))
    let f : Completion.Surface d × Model 2 → NormalTotal d :=
      fun z => ⟨z.1, normalVector d a z.1 z.2⟩
    ContMDiffOn J J ∞ f S := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a
  let U := localBaseSet d a
  let S := U ×ˢ (Set.univ : Set (Model 2))
  let f : Completion.Surface d × Model 2 → NormalTotal d :=
    fun z => ⟨z.1, normalVector d a z.1 z.2⟩
  let e := quotientTrivialization d a
  let c := fun (i : Fin 2) (p : Completion.Surface d) =>
    (e (⟨p, orientedNormalFrame d a i p⟩ : NormalTotal d)).2
  let b := fun i : Fin 2 => innerSL ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let w : Completion.Surface d × Model 2 → Model 2 :=
    fun z => b 0 z.2 • c 0 z.1 + b 1 z.2 • c 1 z.1
  have hp : ContMDiffOn J (𝓡 2) ∞
      (Prod.fst : Completion.Surface d × Model 2 → Completion.Surface d) S :=
    contMDiff_fst.contMDiffOn
  have hv : ContMDiff J 𝓘(ℝ, Model 2) ∞
      (Prod.snd : Completion.Surface d × Model 2 → Model 2) :=
    contMDiff_snd
  have hc (i : Fin 2) : ContMDiffOn J 𝓘(ℝ, Model 2) ∞
      (fun z : Completion.Surface d × Model 2 => c i z.1) S :=
    (column d a i).comp hp (fun ⦃_⦄ hz => hz.1)
  have hb (i : Fin 2) : ContMDiffOn J 𝓘(ℝ, ℝ) ∞
      (fun z : Completion.Surface d × Model 2 => b i z.2) S :=
    ((b i).contMDiff.comp hv).contMDiffOn
  have hw : ContMDiffOn J 𝓘(ℝ, Model 2) ∞ w S :=
    ((hb 0).smul (hc 0)).add ((hb 1).smul (hc 1))
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  obtain ⟨_, _, _, _, ht, _, he, _, _, _, hvalues⟩ := hcharts a
  have hm : MapsTo (fun z => (z.1, w z)) S e.target := by
    rw [show e.target = S from ht]
    exact fun ⦃_⦄ hz => ⟨hz.1, mem_univ _⟩
  have h := he.comp (hp.prodMk hw) hm
  apply h.congr
  intro z hz
  have hz' : z.1 ∈ U := hz.1
  let L := localFiberEquiv d a z.1 hz'
  have hcol (i : Fin 2) : c i z.1 = L (orientedNormalFrame d a i z.1) :=
    congrArg Prod.snd ((hvalues z.1 hz').1 (orientedNormalFrame d a i z.1))
  have hvz : normalVector d a z.1 z.2 =
      b 0 z.2 • orientedNormalFrame d a 0 z.1 +
      b 1 z.2 • orientedNormalFrame d a 1 z.1 := by
    simp only [normalVector, add_apply,
      ContinuousLinearMap.smulRight_apply, b]
  have hwz : w z = L (normalVector d a z.1 z.2) := by
    dsimp only [w]
    rw [hcol, hcol, hvz, map_add, map_smul, map_smul]
  have hi := (hvalues z.1 hz').2.1 (w z)
  change e.toOpenPartialHomeomorph.symm (z.1, w z) =
    (⟨z.1, L.symm (w z)⟩ : NormalTotal d) at hi
  change f z = e.toOpenPartialHomeomorph.symm (z.1, w z)
  rw [hi, hwz, ContinuousLinearEquiv.symm_apply_apply]

-- Evaluate the pulled-back bilinear form on a frame section and the
-- tautological vector.  The second input into the total space is id.
set_option maxHeartbeats 700000 in
private theorem componentSmooth :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ (a : Completion.Surface d) (i : Fin 2),
    ContMDiffOn J 𝓘(ℝ, ℝ) ∞
      (fun x : NormalTotal d =>
        relativeInnerCLM d x.proj (orientedNormalFrame d a i x.proj) x.snd)
      {x | x.proj ∈ localBaseSet d a} := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a i
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  obtain ⟨hbundle, _, hproj, _⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  let := hbundle
  have hmetric := (relativeInnerCLM_smooth d).comp hproj
  have hid : ContMDiff J J ∞ (id : NormalTotal d → NormalTotal d) := contMDiff_id
  intro x hx
  have hframe := ((orientedNormalFrame_spec d a).1 i).contMDiffAt
    ((localBaseSet_isOpen d a).mem_nhds (show x.proj ∈ localBaseSet d a from hx))
  have hpair : ContMDiffAt J ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : NormalTotal d =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial (Completion.Surface d) ℝ)
          y.proj (relativeInnerCLM d y.proj (orientedNormalFrame d a i y.proj) y.snd)) x := by
    exact ContMDiffAt.clm_bundle_apply₂ (𝕜 := ℝ) (IB := 𝓡 2) (IM := J)
      (F₁ := Model 2) (F₂ := Model 2) (F₃ := ℝ)
      (E₁ := CompletedNormalFiber d) (E₂ := CompletedNormalFiber d)
      (E₃ := Bundle.Trivial (Completion.Surface d) ℝ)
      (b := fun y : NormalTotal d => y.proj)
      (ψ := fun y : NormalTotal d => relativeInnerCLM d y.proj)
      (v := fun y : NormalTotal d => orientedNormalFrame d a i y.proj)
      (w := fun y : NormalTotal d => y.snd)
      (hmetric x) (hframe.comp x (hproj x)) (hid x)
  rw [contMDiffAt_totalSpace] at hpair
  exact hpair.2.contMDiffWithinAt

set_option maxHeartbeats 700000 in
private theorem backwardSmooth :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  ∀ a : Completion.Surface d,
    let U := localBaseSet d a
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    let g : NormalTotal d → Completion.Surface d × Model 2 :=
      fun x => (x.proj, normalCoordinates d a x.proj x.snd)
    ContMDiffOn J J ∞ g T := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a
  let U := localBaseSet d a
  let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
  obtain ⟨_, _, hp, _⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let k := fun (i : Fin 2) (x : NormalTotal d) =>
    relativeInnerCLM d x.proj (orientedNormalFrame d a i x.proj) x.snd
  have hk (i : Fin 2) : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (k i) T :=
    componentSmooth d a i
  have hb (i : Fin 2) : ContMDiffOn J 𝓘(ℝ, Model 2) ∞
      (fun _ : NormalTotal d => b i) T := contMDiffOn_const
  have hc : ContMDiffOn J 𝓘(ℝ, Model 2) ∞
      (fun x => normalCoordinates d a x.proj x.snd) T := by
    apply (((hk 0).smul (hb 0)).add ((hk 1).smul (hb 1))).congr
    intro x _
    change normalCoordinates d a x.proj x.snd = k 0 x • b 0 + k 1 x • b 1
    simp only [normalCoordinates, add_apply, ContinuousLinearMap.smulRight_apply, k, b]
  exact hp.contMDiffOn.prodMk hc

-- The two metric identities concern the prescribed relative metric,
-- without any norm on the quotient fibers.
set_option maxHeartbeats 700000 in
private theorem fiberLaws :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let U := localBaseSet d a
    let S := U ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    let f : Completion.Surface d × Model 2 → NormalTotal d :=
      fun z => ⟨z.1, normalVector d a z.1 z.2⟩
    let g : NormalTotal d → Completion.Surface d × Model 2 :=
      fun x => (x.proj, normalCoordinates d a x.proj x.snd)
    LeftInvOn g f S ∧ RightInvOn g f T ∧
    (∀ z ∈ S, q (f z) = ‖z.2‖ ^ 2) ∧
    (∀ x ∈ T, ‖(g x).2‖ ^ 2 = q x) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact Prod.ext rfl ((normalCoordinates_spec d a z.1 hz.1).1 z.2)
  · intro x hx
    exact congrArg (fun v => (⟨x.proj, v⟩ : NormalTotal d))
      ((normalCoordinates_spec d a x.proj hx).2.1 x.snd)
  · intro z hz
    exact (relativeInnerCLM_apply d z.1 (normalVector d a z.1 z.2)
      (normalVector d a z.1 z.2)).symm.trans
      (((normalCoordinates_spec d a z.1 hz.1).2.2.1 z.2 z.2).trans
        (real_inner_self_eq_norm_sq z.2))
  · intro x hx
    exact (real_inner_self_eq_norm_sq (normalCoordinates d a x.proj x.snd)).symm.trans
      (((normalCoordinates_spec d a x.proj hx).2.2.2 x.snd x.snd).trans
        (relativeInnerCLM_apply d x.proj x.snd x.snd))

set_option maxHeartbeats 700000 in
theorem oriented_normal_frames_trivialize_the_relative_metric :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let q : NormalTotal d → ℝ := fun x => relativeInner d x.proj x.snd x.snd
  ∀ a : Completion.Surface d,
    let U := localBaseSet d a
    let S := U ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    let f : Completion.Surface d × Model 2 → NormalTotal d :=
      fun z => ⟨z.1, normalVector d a z.1 z.2⟩
    let g : NormalTotal d → Completion.Surface d × Model 2 :=
      fun x => (x.proj, normalCoordinates d a x.proj x.snd)
    let χ := surfaceChart d a
    χ.target = U ∧ a ∈ χ.target ∧
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source ∧
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ χ.symm χ.target ∧
    ContMDiffOn J J ∞ f S ∧ ContMDiffOn J J ∞ g T ∧
    LeftInvOn g f S ∧ RightInvOn g f T ∧
    (∀ z ∈ S, q (f z) = ‖z.2‖ ^ 2) ∧
    (∀ x ∈ T, ‖(g x).2‖ ^ 2 = q x) ∧
    ∃ j : PartialDiffeomorph J J (Completion.Surface d × Model 2) (NormalTotal d) ∞,
      j.source = S ∧ j.target = T ∧
      (∀ z, j z = f z) ∧ (∀ x, j.symm x = g x) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  dsimp only
  intro a
  let U := localBaseSet d a
  let S := U ×ˢ (Set.univ : Set (Model 2))
  let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
  let f : Completion.Surface d × Model 2 → NormalTotal d :=
    fun z => ⟨z.1, normalVector d a z.1 z.2⟩
  let g : NormalTotal d → Completion.Surface d × Model 2 :=
    fun x => (x.proj, normalCoordinates d a x.proj x.snd)
  obtain ⟨ht, ha, hc, hci⟩ := surfaceChart_spec d a
  have hf := forwardSmooth d a
  have hg := backwardSmooth d a
  obtain ⟨hl, hr, hn, hni⟩ := fiberLaws d a
  have ho : IsOpen U := localBaseSet_isOpen d a
  let j : PartialDiffeomorph J J (Completion.Surface d × Model 2) (NormalTotal d) ∞ :=
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := fun ⦃_⦄ hz => hz.1
      map_target' := fun ⦃_⦄ hx => ⟨hx, mem_univ _⟩
      left_inv' := hl
      right_inv' := hr
      open_source := ho.prod isOpen_univ
      open_target := ho.preimage (normalTotal_proj_continuous d)
      contMDiffOn_toFun := hf
      contMDiffOn_invFun := hg }
  exact ⟨ht, ha, hc, hci, hf, hg, hl, hr, hn, hni, j, rfl, rfl,
    fun _ => rfl, fun _ => rfl⟩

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
    let U := localBaseSet d a
    let S := U ×ˢ (Set.univ : Set (Model 2))
    let T := (TotalSpace.proj : NormalTotal d → Completion.Surface d) ⁻¹' U
    let f : Completion.Surface d × Model 2 → NormalTotal d :=
      fun z => ⟨z.1, normalVector d a z.1 z.2⟩
    let g : NormalTotal d → Completion.Surface d × Model 2 :=
      fun x => (x.proj, normalCoordinates d a x.proj x.snd)
    let χ := surfaceChart d a
    χ.target = U ∧ a ∈ χ.target ∧
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ χ χ.source ∧
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Model 2) ∞ χ.symm χ.target ∧
    ContMDiffOn J J ∞ f S ∧ ContMDiffOn J J ∞ g T ∧
    LeftInvOn g f S ∧ RightInvOn g f T ∧
    (∀ z ∈ S, q (f z) = ‖z.2‖ ^ 2) ∧
    (∀ x ∈ T, ‖(g x).2‖ ^ 2 = q x) ∧
    ∃ j : PartialDiffeomorph J J (Completion.Surface d × Model 2) (NormalTotal d) ∞,
      j.source = S ∧ j.target = T ∧
      (∀ z, j z = f z) ∧ (∀ x, j.symm x = g x) := oriented_normal_frames_trivialize_the_relative_metric

end KnotHolonomy.ProofExecution20261113.OriginalOrientedNormalFramesTrivializeTheRelativeMetric
