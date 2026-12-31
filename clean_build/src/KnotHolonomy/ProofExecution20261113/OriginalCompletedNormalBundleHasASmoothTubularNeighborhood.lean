import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalDisksHaveIdentityQuotientDerivative
import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasSmoothQuotientCharts
import KnotHolonomy.ProofExecution20261113.OriginalNormalDiskCoordinatesGiveALocalDiffeomorphism
import KnotHolonomy.ProofExecution20261113.OriginalEmbeddedSurfaceHasASmoothInverseNeighborhood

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
open OriginalCompletedNormalDisksHaveIdentityQuotientDerivative
open OriginalCompletedNormalBundleHasSmoothQuotientCharts
open OriginalNormalDiskCoordinatesGiveALocalDiffeomorphism
open OriginalEmbeddedSurfaceHasASmoothInverseNeighborhood

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasASmoothTubularNeighborhood

section InBundleCoordinates

variable {S : Type} [TopologicalSpace S] [ChartedSpace (Model 2) S]
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ModelProd (Model 2) (Model 2)) X]
variable {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]

-- The input to the inverse function theorem is one normed space.
-- Keep this model separate from the product model of the bundle chart.
set_option maxHeartbeats 750000 in
private theorem smoothInDiskCoordinates
    (a : OpenPartialHomeomorph S (Model 2))
    (ha : ∀ y ∈ a.target, ContMDiffAt (𝓡 2) (𝓡 2) ∞ a.symm y)
    (E : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, Model 2))
      ((𝓡 2).prod 𝓘(ℝ, Model 2)) X (S × Model 2) ∞)
    (htarget : E.target = a.source ×ˢ univ)
    (z : S → X) (hzero : ∀ q ∈ a.source, E.symm (q, 0) = z q)
    (F : X → P) (ι : S → P) (haxis : ∀ q, F (z q) = ι q)
    (p : S) (hp : p ∈ a.source)
    (hnear : ∀ᶠ x in 𝓝 (z p),
      ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, Model 2)) (𝓡 4) ∞ F x) :
    let f := fun w : Model 2 × Model 2 => F (E.symm (a.symm w.1, w.2))
    (∀ᶠ w in 𝓝 (a p, (0 : Model 2)),
      ContMDiffAt 𝓘(ℝ, Model 2 × Model 2) (𝓡 4) ∞ f w) ∧
    ∀ᶠ y in 𝓝 (a p), f (y, 0) = ι (a.symm y) := by
  let J := (𝓡 2).prod 𝓘(ℝ, Model 2)
  let I := 𝓘(ℝ, Model 2 × Model 2)
  let A : Model 2 × Model 2 → S × Model 2 := fun w => (a.symm w.1, w.2)
  let B : Model 2 × Model 2 → X := E.symm ∘ A
  let w₀ : Model 2 × Model 2 := (a p, 0)
  have hcentre : B w₀ = z p := by
    change E.symm (a.symm (a p), 0) = z p
    rw [a.left_inv hp, hzero p hp]
  have hB : ∀ w : Model 2 × Model 2, w.1 ∈ a.target →
      ContMDiffAt I J ∞ B w := by
    intro w hw
    have hfst : ContMDiffAt I (𝓡 2) ∞
        (@Prod.fst (Model 2) (Model 2)) w :=
      contDiff_fst.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt I 𝓘(ℝ, Model 2) ∞
        (@Prod.snd (Model 2) (Model 2)) w :=
      contDiff_snd.contMDiff.contMDiffAt
    have hbase : ContMDiffAt I (𝓡 2) ∞
        (fun u : Model 2 × Model 2 => a.symm u.1) w :=
      (ha _ hw).comp w hfst
    have hA : ContMDiffAt I J ∞ A w := hbase.prodMk hsnd
    have hAw : A w ∈ E.target := by
      rw [htarget]
      exact ⟨a.map_target hw, Set.mem_univ _⟩
    have hE : ContMDiffAt J J ∞ E.symm (A w) :=
      E.symm.contMDiffOn_toFun.contMDiffAt (E.open_target.mem_nhds hAw)
    exact hE.comp w hA
  have hlim : Tendsto B (𝓝 w₀) (𝓝 (z p)) := by
    rw [← hcentre]
    exact (hB w₀ (a.map_source hp)).continuousAt
  have hfirst : ∀ᶠ w in 𝓝 w₀, w.1 ∈ a.target := by
    have hfst : ContinuousAt (@Prod.fst (Model 2) (Model 2)) w₀ :=
      continuous_fst.continuousAt
    exact hfst.preimage_mem_nhds (a.open_target.mem_nhds (a.map_source hp))
  constructor
  · filter_upwards [hfirst, hlim.eventually hnear] with w hw hF
    exact hF.comp w (hB w hw)
  · filter_upwards [a.open_target.mem_nhds (a.map_source hp)] with y hy
    rw [hzero _ (a.map_target hy), haxis]

-- Restrict the germ of f ∘ D.symm to D.target by composing with the
-- partial identity D.symm.trans D. Every inverse cancellation then takes
-- place inside its true domain, including away from the zero section.
set_option maxHeartbeats 750000 in
private theorem returnToBundle
    (E : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, Model 2))
      ((𝓡 2).prod 𝓘(ℝ, Model 2)) X (S × Model 2) ∞)
    (D : PartialDiffeomorph 𝓘(ℝ, Model 2 × Model 2)
      ((𝓡 2).prod 𝓘(ℝ, Model 2)) (Model 2 × Model 2) (S × Model 2) ∞)
    (F : X → P) (f : Model 2 × Model 2 → P)
    (hformula : ∀ w ∈ D.source, f w = F (E.symm (D w)))
    (x : X) (hx : x ∈ E.source) (ht : E x ∈ D.target)
    (hlocal : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2))
      (𝓡 4) ∞ (f ∘ D.symm) (E x)) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2)) (𝓡 4) ∞ F x := by
  obtain ⟨Φ, hΦ, heq⟩ := hlocal
  let T := D.symm.trans D
  have hsource : E x ∈ T.source :=
    ⟨ht, D.symm.map_source ht⟩
  have hTx : T (E x) = E x := D.right_inv ht
  have himage : T (E x) ∈ Φ.source := by
    rw [hTx]
    exact hΦ
  refine ⟨E.trans (T.trans Φ), ⟨hx, hsource, himage⟩, ?_⟩
  intro y hy
  have hyE : y ∈ E.source := hy.1
  have hyD : E y ∈ D.target := hy.2.1.1
  have hyback : D.symm (E y) ∈ D.source := hy.2.1.2
  have hTy : T (E y) = E y := D.right_inv hyD
  have hyΦ : E y ∈ Φ.source := by
    have htΦ : T (E y) ∈ Φ.source := hy.2.2
    rw [hTy] at htΦ
    exact htΦ
  change F y = Φ (T (E y))
  rw [hTy, ← heq hyΦ]
  change F y = f (D.symm (E y))
  have hD : D (D.symm (E y)) = E y := D.right_inv hyD
  have hE : E.symm (E y) = y := E.left_inv hyE
  rw [hformula _ hyback, hD, hE]

end InBundleCoordinates

-- Select the actual quotient chart at the point under consideration.
-- Its inverse on a fixed fibre is precisely the slice used to compute
-- the derivative in the completed normal disk theorem.
set_option maxHeartbeats 1400000 in
private theorem localAtSection :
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
  ∀ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    (∀ p, ∀ᶠ x in 𝓝 (z p), ContMDiffAt J (𝓡 4) ∞ F x) →
    (∀ (p a : Completion.Surface d) (hp : p ∈ localBaseSet d a),
      let γ : Model 2 → NormalTotal d := fun v => ⟨p, (localFiberEquiv d a p hp).symm v⟩
      fderiv ℝ (localDefiningMap d a ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2)) →
    ∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p) := by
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
  dsimp only
  intro F haxis hnear hnormal p
  let h := fixedRankTwoImmersionChart d p
  let a : OpenPartialHomeomorph (Completion.Surface d) (Model 2) := h.domChart
  let e := quotientTrivialization d p
  let y₀ : Model 2 := a p
  obtain ⟨_, _, _, _, _, _, hcharts⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  obtain ⟨_, _, hp, hsource, htarget, hfwd, hbwd, _, _, _, hfiber⟩ := hcharts p
  let E : PartialDiffeomorph J J (NormalTotal d) (Completion.Surface d × Model 2) ∞ :=
    { toPartialEquiv := e.toOpenPartialHomeomorph.toPartialEquiv
      open_source := e.toOpenPartialHomeomorph.open_source
      open_target := e.toOpenPartialHomeomorph.open_target
      contMDiffOn_toFun := hfwd
      contMDiffOn_invFun := hbwd }
  have hzsrc : z p ∈ E.source := by
    change z p ∈ (quotientTrivialization d p).source
    rw [hsource]
    exact hp
  have hEz : E (z p) = (p, 0) := (hfiber p hp).2.2.1
  have hEt : E.target = a.source ×ˢ univ := htarget
  have hzero : ∀ q ∈ a.source, E.symm (q, 0) = z q :=
    fun q hq => (hfiber q hq).2.2.2
  have hinv : ∀ y ∈ a.target, ContMDiffAt (𝓡 2) (𝓡 2) ∞ a.symm y :=
    fun _ hy => contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hy
  let f : Model 2 × Model 2 → Completion.Ambient d := fun w =>
    F (e.toOpenPartialHomeomorph.symm (a.symm w.1, w.2))
  obtain ⟨hsmooth, hbase⟩ := smoothInDiskCoordinates a hinv E hEt z hzero
    F (Completion.surfaceMap d) haxis p hp (hnear p)
  let γ : Model 2 → NormalTotal d :=
    fun v => ⟨p, (localFiberEquiv d p p hp).symm v⟩
  have hslice : ∀ v : Model 2, f (y₀, v) = F (γ v) := by
    intro v
    change F (E.symm (a.symm (a p), v)) = F (γ v)
    rw [a.left_inv hp]
    exact congrArg F ((hfiber p hp).2.1 v)
  have hfun : (fun v : Model 2 => localDefiningMap d p (f (y₀, v))) =
      localDefiningMap d p ∘ F ∘ γ := by
    funext v
    exact congrArg (localDefiningMap d p) (hslice v)
  have hvertical : ∀ v : Model 2,
      fderiv ℝ (fun u : Model 2 => localDefiningMap d p (f (y₀, u))) 0 v = v := by
    intro v
    have hd : fderiv ℝ (localDefiningMap d p ∘ F ∘ γ) 0 =
        ContinuousLinearMap.id ℝ (Model 2) :=
      hnormal p p hp
    rw [hfun]
    exact DFunLike.congr_fun hd v
  obtain ⟨_, D, _, _, hD, htargetD, _, _, _, hlocal, _, _⟩ :=
    normal_disk_coordinates_give_a_local_diffeomorphism d p f hsmooth hbase hvertical
  have hformula : ∀ w ∈ D.source, f w = F (E.symm (D w)) := by
    intro w hw
    exact congrArg (fun q => F (E.symm q)) (hD w hw).symm
  have hEtD : E (z p) ∈ D.target := by
    rw [hEz]
    exact htargetD
  have hlocalE : IsLocalDiffeomorphAt J (𝓡 4) ∞ (f ∘ D.symm) (E (z p)) := by
    rw [hEz]
    exact hlocal
  exact returnToBundle E D F f hformula (z p) hzsrc hEtD hlocalE

-- The ambient and surface chart instances come from the same geometry
-- value as the embedding used in the injective-neighborhood theorem.
-- Hausdorffness is required for the total space of this very bundle.
set_option maxHeartbeats 1400000 in
private theorem globalInverse :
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
  ∀ F : NormalTotal d → Completion.Ambient d,
    (∀ p, F (z p) = Completion.surfaceMap d p) →
    (∀ p, IsLocalDiffeomorphAt J (𝓡 4) ∞ F (z p)) →
    ∃ D : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ D.source ∧
      EqOn D F D.source ∧
      D.target = F '' D.source ∧
      range (Completion.surfaceMap d) ⊆ D.target ∧
      (∀ p, D.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ D.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ D.symm) D.target ∧
      (∀ p, (projBase ∘ D.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ D.source, (projBase ∘ D.symm) (F x) = projBase x) ∧
      ∀ {B : Type} [TopologicalSpace B] (C : Set B), IsCompact C →
        ∀ j : B × Model 2 → NormalTotal d, (∀ b ∈ C, ContinuousAt j (b, 0)) →
          (∀ b ∈ C, j (b, 0) ∈ range z) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ C, ∀ u : Model 2, ‖u‖ < ε →
            j (b, u) ∈ D.source ∧ D.symm (F (j (b, u))) = j (b, u) := by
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
  intro F haxis hlocal
  obtain ⟨_, hT₂, hproj, hsection, hleft, _, _⟩ :=
    the_completed_normal_bundle_has_smooth_quotient_charts d
  let := hT₂
  have hz : Continuous z := hsection.continuous
  have hπ : ContMDiff J (𝓡 2) ∞ projBase := hproj
  have hfix : ∀ p, projBase (z p) = p := hleft
  obtain ⟨D, hcontains, _, heq, htarget, himage, hinv, haxisOnly, hread, hcompact⟩ :=
    smooth_inverse_neighborhood_of_surface_lift d G J z F hz haxis hlocal
      univ isOpen_univ (Set.subset_univ _)
  obtain ⟨hsmooth, hright, hproject⟩ := hread projBase hπ hfix
  exact ⟨D, hcontains, heq, htarget, himage, hinv, haxisOnly,
    hsmooth, hright, hproject, hcompact⟩

set_option maxHeartbeats 750000 in
/-- One open neighborhood of the entire normal axis, with its smooth
inverse and retraction. The compact parameter assertion reads the inverse
on uniform disks only over a given compact family of centre points. -/
theorem completed_normal_bundle_has_a_smooth_tubular_neighborhood :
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
    ∃ D : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ D.source ∧
      EqOn D F D.source ∧
      D.target = F '' D.source ∧
      range (Completion.surfaceMap d) ⊆ D.target ∧
      (∀ p, D.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ D.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ D.symm) D.target ∧
      (∀ p, (projBase ∘ D.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ D.source, (projBase ∘ D.symm) (F x) = projBase x) ∧
      ∀ {B : Type} [TopologicalSpace B] (C : Set B), IsCompact C →
        ∀ j : B × Model 2 → NormalTotal d, (∀ b ∈ C, ContinuousAt j (b, 0)) →
          (∀ b ∈ C, j (b, 0) ∈ range z) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ C, ∀ u : Model 2, ‖u‖ < ε →
            j (b, u) ∈ D.source ∧ D.symm (F (j (b, u))) = j (b, u) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := normalFiberBundle d
  let := normalVectorBundle d
  obtain ⟨F, haxis, hnear, hnormal, hfixed, hends⟩ :=
    completed_normal_disks_have_identity_quotient_derivative d
  have hlocal : ∀ p : Completion.Surface d,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, Model 2)) (𝓡 4) ∞ F
        (⟨p, 0⟩ : NormalTotal d) := localAtSection d F haxis hnear hnormal
  exact ⟨F, haxis, hnear, hnormal, hfixed, hends, hlocal,
    globalInverse d F haxis hlocal⟩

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
    ∃ D : PartialDiffeomorph J (𝓡 4) (NormalTotal d) (Completion.Ambient d) ∞,
      range z ⊆ D.source ∧
      EqOn D F D.source ∧
      D.target = F '' D.source ∧
      range (Completion.surfaceMap d) ⊆ D.target ∧
      (∀ p, D.symm (Completion.surfaceMap d p) = z p) ∧
      (∀ x ∈ D.source, ∀ p, F x = Completion.surfaceMap d p ↔ x = z p) ∧
      ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projBase ∘ D.symm) D.target ∧
      (∀ p, (projBase ∘ D.symm) (Completion.surfaceMap d p) = p) ∧
      (∀ x ∈ D.source, (projBase ∘ D.symm) (F x) = projBase x) ∧
      ∀ {B : Type} [TopologicalSpace B] (C : Set B), IsCompact C →
        ∀ j : B × Model 2 → NormalTotal d, (∀ b ∈ C, ContinuousAt j (b, 0)) →
          (∀ b ∈ C, j (b, 0) ∈ range z) →
          ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ C, ∀ u : Model 2, ‖u‖ < ε →
            j (b, u) ∈ D.source ∧ D.symm (F (j (b, u))) = j (b, u) := completed_normal_bundle_has_a_smooth_tubular_neighborhood

end KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalBundleHasASmoothTubularNeighborhood
