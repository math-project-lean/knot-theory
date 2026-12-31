import KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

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
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

namespace KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes

universe u


local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "IE" => Completion.surfaceEndModel
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "seam" => CompletionNormalMetricSeam.seamSurface

open private seam_ranges_disjoint from
  KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas

private def ambientSeam {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    UnitS3 × Completion.SeamTime d → Completion.Ambient d :=
  if e then Completion.outerSeam d else Completion.innerSeam d

private theorem ambientSeam_open {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    IsOpenEmbedding (ambientSeam d e) := by
  cases e
  · exact (G₀ d).innerSeam_openEmbedding
  · exact (G₀ d).outerSeam_openEmbedding

private def ambientSeamChart {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    letI := (G₀ d).ambientCharts
    PartialDiffeomorph Completion.ambientEndModel IA
      (UnitS3 × Completion.SeamTime d) (Completion.Ambient d) ∞ := by
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let : Nonempty (UnitS3 × Completion.SeamTime d) :=
    ⟨(K 1, seamClock d Completion.endTimeZero)⟩
  let h := ambientSeam_open d e
  let f := ambientSeam d e
  let j := h.toOpenPartialHomeomorph f
  have hi : IsImmersion Completion.ambientEndModel IA ∞ f := by
    cases e
    · exact G.innerSeam_immersion
    · exact G.outerSeam_immersion
  refine { toPartialEquiv := j.toPartialEquiv
           open_source := j.open_source
           open_target := j.open_target
           contMDiffOn_toFun := hi.contMDiff.contMDiffOn
           contMDiffOn_invFun := ?_ }
  intro q hq
  have hg : f ∘ j.symm =ᶠ[𝓝 q] id := by
    filter_upwards [j.open_target.mem_nhds hq] with w hw
    exact j.right_inv hw
  have hs : ContMDiffAt IA Completion.ambientEndModel ∞ j.symm q :=
    (ContMDiffAt.iff_comp_isImmersionAt (hi.isImmersionAt (j.symm q))).2
      ⟨j.continuousAt_symm hq, contMDiffAt_id.congr_of_eventuallyEq hg⟩
  exact hs.contMDiffWithinAt

private def spatialTubeSeamChart {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    PartialDiffeomorph IT Completion.ambientEndModel
      (Source × Completion.SeamTime d) (UnitS3 × Completion.SeamTime d) ∞ where
  __ := (tubularDiffeomorph (ASDGeometry.endKnot (K := K) e)).toOpenPartialHomeomorph.prod
      (OpenPartialHomeomorph.refl (Completion.SeamTime d))
  contMDiffOn_toFun := (tubularDiffeomorph _).contMDiffOn_toFun.prodMap contMDiff_id.contMDiffOn
  contMDiffOn_invFun := (tubularDiffeomorph _).contMDiffOn_invFun.prodMap contMDiff_id.contMDiffOn

/-- Fixed seam-tube map: the original circle and normal disk coordinates and
    the same signed seam time, including the compact-side part. -/
def actualSeamTubeMap {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (z : Source × Completion.SeamTime d) : Completion.Ambient d :=
  CompletionNormalMetricSeam.seamDiskMap d e (z.1.1, z.2) z.1.2

private def seamTubeChart {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    letI := (G₀ d).ambientCharts
    PartialDiffeomorph IT IA (Source × Completion.SeamTime d) (Completion.Ambient d) ∞ := by
  let := (G₀ d).ambientCharts
  exact (spatialTubeSeamChart d e).trans (ambientSeamChart d e)

private theorem seamTubeChart_eq {K : Representative} (d : ImmersedDisk K) (e : Bool) :
    letI := (G₀ d).ambientCharts
    (seamTubeChart d e : Source × Completion.SeamTime d → Completion.Ambient d) =
      actualSeamTubeMap d e := by
  let := (G₀ d).ambientCharts
  funext z
  change ambientSeam d e (tubeMap (ASDGeometry.endKnot (K := K) e) z.1, z.2) =
    actualSeamTubeMap d e z
  rfl

private theorem seamTubeChart_mem_source {K : Representative} (d : ImmersedDisk K) (e : Bool)
    (z : Source × Completion.SeamTime d)
    (hz : ‖z.1.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) e)) :
    letI := (G₀ d).ambientCharts
    z ∈ (seamTubeChart d e).source := by
  let := (G₀ d).ambientCharts
  change z ∈ (spatialTubeSeamChart d e).source ∧
    spatialTubeSeamChart d e z ∈ (ambientSeamChart d e).source
  refine ⟨⟨hz, Set.mem_univ _⟩, ?_⟩
  change spatialTubeSeamChart d e z ∈ (Set.univ : Set (UnitS3 × Completion.SeamTime d))
  exact Set.mem_univ _

private theorem seamTubeChart_targets_disjoint {K : Representative} (d : ImmersedDisk K) :
    letI := (G₀ d).ambientCharts
    Disjoint (seamTubeChart d true).target (seamTubeChart d false).target := by
  let := (G₀ d).ambientCharts
  apply Set.disjoint_left.mpr
  intro q hqT hqF
  have hq (e : Bool) (h : q ∈ (seamTubeChart d e).target) : q ∈ range (ambientSeam d e) := by
    let E := seamTubeChart d e
    have he : E (E.symm q) = q := E.right_inv h
    change ambientSeam d e (spatialTubeSeamChart d e (E.symm q)) = q at he
    exact ⟨spatialTubeSeamChart d e (E.symm q), he⟩
  exact Set.disjoint_left.mp (seam_ranges_disjoint d) (hq true hqT) (hq false hqF)

private def forgetNormal {K : Representative} (d : ImmersedDisk K) :
    Source × Completion.SeamTime d → Circle × Completion.SeamTime d :=
  fun z => (z.1.1, z.2)

private theorem forgetNormal_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff IT IE ∞ (forgetNormal d) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd

private theorem forgetNormal_derivative {K : Representative} (d : ImmersedDisk K)
    (z : Source × Completion.SeamTime d) (v : TangentSpace IT z) :
    mfderiv IT IE (forgetNormal d) z v = (v.1.1, v.2) := by
  have h1 : MDifferentiableAt IT (𝓡 1)
      (fun x : Source × Completion.SeamTime d => x.1.1) z :=
    mdifferentiableAt_fst.comp z mdifferentiableAt_fst
  have h2 : MDifferentiableAt IT 𝓘(ℝ, ℝ) Prod.snd z := mdifferentiableAt_snd
  unfold forgetNormal
  rw [mfderiv_prodMk h1 h2]
  apply Prod.ext
  · change mfderiv IT (𝓡 1) ((Prod.fst : Source → Circle) ∘ Prod.fst) z v = _
    rw [mfderiv_comp z mdifferentiableAt_fst mdifferentiableAt_fst]
    simp only [mfderiv_fst]
    rfl
  · change mfderiv IT 𝓘(ℝ, ℝ) Prod.snd z v = _
    rw [mfderiv_snd]
    rfl

/-- The same surface form pulls back smoothly on the whole union of the two actual seam tubes. -/
theorem the_actual_completed_seam_tube_pulls_back_the_same_surface_covector :
    ∀ {K : Representative} (d : ImmersedDisk K),
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
      ∃ (U : Bool → Set (Completion.Ambient d))
        (projTube : Bool → Completion.Ambient d → Completion.Surface d)
        (A : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ),
        (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle IA (Completion.Ambient d) => A z.proj z.2)
          (Bundle.TotalSpace.proj ⁻¹' (U true ∪ U false)) ∧
        ∀ e, ContMDiffOn IA IS ∞ (projTube e) (U e) ∧
          (∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv IA IS (projTube e) p)) ∧
          ∀ (z : Source × Completion.SeamTime d),
            ‖z.1.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
            let p := actualSeamTubeMap d e z
            p ∈ U e ∧ projTube e p = seam d e (z.1.1, z.2) ∧
            ∀ (v : TangentSpace IT z),
              A p (mfderiv IT IA (actualSeamTubeMap d e) z v) =
                b (seam d e (z.1.1, z.2))
                  (mfderiv IE IS (seam d e) (z.1.1, z.2) (v.1.1, v.2)) := by
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  classical
  intro b hb
  let E := seamTubeChart d
  let U (e : Bool) := (E e).target
  let projTube (e : Bool) := seam d e ∘ forgetNormal d ∘ (E e).symm
  let A₀ (e : Bool) (p : Completion.Ambient d) :
      TangentSpace IA p →L[ℝ] ℝ :=
    (b (projTube e p)).comp (mfderiv IA IS (projTube e) p)
  let A (p : Completion.Ambient d) : TangentSpace IA p →L[ℝ] ℝ :=
    if p ∈ U true then A₀ true p else if p ∈ U false then A₀ false p else 0
  have hopen (e : Bool) : IsOpen (U e) := (E e).open_target
  have hdis : Disjoint (U true) (U false) := seamTubeChart_targets_disjoint d
  have hπ (e : Bool) : ContMDiffOn IA IS ∞ (projTube e) (U e) := by
    have hS : ContMDiff IT IS ∞ (seam d e ∘ forgetNormal d) :=
      (CompletionNormalMetricSeam.seamSurface_smooth d e).comp (forgetNormal_smooth d)
    exact hS.comp_contMDiffOn (E e).contMDiffOn_invFun
  have hA (e : Bool) (p : Completion.Ambient d) (hp : p ∈ U e) : A p = A₀ e p := by
    cases e
    · have hn : p ∉ U true := fun h => Set.disjoint_left.mp hdis h hp
      simp [A, hn, hp]
    · simp [A, hp]
  refine ⟨U, projTube, A, hopen, hdis, ?_, ?_⟩
  · intro z hz
    change z.proj ∈ U true ∪ U false at hz
    have hl (e : Bool) (he : z.proj ∈ U e) :
        ContMDiffAt (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun w : TangentBundle IA (Completion.Ambient d) => A w.proj w.2) z := by
      let pr : TangentBundle IA (Completion.Ambient d) → Completion.Ambient d :=
        Bundle.TotalSpace.proj
      have hp : Continuous pr := FiberBundle.continuous_proj _ _
      have ht : ContMDiffOn (𝓡 4).tangent (𝓡 2).tangent ∞ (tangentMap IA IS (projTube e))
          (pr ⁻¹' U e) := by
        apply ((hπ e).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
          (hopen e).uniqueMDiffOn).congr
        intro w hw
        have hx : w.proj ∈ U e := hw
        have hm := ((hπ e).contMDiffAt ((hopen e).mem_nhds hx)).mdifferentiableAt (by simp)
        exact (tangentMapWithin_eq_tangentMap ((hopen e).uniqueMDiffOn _ hx) hm).symm
      have hn : pr ⁻¹' U e ∈ 𝓝 z := ((hopen e).preimage hp).mem_nhds he
      have hsm := (hb (tangentMap IA IS (projTube e) z)).comp z (ht.contMDiffAt hn)
      apply hsm.congr_of_eventuallyEq
      filter_upwards [hn] with w hw
      change w.proj ∈ U e at hw
      rw [hA e w.proj hw]
      rfl
    exact (hz.elim (hl true) (hl false)).contMDiffWithinAt
  · intro e
    refine ⟨hπ e, hA e, ?_⟩
    intro z hz p
    have hs : z ∈ (E e).source := seamTubeChart_mem_source d e z hz
    have hp : p ∈ U e := by
      change actualSeamTubeMap d e z ∈ (E e).target
      rw [← seamTubeChart_eq d e]
      exact (E e).map_source hs
    have hπF (y : Source × Completion.SeamTime d) (hy : y ∈ (E e).source) :
        projTube e (actualSeamTubeMap d e y) = seam d e (forgetNormal d y) := by
      rw [← seamTubeChart_eq d e]
      change seam d e (forgetNormal d ((E e).symm (E e y))) = _
      exact congrArg (fun x : Source × Completion.SeamTime d => seam d e (forgetNormal d x))
        ((E e).left_inv hy)
    refine ⟨hp, hπF z hs, ?_⟩
    intro v
    have hdF : MDifferentiableAt IT IA (actualSeamTubeMap d e) z := by
      rw [← seamTubeChart_eq d e]
      exact (((E e).contMDiffOn_toFun z hs).contMDiffAt
        ((E e).open_source.mem_nhds hs)).mdifferentiableAt (by simp)
    have hdπ := ((hπ e).contMDiffAt ((hopen e).mem_nhds hp)).mdifferentiableAt (by simp)
    have hdS : MDifferentiableAt IE IS (seam d e) (forgetNormal d z) :=
      ((CompletionNormalMetricSeam.seamSurface_smooth d e) (forgetNormal d z)).mdifferentiableAt (by simp)
    have hdP := ((forgetNormal_smooth d) z).mdifferentiableAt (by simp)
    have hh : projTube e ∘ actualSeamTubeMap d e =ᶠ[𝓝 z] seam d e ∘ forgetNormal d := by
      filter_upwards [(E e).open_source.mem_nhds hs] with y hy
      exact hπF y hy
    have he := congrArg
      (fun L : TangentSpace IT z →L[ℝ] TangentSpace IS ((projTube e ∘ actualSeamTubeMap d e) z) => L v)
      (hh.mfderiv_eq (I := IT) (I' := IS))
    change mfderiv IT IS (projTube e ∘ actualSeamTubeMap d e) z v =
      mfderiv IT IS (seam d e ∘ forgetNormal d) z v at he
    rw [mfderiv_comp_apply z hdπ hdF v, mfderiv_comp_apply z hdS hdP v,
      forgetNormal_derivative d z v] at he
    change A p (mfderiv IT IA (actualSeamTubeMap d e) z v) =
      b (seam d e (forgetNormal d z))
        (mfderiv IE IS (seam d e) (forgetNormal d z) (v.1.1, v.2))
    rw [hA e p hp]
    change b (projTube e p) (mfderiv IA IS (projTube e) p
      (mfderiv IT IA (actualSeamTubeMap d e) z v)) = _
    have hread := congrArg (fun w : Model 2 => b (projTube e p) w) he
    refine hread.trans ?_
    change b (projTube e (actualSeamTubeMap d e z)) _ = _
    rw [hπF z hs]

/-- Apply the same pullback to the actual original B from B4474, without choosing another flat boundary. -/
theorem the_original_parameter_supplies_actual_seam_pullback_and_its_same_diagonal_baseline :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    (∀ (d : ImmersedDisk K),
    letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
    letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
    letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
    letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
    ∀ (b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ),
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) →
      ∃ (U : Bool → Set (Completion.Ambient d))
        (projTube : Bool → Completion.Ambient d → Completion.Surface d)
        (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
        (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
        ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2)
          (Bundle.TotalSpace.proj ⁻¹' (U true ∪ U false)) ∧
        ∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
          (∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
          ∀ (z : Source × Completion.SeamTime d),
            ‖z.1.2‖ < tubeRadius (ASDGeometry.endKnot (K := K) e) →
            let p := (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z
            p ∈ U e ∧ projTube e p = CompletionNormalMetricSeam.seamSurface d e (z.1.1, z.2) ∧
            ∀ (v : TangentSpace (sourceModel.prod 𝓘(ℝ, ℝ)) z),
              A p (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z v) =
                b (CompletionNormalMetricSeam.seamSurface d e (z.1.1, z.2))
                  (mfderiv Completion.surfaceEndModel (𝓡 2) (CompletionNormalMetricSeam.seamSurface d e) (z.1.1, z.2) (v.1.1, v.2))) ∧
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            ∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2)
                (Bundle.TotalSpace.proj ⁻¹' (U true ∪ U false)) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w := by
  intro m hm x hx ν ell hν hc K
  refine ⟨?_, ?_⟩
  · intro d b hb
    exact the_actual_completed_seam_tube_pulls_back_the_same_surface_covector d b hb
  · obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, hD⟩ :=
      the_same_original_diagonal_baseline_supplies_one_collared_surface_covector.{u}
        m hm x hx ν ell hν hc
    refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, ?_⟩
    intro d
    let G := G₀ d
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.surfaceCharts
    let := G.surfaceManifold
    obtain ⟨b, hb, hRim, hOff, hNative⟩ := hD d
    obtain ⟨U, projTube, A, hU, hdis, hA, hπ⟩ :=
      the_actual_completed_seam_tube_pulls_back_the_same_surface_covector d b hb
    refine ⟨b, hb, hRim, hOff, U, projTube, A, hU, hdis, hA, (fun e => ⟨(hπ e).1, (hπ e).2.1⟩), ?_⟩
    intro e p hp v t a k z w
    have hr := (((hβ e).2.2.1.trans_lt (innerRadius_lt_outerRadius k)).trans (outerRadius_lt_tubeRadius k))
    have hz : ‖z.1.2‖ < tubeRadius k := hp.trans hr
    obtain ⟨hUz, hPz, hrow⟩ := (hπ e).2.2 z hz
    refine ⟨hUz, hPz, ?_⟩
    exact (hrow (w,a)).trans (hNative e p hp v t a)

end KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes
