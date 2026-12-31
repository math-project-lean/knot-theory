import KnotHolonomy.ProofExecution20261113.OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Filter Topology Manifold Bundle MeasureTheory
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

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

open OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient (normalCurvatureRead)
open CompletionNativeEndNormalMetric (endSurface endSurface_smooth)

local notation "E" => Model 2
local notation "J" => 𝓘(ℝ, Model 2)
local notation "P" => Circle × Completion.PositiveTime

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCompletedBaselineHasZeroChartCurlOnBothOpenEnds

local notation "R" => Model 1
local notation "J₁" => 𝓘(ℝ, Model 1)
local notation "I₁" => 𝓡 1

-- The alternating part of a bilinear form on the model of Circle vanishes.
private theorem line_symmetry (D : R →L[ℝ] R →L[ℝ] ℝ) (u v : R) :
    D u v = D v u := by
  let w : R := WithLp.toLp 2 (fun _ => (1 : ℝ))
  have h (z : R) : z = z 0 • w := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [w]
  calc
    D u v = D (u 0 • w) (v 0 • w) := congrArg₂ (fun x y => D x y) (h u) (h v)
    _ = D (v 0 • w) (u 0 • w) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    _ = D v u := congrArg₂ (fun x y => D x y) (h v).symm (h u).symm

-- Pulling back from the line, the second derivative of the coordinate
-- contributes symmetrically, as does the differentiated coefficient.
private theorem line_pullback
    (C : R → R →L[ℝ] ℝ) (f : E → R) (y : E)
    (hC : DifferentiableAt ℝ C (f y)) (hf : ContDiffAt ℝ ∞ f y) :
    let B := fun z => (C (f z)).comp (fderiv ℝ f z)
    DifferentiableAt ℝ B y ∧ ∀ u v, fderiv ℝ B y u v = fderiv ℝ B y v u := by
  intro B
  have hf' := hf.differentiableAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y := by
    have hf2 : ContDiffAt ℝ 2 f y := hf.of_le (by norm_num)
    obtain ⟨D, ⟨U, hU, h⟩, hs⟩ :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf2
    have he : fderiv ℝ f =ᶠ[𝓝 y] D := by
      filter_upwards [hU] with z hz
      exact (h z hz).fderiv
    exact (hs.differentiableAt (by simp)).congr_of_eventuallyEq he
  have hc := hC.comp y hf'
  refine ⟨hc.clm_comp hD, ?_⟩
  intro u v
  have hsym := (hf.isSymmSndFDerivAt (by simp)).eq u v
  have he (r s : E) : fderiv ℝ B y r s =
      C (f y) (fderiv ℝ (fderiv ℝ f) y r s) +
        fderiv ℝ C (f y) (fderiv ℝ f y r) (fderiv ℝ f y s) := by
    change fderiv ℝ (fun z => ((C ∘ f) z).comp (fderiv ℝ f z)) y r s = _
    rw [fderiv_clm_comp hc hD, fderiv_comp y hC hf']
    rfl
  rw [he u v, he v u, hsym, line_symmetry _ (fderiv ℝ f y u) (fderiv ℝ f y v)]

private def coordinateRow (β : LongitudeForm) (s : Circle) (x : R) : R →L[ℝ] ℝ :=
  let c := chartAt R s
  (β (c.symm x)).comp ((mfderiv J₁ I₁ c.symm x).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

private theorem coordinate_smooth (β : LongitudeForm)
    (hb : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle I₁ Circle => β z.proj z.2)) (s : Circle) :
    ContDiffOn ℝ ∞ (coordinateRow β s) (chartAt R s).target := by
  let c := chartAt R s
  let U := c.target
  have hU : IsOpen U := c.open_target
  have hc : ContMDiffOn J₁ I₁ ∞ c.symm U := contMDiffOn_chart_symm
  let TU := (Bundle.TotalSpace.proj : TangentBundle J₁ R → R) ⁻¹' U
  have ho : IsOpen TU :=
    hU.preimage (FiberBundle.continuous_proj R (TangentSpace J₁ : R → Type))
  have hLift : ContMDiffOn (𝓘(ℝ, R)).tangent (𝓡 1).tangent ∞
      (tangentMap J₁ I₁ c.symm) TU := by
    have hw := hc.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
    apply hw.congr
    intro p hp
    exact (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn p.proj hp)
      ((hc.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  apply contDiffOn_clm_apply.mpr
  intro v x hx
  let V : (y : R) → TangentSpace J₁ y := fun _ => v
  let σ := fun y : R => (⟨y, V y⟩ : TangentBundle J₁ R)
  have hσ : ContMDiffAt J₁ (𝓘(ℝ, R)).tangent ∞ σ x := by
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact contDiffAt_const
  have hx' : σ x ∈ TU := hx
  have ht := (hLift.contMDiffAt (ho.mem_nhds hx')).comp x hσ
  exact (hb.contMDiffAt.comp x ht).contDiffAt.contDiffWithinAt

-- The pullback of the circle row agrees on a neighbourhood with the
-- ordinary pullback of its chart coefficient. No global angle is chosen.
private theorem circle_pullback (β : LongitudeForm)
    (hb : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle I₁ Circle => β z.proj z.2))
    (g : E → Circle) (U : Set E) (ho : IsOpen U)
    (hg : ContMDiffOn J I₁ ∞ g U) (y : E) (hy : y ∈ U) :
    let B := fun z : E => (β (g z)).comp
      ((mfderiv J I₁ g z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    DifferentiableAt ℝ B y ∧ ∀ u v, fderiv ℝ B y u v = fderiv ℝ B y v u := by
  intro B
  let c := chartAt R (g y)
  let f := c ∘ g
  let C := coordinateRow β (g y)
  have hc : ContMDiffOn I₁ J₁ ∞ c c.source := contMDiffOn_chart
  have hi : ContMDiffOn J₁ I₁ ∞ c.symm c.target := contMDiffOn_chart_symm
  have hys : g y ∈ c.source := mem_chart_source R (g y)
  have hgs (z : E) (hz : z ∈ U) := hg.contMDiffAt (ho.mem_nhds hz)
  have hfs (z : E) (hz : z ∈ U) (hs : g z ∈ c.source) :
      ContDiffAt ℝ ∞ f z :=
    ((hc.contMDiffAt (c.open_source.mem_nhds hs)).comp z (hgs z hz)).contDiffAt
  have hC : DifferentiableAt ℝ C (f y) :=
    ((coordinate_smooth β hb (g y)).contDiffAt
      (c.open_target.mem_nhds (c.map_source hys))).differentiableAt (by simp)
  have he : B =ᶠ[𝓝 y] fun z => (C (f z)).comp (fderiv ℝ f z) := by
    filter_upwards [ho.mem_nhds hy, (hgs y hy).continuousAt.eventually
      (c.open_source.eventually_mem hys)] with z hz hs
    have hloc : c.symm ∘ f =ᶠ[𝓝 z] g := by
      filter_upwards [(hgs z hz).continuousAt.eventually
        (c.open_source.eventually_mem hs)] with w hw
      exact c.left_inv hw
    have hd := hloc.mfderiv_eq (I := J) (I' := I₁)
    have h₁ := (hi.contMDiffAt (c.open_target.mem_nhds
      (show f z ∈ c.target from c.map_source hs))).mdifferentiableAt (by simp)
    have h₂ := (hfs z hz hs).contMDiffAt.mdifferentiableAt (by simp)
    apply ContinuousLinearMap.ext
    intro v
    have hchain := mfderiv_comp_apply z h₁ h₂ ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    rw [mfderiv_eq_fderiv] at hchain
    symm
    change β ((c.symm ∘ f) z)
      (mfderiv J₁ I₁ c.symm (f z) (fderiv ℝ f z v)) = β (g z) (mfderiv J I₁ g z v)
    rw [hd] at hchain
    change mfderiv J I₁ g z v = mfderiv J₁ I₁ c.symm (f z) (fderiv ℝ f z v) at hchain
    rw [hloc.self_of_nhds]
    exact congrArg (β (g z)) hchain.symm
  obtain ⟨hD, hsym⟩ := line_pullback C f y hC (hfs y hy hys)
  refine ⟨hD.congr_of_eventuallyEq he, ?_⟩
  rw [he.fderiv_eq]
  exact hsym

section Surface
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold

-- Take the inverse branch furnished by the original positive end atlas.
private theorem end_branch (e : Bool) (p : P) (a : Completion.Surface d)
    (y : E) (hy : y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source)
    (hp : CompletionOrientedNormalFrame.surfaceChart d a y = endSurface d e p) :
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    ∃ (U : Set E) (q : E → P), IsOpen U ∧ y ∈ U ∧ U ⊆ χ.source ∧
      ContMDiffOn J IE ∞ q U ∧ EqOn (endSurface d e ∘ q) χ U := by
  intro χ
  have hd : IsLocalDiffeomorphAt IE IS ∞ (endSurface d e) p := by
    cases e with
    | false => exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).inner_end p
    | true => exact (CompletionSourceSmoothAtlas.surfaceSmoothAtlasData d).outer_end p
  let V := hd.localInverse.source
  let U := χ.source ∩ χ ⁻¹' V
  have hχ : ContMDiffOn J IS ∞ χ χ.source :=
    (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.1
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hs := χ.open_source.mem_nhds hz.1
    exact inter_mem hs ((hχ.contMDiffAt hs).continuousAt.preimage_mem_nhds
      (hd.localInverse_open_source.mem_nhds hz.2))
  have hm : χ y ∈ V := by
    change χ y = endSurface d e p at hp
    rw [hp]
    exact hd.localInverse_mem_source
  refine ⟨U, hd.localInverse ∘ χ, ho, ⟨hy, hm⟩, inter_subset_left, ?_, ?_⟩
  · exact hd.contMDiffOn_localInverse.comp (hχ.mono inter_subset_left) (fun _ hz => hz.2)
  · exact fun _ hz => hd.localInverse_right_inv hz.2

-- Compute the surface form in the end branch before taking any second
-- derivatives. Its dependence on the time component drops out.
private theorem branch_row
    (b : ∀ s : Completion.Surface d, TangentSpace IS s →L[ℝ] ℝ)
    (e : Bool) (β : LongitudeForm)
    (h : ∀ (p : P) (v : TangentSpace IE p),
      b (endSurface d e p) (mfderiv IE IS (endSurface d e) p v) = β p.1 v.1)
    (χ : E → Completion.Surface d) (q : E → P) (U : Set E)
    (ho : IsOpen U) (hq : ContMDiffOn J IE ∞ q U)
    (he : EqOn (endSurface d e ∘ q) χ U) (z : E) (hz : z ∈ U)
    (v : TangentSpace J z) :
    let g := Prod.fst ∘ q
    b (χ z) (mfderiv J IS χ z v) = β (g z) (mfderiv J I₁ g z v) := by
  intro g
  have heq : endSurface d e ∘ q =ᶠ[𝓝 z] χ := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact he hw
  have hd := heq.mfderiv_eq (I := J) (I' := IS)
  have hq' := (hq.contMDiffAt (ho.mem_nhds hz)).mdifferentiableAt (by simp)
  have ht := (endSurface_smooth d e (q z)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IE I₁ (Prod.fst : P → Circle) (q z) :=
    mdifferentiableAt_fst
  have hval := h (q z) (mfderiv J IE q z v)
  change b ((endSurface d e ∘ q) z)
    (mfderiv IE IS (endSurface d e) (q z) (mfderiv J IE q z v)) =
      β (g z) (mfderiv J IE q z v).1 at hval
  rw [← mfderiv_comp_apply z ht hq' v, hd, heq.self_of_nhds] at hval
  change b (χ z) (mfderiv J IS χ z v) = β (g z) (mfderiv J I₁ (Prod.fst ∘ q) z v)
  rw [mfderiv_comp_apply z hf hq' v, mfderiv_fst]
  exact hval

end Surface

/-- The ambient baseline has symmetric chart derivative at every point of
either positive end. This also gives differentiability for subsequent
subtraction of a multiple of a local normal connection. -/
theorem the_completed_baseline_has_zero_chart_curl_on_both_open_ends :
∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    ∀ a : Completion.Surface d,
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let L := Completion.surfaceMap d ∘ χ
    let B := fun z : Model 2 => (b₀ (L z)).comp
      ((mfderiv 𝓘(ℝ, Model 2) IA L z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    ∀ (y : Model 2), y ∈ χ.source → ∀ e (p : Circle × Completion.PositiveTime),
      χ y = endSurface d e p →
      DifferentiableAt ℝ B y ∧
      (∀ u v : Model 2, fderiv ℝ B y u v = fderiv ℝ B y v u) ∧
      normalCurvatureRead B y = 0 := by
  intro K d β ρ Fs G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ hρ hβ hFs hb₀ hend a χ L B y hy e p hp
  let b := fun s : Completion.Surface d =>
    (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
  have h := the_ambient_baseline_restricts_to_its_actual_surface_longitudes
    d β ρ Fs b₀ hρ hβ hFs hb₀ hend
  have ht : ∀ (r : P) (v : TangentSpace IE r),
      b (endSurface d e r) (mfderiv IE IS (endSurface d e) r v) = β e r.1 v.1 :=
    h.2.2.1 e
  obtain ⟨U, q, ho, hyU, hu, hq, he⟩ := end_branch d e p a y hy hp
  let g := Prod.fst ∘ q
  have hg : ContMDiffOn J I₁ ∞ g U := contMDiff_fst.comp_contMDiffOn hq
  let C := fun z : E => (β e (g z)).comp
    ((mfderiv J I₁ g z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
  have hBC : B =ᶠ[𝓝 y] C := by
    filter_upwards [ho.mem_nhds hyU] with z hz
    apply ContinuousLinearMap.ext
    intro v
    let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v
    have hχ := ((CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.1.contMDiffAt
      (χ.open_source.mem_nhds (hu hz))).mdifferentiableAt (by simp)
    have hS := (G.surfaceEmbedding.contMDiff (χ z)).mdifferentiableAt (by simp)
    change b₀ (L z) (mfderiv J IA (Completion.surfaceMap d ∘ χ) z w) =
      β e (g z) (mfderiv J I₁ g z w)
    rw [mfderiv_comp_apply z hS hχ w]
    exact branch_row d b e (β e) ht χ q U ho hq he z hz w
  obtain ⟨hD, hsym⟩ := circle_pullback (β e) (hβ e) g U ho hg y hyU
  have hsymB : ∀ u v, fderiv ℝ B y u v = fderiv ℝ B y v u := by
    rw [hBC.fderiv_eq]
    exact hsym
  refine ⟨hD.congr_of_eventuallyEq hBC, hsymB, ?_⟩
  unfold normalCurvatureRead
  exact sub_eq_zero.mpr (hsymB _ _)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    ∀ a : Completion.Surface d,
    let χ := CompletionOrientedNormalFrame.surfaceChart d a
    let L := Completion.surfaceMap d ∘ χ
    let B := fun z : Model 2 => (b₀ (L z)).comp
      ((mfderiv 𝓘(ℝ, Model 2) IA L z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    ∀ (y : Model 2), y ∈ χ.source → ∀ e (p : Circle × Completion.PositiveTime),
      χ y = endSurface d e p →
      DifferentiableAt ℝ B y ∧
      (∀ u v : Model 2, fderiv ℝ B y u v = fderiv ℝ B y v u) ∧
      normalCurvatureRead B y = 0 := the_completed_baseline_has_zero_chart_curl_on_both_open_ends

end KnotHolonomy.ProofExecution20261113.OriginalTheCompletedBaselineHasZeroChartCurlOnBothOpenEnds
