import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
import KnotHolonomy.ProofExecution20261113.ModelFourLieBracketDifferentiation
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open private b2898_baseCLM from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAngularReferenceHasItsActualRelativeCurvatureCorrection

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalBasePullbackReadsTheActualAmbientCartanDifference

universe u

private theorem mvfderiv_germ
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : M} {f g : M → F} (h : f =ᶠ[𝓝 p] g) :
    mvfderiv (𝓡 4) f p = mvfderiv (𝓡 4) g p := by
  unfold mvfderiv
  rw [h.mfderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  rfl

-- Smoothness of the two directional readings is needed before differentiating
-- their pairing with a. On an open C² neighborhood use the tangent map and
-- the second projection on the tangent bundle of the model plane.
private theorem directional_mdifferentiableAt
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (f : M → Model 2) (X : ∀ p : M, TangentSpace (𝓡 4) p) (q : M)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ f q)
    (hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) M)) q) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 2) (fun p => mvfderiv (𝓡 4) f p (X p)) q := by
  have hf₂ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) 2 f q := hf.of_le (by simp)
  obtain ⟨s, hs, hfs⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mp hf₂
  obtain ⟨U, hUs, hU, hq⟩ := mem_nhds_iff.mp hs
  have ht := (hfs.mono hUs).contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hU.uniqueMDiffOn
  have hv := (contMDiff_snd_tangentBundle_modelSpace (Model 2) 𝓘(ℝ, Model 2)
    (n := 1)).comp_contMDiffOn ht
  have he : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, Model 2) 1
      (fun z : TangentBundle (𝓡 4) M => mvfderiv (𝓡 4) f z.proj z.2)
      ((π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' U) := by
    apply hv.congr
    intro z hz
    change (mfderiv (𝓡 4) 𝓘(ℝ, Model 2) f z.proj) z.2 =
      (mfderivWithin (𝓡 4) 𝓘(ℝ, Model 2) f U z.proj) z.2
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]
  have hX₁ := (hX.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffWithinAt (s := U)
  exact ((he _ (show (⟨q, X q⟩ : TangentBundle (𝓡 4) M) ∈
    (π (Model 4) (TangentSpace (𝓡 4))) ⁻¹' U from hq)).comp q hX₁
    (fun _ hp => hp)).contMDiffAt (hU.mem_nhds hq) |>.mdifferentiableAt one_ne_zero


-- Use the model vector space of pairs. The two projection identities specify
-- both components of its differential in the same tangent identification.
private theorem mvfderiv_evaluate
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    {p : M} {c : M → Model 2 →L[ℝ] ℝ} {w : M → Model 2}
    (hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 2 →L[ℝ] ℝ) c p)
    (hw : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 2) w p)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun y => c y (w y)) p v =
      c p (mvfderiv (𝓡 4) w p v) + (mvfderiv (𝓡 4) c p v) (w p) := by
  let P := (Model 2 →L[ℝ] ℝ) × Model 2
  let f : M → P := fun y => (c y, w y)
  let fst : P →L[ℝ] (Model 2 →L[ℝ] ℝ) := ContinuousLinearMap.fst ..
  let snd : P →L[ℝ] Model 2 := ContinuousLinearMap.snd ..
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, P) f p := hc.prodMk_space hw
  have hfst : mvfderiv (𝓡 4) c p v = fst (mvfderiv (𝓡 4) f p v) := by
    change mvfderiv (𝓡 4) (fst ∘ f) p v = _
    rw [mvfderiv_comp_apply p fst.differentiableAt.mdifferentiableAt hf,
      mvfderiv_eq_fderiv, fst.fderiv]
    rfl
  have hsnd : mvfderiv (𝓡 4) w p v = snd (mvfderiv (𝓡 4) f p v) := by
    change mvfderiv (𝓡 4) (snd ∘ f) p v = _
    rw [mvfderiv_comp_apply p snd.differentiableAt.mdifferentiableAt hf,
      mvfderiv_eq_fderiv, snd.fderiv]
    rfl
  let ev : P → ℝ := fun u => fst u (snd u)
  have hev := (fst.hasFDerivAt (x := f p)).clm_apply snd.hasFDerivAt
  have hd : DifferentiableAt ℝ ev (f p) := hev.differentiableAt
  change mvfderiv (𝓡 4) (ev ∘ f) p v = _
  rw [hfst, hsnd, mvfderiv_comp_apply p hd.mdifferentiableAt hf, mvfderiv_eq_fderiv]
  unfold ev
  rw [hev.fderiv]
  rfl

-- The germ controls all vectors over each nearby point, in particular V y.
-- Differentiating this reading produces a derivative of dφ(V) as well as da.
private theorem derivative_row
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (p : M) (φ : M → Model 2)
    (b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (hφ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ p)
    (ha : DifferentiableAt ℝ a (φ p))
    (hloc : ∀ᶠ y in 𝓝 p, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w))
    (V : ∀ y : M, TangentSpace (𝓡 4) y)
    (hV : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) p)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (fun y => b y (V y)) p v =
      a (φ p) (mvfderiv (𝓡 4) (fun y => mvfderiv (𝓡 4) φ y (V y)) p v) +
      (fderiv ℝ a (φ p) (mvfderiv (𝓡 4) φ p v)) (mvfderiv (𝓡 4) φ p (V p)) := by
  let c := a ∘ φ
  let w := fun y => mvfderiv (𝓡 4) φ y (V y)
  have he : (fun y => b y (V y)) =ᶠ[𝓝 p] (fun y => c y (w y)) := by
    filter_upwards [hloc] with y hy
    exact hy (V y)
  have hdφ := hφ.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 2 →L[ℝ] ℝ) c p :=
    ha.mdifferentiableAt.comp p hdφ
  have hw : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 2) w p :=
    directional_mdifferentiableAt φ V p hφ hV
  have hchain : mvfderiv (𝓡 4) c p v = fderiv ℝ a (φ p) (mvfderiv (𝓡 4) φ p v) := by
    unfold c
    rw [mvfderiv_comp_apply p ha.mdifferentiableAt hdφ, mvfderiv_eq_fderiv]
    rfl
  rw [mvfderiv_germ he, mvfderiv_evaluate hc hw, hchain]
  rfl

-- The derivative of dφ(Y) in direction X minus the reversed derivative
-- equals dφ([X,Y]). Subtracting b([X,Y]) cancels these terms exactly.
private theorem pullback_cartan
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (p : M) (φ : M → Model 2)
    (b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (hφ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ p)
    (ha : DifferentiableAt ℝ a (φ p))
    (hloc : ∀ᶠ y in 𝓝 p, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w))
    (X Y : ∀ y : M, TangentSpace (𝓡 4) y)
    (hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M)) p)
    (hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) p) :
    mvfderiv (𝓡 4) (fun y => b y (Y y)) p (X p) -
      mvfderiv (𝓡 4) (fun y => b y (X y)) p (Y p) -
      b p (_root_.VectorField.mlieBracket (𝓡 4) X Y p) =
    localNormalCurvaturePair a (φ p)
      (mvfderiv (𝓡 4) φ p (X p)) (mvfderiv (𝓡 4) φ p (Y p)) := by
  have hXY := derivative_row p φ b a hφ ha hloc Y hY (X p)
  have hYX := derivative_row p φ b a hφ ha hloc X hX (Y p)
  have hcomm := ModelFourLieBracketDifferentiation.mvfderiv_apply_mlieBracket
    (F := Model 2) φ X Y p hφ hX hY
  have hbr := hloc.self_of_nhds (_root_.VectorField.mlieBracket (𝓡 4) X Y p)
  rw [hcomm, map_sub] at hbr
  unfold localNormalCurvaturePair
  rw [hXY, hYX, hbr]
  abel

-- Compute on the source, where the composite agrees locally with L.
-- Only the chart's own smoothness domains enter this computation.
private theorem project_chart
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (C : OpenPartialHomeomorph (Model 4) M)
    (z : Model 4) (hz : z ∈ C.source)
    (hC : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ C C.source)
    (hI : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ C.symm C.target)
    (L : Model 4 →L[ℝ] Model 2) :
    let φ := fun y => L (C.symm y)
    ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ (C z) ∧
    φ (C z) = L z ∧
    ∀ u : Model 4,
      mvfderiv (𝓡 4) φ (C z)
        (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)) = L u := by
  intro φ
  have hCz := hC.contMDiffAt (C.open_source.mem_nhds hz)
  have hIz := hI.contMDiffAt (C.open_target.mem_nhds (C.map_source hz))
  have hφ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ (C z) :=
    L.contDiff.contMDiff.contMDiffAt.comp (C z) hIz
  have he : φ ∘ C =ᶠ[𝓝 z] (fun y => L y) := by
    filter_upwards [C.open_source.mem_nhds hz] with y hy
    exact congrArg L (C.left_inv hy)
  refine ⟨hφ, he.self_of_nhds, ?_⟩
  intro u
  let u₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u
  have h := mvfderiv_comp_apply z (hφ.mdifferentiableAt (by simp))
    (hCz.mdifferentiableAt (by simp)) u₀
  rw [mvfderiv_germ he, mvfderiv_eq_fderiv, L.fderiv, ContinuousLinearMap.comp_apply] at h
  exact h.symm.trans (congrArg L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).apply_symm_apply u))

-- Evaluate the two extended fields only after the bracket calculation.
-- Neither extension has to be constant in the adapted chart.
private theorem extended_cartan
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (p : M) (φ : M → Model 2)
    (b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (hφ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ p)
    (ha : DifferentiableAt ℝ a (φ p))
    (hloc : ∀ᶠ y in 𝓝 p, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w))
    (uA vA : TangentSpace (𝓡 4) p) :
    let X := FiberBundle.extend (Model 4) uA
    let Y := FiberBundle.extend (Model 4) vA
    mvfderiv (𝓡 4) (fun y => b y (Y y)) p (X p) -
      mvfderiv (𝓡 4) (fun y => b y (X y)) p (Y p) -
      b p (_root_.VectorField.mlieBracket (𝓡 4) X Y p) =
    localNormalCurvaturePair a (φ p)
      (mvfderiv (𝓡 4) φ p uA) (mvfderiv (𝓡 4) φ p vA) := by
  intro X Y
  have hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M)) p :=
    FiberBundle.contMDiffAt_extend (𝓡 4) (Model 4) uA
  have hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) p :=
    FiberBundle.contMDiffAt_extend (𝓡 4) (Model 4) vA
  have hu : X p = uA := FiberBundle.extend_apply_self _ _
  have hv : Y p = vA := FiberBundle.extend_apply_self _ _
  calc
    _ = localNormalCurvaturePair a (φ p)
        (mvfderiv (𝓡 4) φ p (X p)) (mvfderiv (𝓡 4) φ p (Y p)) :=
      pullback_cartan p φ b a hφ ha hloc X Y hX hY
    _ = _ := by rw [hu, hv]

private theorem base_read (v : Model 4) :
    ASDGeometry.baseCoordinates v 0 = v 0 ∧ ASDGeometry.baseCoordinates v 1 = v 1 := by
  norm_num [ASDGeometry.baseCoordinates, EuclideanSpace.basisFun_apply, PiLp.single_apply]

private theorem ordered_base_pair
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    localNormalCurvaturePair a (ASDGeometry.baseCoordinates z)
      (ASDGeometry.baseCoordinates u) (ASDGeometry.baseCoordinates v) =
      normalCurvatureRead a (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0) := by
  have h := the_same_native_normal_curvature_coefficient_reads_the_ordered_horizontal_pair
    a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) (ASDGeometry.baseCoordinates v)
  rw [(base_read u).1, (base_read u).2, (base_read v).1, (base_read v).2, mul_comm] at h
  exact h

/-- In the original adapted chart, the ambient scalar differential and its
Cartan difference recover the two base readings with the given orientation. -/
theorem base_pullback_reads_the_actual_ambient_cartan_difference :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4),
    z ∈ C.chart.source →
    let p := C.chart z
    let φ := fun y : Completion.Ambient d => ASDGeometry.baseCoordinates (C.chart.symm y)
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (a : Model 2 → Model 2 →L[ℝ] ℝ),
    ContDiffAt ℝ ∞ a (ASDGeometry.baseCoordinates z) →
    (∀ᶠ y in 𝓝 p, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w)) →
    ∀ u v : Model 4,
    let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    let X := FiberBundle.extend (Model 4) uA
    let Y := FiberBundle.extend (Model 4) vA
    mvfderiv (𝓡 4) φ p uA = ASDGeometry.baseCoordinates u ∧
    b p uA = a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) ∧
    mvfderiv (𝓡 4) (fun y => b y (Y y)) p (X p) -
      mvfderiv (𝓡 4) (fun y => b y (X y)) p (Y p) -
      b p (_root_.VectorField.mlieBracket (𝓡 4) X Y p) =
      normalCurvatureRead a (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0) := by
  intro K d G C z hz p φ b a ha hloc u v uA vA X Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hchart :
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ p ∧
      φ p = ASDGeometry.baseCoordinates z ∧
      ∀ w : Model 4,
        mvfderiv (𝓡 4) φ p (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) = ASDGeometry.baseCoordinates w :=
    project_chart C.chart z hz C.smooth C.smooth_inverse b2898_baseCLM
  obtain ⟨hφ, hp, hd⟩ := hchart
  have hu : mvfderiv (𝓡 4) φ p uA = ASDGeometry.baseCoordinates u := hd u
  have hv : mvfderiv (𝓡 4) φ p vA = ASDGeometry.baseCoordinates v := hd v
  have hda : DifferentiableAt ℝ a (φ p) := by
    rw [hp]
    exact ha.differentiableAt (by simp)
  refine ⟨hu, ?_, ?_⟩
  · rw [hloc.self_of_nhds uA, hu, hp]
  · calc
      _ = localNormalCurvaturePair a (φ p)
          (mvfderiv (𝓡 4) φ p uA) (mvfderiv (𝓡 4) φ p vA) :=
        extended_cartan p φ b a hφ hda hloc uA vA
      _ = localNormalCurvaturePair a (ASDGeometry.baseCoordinates z)
          (ASDGeometry.baseCoordinates u) (ASDGeometry.baseCoordinates v) := by
        rw [hp, hu, hv]
      _ = _ := ordered_base_pair a z u v

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4),
    z ∈ C.chart.source →
    let p := C.chart z
    let φ := fun y : Completion.Ambient d => ASDGeometry.baseCoordinates (C.chart.symm y)
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (a : Model 2 → Model 2 →L[ℝ] ℝ),
    ContDiffAt ℝ ∞ a (ASDGeometry.baseCoordinates z) →
    (∀ᶠ y in 𝓝 p, ∀ w : TangentSpace (𝓡 4) y,
      b y w = a (φ y) (mvfderiv (𝓡 4) φ y w)) →
    ∀ u v : Model 4,
    let uA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    let vA := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    let X := FiberBundle.extend (Model 4) uA
    let Y := FiberBundle.extend (Model 4) vA
    mvfderiv (𝓡 4) φ p uA = ASDGeometry.baseCoordinates u ∧
    b p uA = a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u) ∧
    mvfderiv (𝓡 4) (fun y => b y (Y y)) p (X p) -
      mvfderiv (𝓡 4) (fun y => b y (X y)) p (Y p) -
      b p (_root_.VectorField.mlieBracket (𝓡 4) X Y p) =
      normalCurvatureRead a (ASDGeometry.baseCoordinates z) * (u 0 * v 1 - u 1 * v 0) := base_pullback_reads_the_actual_ambient_cartan_difference

end KnotHolonomy.ProofExecution20261113.OriginalBasePullbackReadsTheActualAmbientCartanDifference
