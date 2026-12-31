import KnotHolonomy.ProofExecution20261113.OriginalBasePullbackReadsTheActualAmbientCartanDifference
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalBasePullbackReadsTheActualAmbientCartanDifference
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAmbientPlateauReadsTheBaseFormInEveryAdaptedChart

-- The codomain of mfderiv depends on the value of the map. Transport
-- the whole evaluation, including the foot point, before composing.
private theorem evaluate_germ
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (b : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    {P Q : M → M} {y : M} (he : P =ᶠ[𝓝 y] Q)
    (v : TangentSpace (𝓡 4) y) :
    b (P y) (mfderiv (𝓡 4) (𝓡 4) P y v) =
      b (Q y) (mfderiv (𝓡 4) (𝓡 4) Q y v) := by
  have hpoint := he.self_of_nhds
  have hcast (p q : M) (hp : p = q) (u : TangentSpace (𝓡 4) q) :
      b p (tangentSpaceCast (𝓡 4) q p u) = b q u := by
    subst p
    rfl
  rw [he.mfderiv_eq, ContinuousLinearMap.comp_apply]
  exact hcast _ _ hpoint _

private theorem evaluate_composite
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (b₀ : ∀ y : M, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
    (P : M → M) (L : Model 2 → M) (φ : M → Model 2)
    (y : M) (he : P =ᶠ[𝓝 y] L ∘ φ)
    (hL : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (φ y))
    (hφ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ y) :
    let a := fun y : Model 2 => (b₀ (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    ∀ v : TangentSpace (𝓡 4) y,
      b₀ (P y) (mfderiv (𝓡 4) (𝓡 4) P y v) =
        a (φ y) (mvfderiv (𝓡 4) φ y v) := by
  intro a v
  have hcomp := mfderiv_comp y (hL.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))
  have hv :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm (mvfderiv (𝓡 4) φ y v) =
        mfderiv (𝓡 4) 𝓘(ℝ, Model 2) φ y v := by
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm_apply_apply _
  rw [evaluate_germ b₀ he v, hcomp, ContinuousLinearMap.comp_apply]
  change _ = b₀ (L (φ y)) (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L (φ y)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ y)).symm (mvfderiv (𝓡 4) φ y v)))
  rw [hv]
  rfl

-- The inverse is used solely on the actual target. In particular no
-- differentiability of the chart extensions outside their domains enters.
private theorem target_factorization
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : AdaptedNormalChart G) (W : Set (Model 2))
      (L : Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d),
    IsOpen W →
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    (∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z)) →
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    ∀ y ∈ C.chart.target,
      φ y ∈ W ∧ P y = L (φ y) ∧
      (P =ᶠ[𝓝 y] L ∘ φ) ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ y ∧
      ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (φ y) ∧
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ P y := by
  intro C W L P hW hL hbase hP φ y hy
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let baseMap : Model 4 →L[ℝ] Model 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have hφ : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ y :=
    baseMap.contDiff.contMDiff.contMDiffAt.comp y
      (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hy))
  have hw : φ y ∈ W := hbase _ (C.chart.map_target hy)
  have hLy : ContMDiffAt 𝓘(ℝ, Model 2) (𝓡 4) ∞ L (φ y) :=
    hL.contMDiffAt (hW.mem_nhds hw)
  have he : P =ᶠ[𝓝 y] L ∘ φ := by
    filter_upwards [C.chart.open_target.mem_nhds hy] with x hx
    have h := hP _ (C.chart.map_target hx)
    rw [C.chart.right_inv hx] at h
    exact h
  exact ⟨hw, he.self_of_nhds, he, hφ, hLy, (hLy.comp y hφ).congr_of_eventuallyEq he⟩

private theorem plateau_on_target
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : AdaptedNormalChart G) (W : Set (Model 2))
      (L : Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    IsOpen W →
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    (∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z)) →
    IsOpen V →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    let a := fun y : Model 2 => (b₀ (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    ContDiffOn ℝ ∞ a W →
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    ∀ y ∈ C.chart.target ∩ V,
      φ y ∈ W ∧ P y = L (φ y) ∧
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ P y ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ y ∧
      ContDiffAt ℝ ∞ a (φ y) ∧
      ∀ v : TangentSpace (𝓡 4) y,
        α y v = a (φ y) (mvfderiv (𝓡 4) φ y v) := by
  intro C W L P V b₀ α hW hL hbase hP _hV hα a ha φ y hy
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hw, hp, he, hφ, hLy, hPy⟩ :=
    target_factorization G C W L P hW hL hbase hP y hy.1
  have ha' : ContDiffAt ℝ ∞ a (φ y) := ha.contDiffAt (hW.mem_nhds hw)
  refine ⟨hw, hp, hPy, hφ, ha', ?_⟩
  intro v
  rw [hα y (subset_closure hy.2), ContinuousLinearMap.comp_apply]
  exact evaluate_composite b₀ P L φ y he hLy hφ v

private theorem inclusion_normal_vector
    {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    let q := ASDGeometry.normalChartPoint G C z hz hn
    mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
      (ASDGeometry.normalChartVector G C z hz hn u) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) := by
  intro q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let uA : TangentSpace (𝓡 4) q.val :=
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
  let inc : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have hd : (mfderiv (𝓡 4) (𝓡 4) inc q : Model 4 →L[ℝ] Model 4) =
      ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G q
  have hi : (ASDGeometry.inclusionDerivativeInverse G q uA : Model 4) = uA :=
    original_complement_inclusion_inverse_is_identity G q uA
  change (mfderiv (𝓡 4) (𝓡 4) inc q : Model 4 →L[ℝ] Model 4)
    (ASDGeometry.inclusionDerivativeInverse G q uA) = uA
  rw [hd]
  exact hi

private theorem chart_readings
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : AdaptedNormalChart G) (W : Set (Model 2))
      (V : Set (Completion.Ambient d))
      (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ)
      (a : Model 2 → Model 2 →L[ℝ] ℝ),
    IsOpen W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    ContDiffOn ℝ ∞ a W →
    IsOpen V →
    (∀ y ∈ C.chart.target ∩ V, ∀ v : TangentSpace (𝓡 4) y,
      let φ := fun x => baseCoordinates (C.chart.symm x)
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) →
    ∀ (z : Model 4) (hz : z ∈ C.chart.source), C.chart z ∈ V →
    let p := C.chart z
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let D := fun u : Model 4 =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    let X := fun u : Model 4 => FiberBundle.extend (Model 4) (D u)
    let K₀ := normalCurvatureRead a (baseCoordinates z)
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u, mvfderiv (𝓡 4) φ p (D u) = baseCoordinates u ∧
      α p (D u) = a (baseCoordinates z) (baseCoordinates u)) ∧
    (∀ (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4),
      let q := normalChartPoint G C z hz hn
      let w := normalChartVector G C z hz hn u
      let v := mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q w
      v = D u ∧ α q.val v = a (baseCoordinates z) (baseCoordinates u)) ∧
    (∀ u, α p (D (ASDGeometry.normalInclusion u)) = 0) ∧
    ∀ u v : Model 4,
      mvfderiv (𝓡 4) (fun y => α y (X v y)) p (X u p) -
        mvfderiv (𝓡 4) (fun y => α y (X u y)) p (X v p) -
        α p (_root_.VectorField.mlieBracket (𝓡 4) (X u) (X v) p) =
        K₀ * (u 0 * v 1 - u 1 * v 0) := by
  intro C W V α a hW hbase ha hV hread z hz hv p φ D X K₀
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hnear : C.chart.target ∩ V ∈ 𝓝 p :=
    (C.chart.open_target.inter hV).mem_nhds ⟨C.chart.map_source hz, hv⟩
  have hloc : ∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v) := by
    filter_upwards [hnear] with y hy
    exact hread y hy
  have has : ContDiffAt ℝ ∞ a (baseCoordinates z) :=
    ha.contDiffAt (hW.mem_nhds (hbase z hz))
  have hpair := base_pullback_reads_the_actual_ambient_cartan_difference
    G C z hz α a has hloc
  refine ⟨has, hloc, ?_, ?_, ?_, ?_⟩
  · intro u
    exact ⟨(hpair u u).1, (hpair u u).2.1⟩
  · intro hn u q w v
    have hpush : v = D u := inclusion_normal_vector G C z hz hn u
    refine ⟨hpush, ?_⟩
    rw [hpush]
    exact (hpair u u).2.1
  · intro u
    have hzero : baseCoordinates (ASDGeometry.normalInclusion u) = 0 := by
      simp [baseCoordinates, ASDGeometry.normalInclusion, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left]
    exact (hpair (ASDGeometry.normalInclusion u) 0).2.1.trans
      ((congrArg (a (baseCoordinates z)) hzero).trans (map_zero _))
  · intro u v
    exact (hpair u v).2.2

-- Work inside a closed coordinate ball so the same representative can
-- subsequently be differentiated at every point of a smaller window.
private theorem source_window
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : AdaptedNormalChart G) (V : Set (Completion.Ambient d)),
    IsOpen V →
    ∀ z ∈ C.chart.source, C.chart z ∈ V →
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.closedBall z r,
      x ∈ C.chart.source ∧ C.chart x ∈ V := by
  intro C V hV z hz hv
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hC : ContinuousAt C.chart z := C.chart.continuousAt hz
  have hnear : C.chart.source ∩ C.chart ⁻¹' V ∈ 𝓝 z :=
    inter_mem (C.chart.open_source.mem_nhds hz) (hC (hV.mem_nhds hv))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro x hx
  exact hsub (Metric.closedBall_subset_ball (half_lt_self hr) hx)

/-- The actual retracted form has one base representation on the full
open overlap, including the axis. Its Cartan coefficient is read using
the original chart derivative, independently of any branched cover. -/
theorem theAmbientPlateauReadsTheBaseFormInEveryAdaptedChart :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : AdaptedNormalChart G) (W : Set (Model 2))
      (L : Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    IsOpen W →
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    (∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z)) →
    IsOpen V →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    let a := fun y : Model 2 => (b₀ (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    ContDiffOn ℝ ∞ a W →
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let T := C.chart.target ∩ V
    IsOpen T ∧
    (∀ y ∈ T,
      φ y ∈ W ∧ P y = L (φ y) ∧
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ P y ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ y ∧
      ContDiffAt ℝ ∞ a (φ y) ∧
      ∀ v : TangentSpace (𝓡 4) y,
        α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    ∀ (z : Model 4) (hz : z ∈ C.chart.source), C.chart z ∈ V →
    (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.closedBall z r,
      x ∈ C.chart.source ∧ C.chart x ∈ T ∧
      baseCoordinates x ∈ W ∧ P (C.chart x) = L (baseCoordinates x) ∧
      ContDiffAt ℝ ∞ a (baseCoordinates x) ∧
      ∀ u : Model 4,
        α (C.chart x) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) =
          a (baseCoordinates x) (baseCoordinates u)) ∧
    let p := C.chart z
    let D := fun u : Model 4 =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    let X := fun u : Model 4 => FiberBundle.extend (Model 4) (D u)
    let K₀ := normalCurvatureRead a (baseCoordinates z)
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u, mvfderiv (𝓡 4) φ p (D u) = baseCoordinates u ∧
      α p (D u) = a (baseCoordinates z) (baseCoordinates u)) ∧
    (∀ (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4),
      let q := normalChartPoint G C z hz hn
      let w := normalChartVector G C z hz hn u
      let v := mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q w
      v = D u ∧ α q.val v = a (baseCoordinates z) (baseCoordinates u)) ∧
    (∀ u, α p (D (ASDGeometry.normalInclusion u)) = 0) ∧
    ∀ u v : Model 4,
      mvfderiv (𝓡 4) (fun y => α y (X v y)) p (X u p) -
        mvfderiv (𝓡 4) (fun y => α y (X u y)) p (X v p) -
        α p (_root_.VectorField.mlieBracket (𝓡 4) (X u) (X v) p) =
        K₀ * (u 0 * v 1 - u 1 * v 0) := by
  intro K d G C W L P V b₀ α hW hL hbase hP hV hα a ha φ T
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have ht := plateau_on_target G C W L P V b₀ α hW hL hbase hP hV hα ha
  have hread := chart_readings G C W V α a hW hbase ha hV
    (fun y hy => (ht y hy).2.2.2.2.2)
  refine ⟨C.chart.open_target.inter hV, ht, ?_⟩
  intro z hz hv
  refine ⟨?_, hread z hz hv⟩
  obtain ⟨r, hr, hwin⟩ := source_window G C V hV z hz hv
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨hsrc, hinside⟩ := hwin x hx
  have h := hread x hsrc hinside
  refine ⟨hsrc, ⟨C.chart.map_source hsrc, hinside⟩, hbase x hsrc, hP x hsrc, h.1, ?_⟩
  intro u
  exact (h.2.2.1 u).2

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (C : AdaptedNormalChart G) (W : Set (Model 2))
      (L : Model 2 → Completion.Ambient d)
      (P : Completion.Ambient d → Completion.Ambient d)
      (V : Set (Completion.Ambient d))
      (b₀ α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    IsOpen W →
    ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 4) ∞ L W →
    (∀ z ∈ C.chart.source, baseCoordinates z ∈ W) →
    (∀ z ∈ C.chart.source, P (C.chart z) = L (baseCoordinates z)) →
    IsOpen V →
    (∀ y ∈ closure V, α y = (b₀ (P y)).comp (mfderiv (𝓡 4) (𝓡 4) P y)) →
    let a := fun y : Model 2 => (b₀ (L y)).comp
      ((mfderiv 𝓘(ℝ, Model 2) (𝓡 4) L y).comp
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    ContDiffOn ℝ ∞ a W →
    let φ := fun y : Completion.Ambient d => baseCoordinates (C.chart.symm y)
    let T := C.chart.target ∩ V
    IsOpen T ∧
    (∀ y ∈ T,
      φ y ∈ W ∧ P y = L (φ y) ∧
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ P y ∧
      ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 2) ∞ φ y ∧
      ContDiffAt ℝ ∞ a (φ y) ∧
      ∀ v : TangentSpace (𝓡 4) y,
        α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    ∀ (z : Model 4) (hz : z ∈ C.chart.source), C.chart z ∈ V →
    (∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.closedBall z r,
      x ∈ C.chart.source ∧ C.chart x ∈ T ∧
      baseCoordinates x ∈ W ∧ P (C.chart x) = L (baseCoordinates x) ∧
      ContDiffAt ℝ ∞ a (baseCoordinates x) ∧
      ∀ u : Model 4,
        α (C.chart x) (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)) =
          a (baseCoordinates x) (baseCoordinates u)) ∧
    let p := C.chart z
    let D := fun u : Model 4 =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    let X := fun u : Model 4 => FiberBundle.extend (Model 4) (D u)
    let K₀ := normalCurvatureRead a (baseCoordinates z)
    ContDiffAt ℝ ∞ a (baseCoordinates z) ∧
    (∀ᶠ y in 𝓝 p, ∀ v : TangentSpace (𝓡 4) y,
      α y v = a (φ y) (mvfderiv (𝓡 4) φ y v)) ∧
    (∀ u, mvfderiv (𝓡 4) φ p (D u) = baseCoordinates u ∧
      α p (D u) = a (baseCoordinates z) (baseCoordinates u)) ∧
    (∀ (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4),
      let q := normalChartPoint G C z hz hn
      let w := normalChartVector G C z hz hn u
      let v := mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q w
      v = D u ∧ α q.val v = a (baseCoordinates z) (baseCoordinates u)) ∧
    (∀ u, α p (D (ASDGeometry.normalInclusion u)) = 0) ∧
    ∀ u v : Model 4,
      mvfderiv (𝓡 4) (fun y => α y (X v y)) p (X u p) -
        mvfderiv (𝓡 4) (fun y => α y (X u y)) p (X v p) -
        α p (_root_.VectorField.mlieBracket (𝓡 4) (X u) (X v) p) =
        K₀ * (u 0 * v 1 - u 1 * v 0) := theAmbientPlateauReadsTheBaseFormInEveryAdaptedChart

end KnotHolonomy.ProofExecution20261113.OriginalTheAmbientPlateauReadsTheBaseFormInEveryAdaptedChart
