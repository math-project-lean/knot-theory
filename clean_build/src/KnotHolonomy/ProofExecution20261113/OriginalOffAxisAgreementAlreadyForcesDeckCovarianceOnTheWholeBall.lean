import KnotHolonomy.ProofExecution20261113.OriginalTheSameAxisBallProvidesAPhysicalPrimitiveAtTheAmbientCenter

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
  (original_off_axis_source_eq)

namespace KnotHolonomy.ProofExecution20261113.OriginalOffAxisAgreementAlreadyForcesDeckCovarianceOnTheWholeBall

universe u

private theorem dense_normal_nonzero :
    Dense {x : Model 4 | ASDGeometry.normalProjection x ≠ 0} := by
  let L := ASDGeometry.normalProjection.toLinearMap
  let A := L.ker
  change Dense (A : Set (Model 4))ᶜ
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have htop := A.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h)
  let e : Model 4 := EuclideanSpace.single (2 : Fin 4) (1 : ℝ)
  have he : e ∈ A := by
    rw [htop]
    exact Submodule.mem_top
  have hz : ASDGeometry.normalProjection e = 0 := (show L e = 0 from LinearMap.mem_ker.mp he)
  have h₀ := congrArg (fun z : Model 2 => z 0) hz
  simp [e, ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left] at h₀

private theorem extend_on_window
    (W : Set (Model 4)) (hW : IsOpen W)
    (a : Model 4 → Model 4 →L[ℝ] ℝ) (ha : ContinuousOn a W)
    (R : Model 4 ≃ₗᵢ[ℝ] Model 4) (hR : MapsTo R W W)
    (hOff : ∀ x ∈ W, ASDGeometry.normalProjection x ≠ 0 →
      ∀ v : Model 4, a (R x) (R v) = a x v) :
    ∀ x ∈ W, ∀ v : Model 4, a (R x) (R v) = a x v := by
  intro x hx v
  have hL : ContinuousAt (fun y => a (R y) (R v)) x :=
    ((ha.continuousAt (hW.mem_nhds (hR hx))).comp R.continuous.continuousAt).clm_apply
      continuousAt_const
  have hF : ContinuousAt (fun y => a y v) x :=
    (ha.continuousAt (hW.mem_nhds hx)).clm_apply continuousAt_const
  by_contra h
  have hNe : {y | a (R y) (R v) ≠ a y v} ∈ 𝓝 x :=
    (hL.ne_iff_eventually_ne hF).mp h
  obtain ⟨y, hyN, hyW, hyNe⟩ :=
    dense_normal_nonzero.inter_nhds_nonempty (inter_mem (hW.mem_nhds hx) hNe)
  exact hyNe (hOff y hyW hyN v)

/-- Both ambient derivatives are read in the fixed four-dimensional model.
The base points will be identified separately before evaluating the covector. -/
private theorem same_ambient_derivative
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (R : Model 4 ≃ₗᵢ[ℝ] Model 4) (x : Model 4)
    (hx : R x ∈ ASDGeometry.uniformizingSource G ν C)
    (hn : ASDGeometry.normalProjection (R x) ≠ 0)
    (heq : (ASDGeometry.uniformizingMap G ν C ∘ R) =ᶠ[𝓝 x]
      ASDGeometry.uniformizingMap G ν C) (v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    @Eq (Model 4)
      (ASDGeometry.uniformizingDerivative G ν C (R x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (R x)).symm (R v)))
      (ASDGeometry.uniformizingDerivative G ν C x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let F := ASDGeometry.uniformizingMap G ν C
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  let t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hF : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) F (L x) :=
    (ASDGeometry.uniformizingMap_contMDiffAt G ν C hx hn).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) L x :=
    L.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  have hc := DFunLike.congr_fun (mfderiv_comp x hF hL) t
  have hd : @Eq (Model 4)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (F ∘ L) x t)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) F (L x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)).symm (L v))) := by
    refine hc.trans ?_
    change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) F (L x)
      (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) L x t) = _
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun A : Model 4 →L[ℝ] Model 4 =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) F (L x)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (L x)).symm (A v))) L.hasFDerivAt.fderiv
  have hg := heq.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  exact hd.symm.trans (DFunLike.congr_fun hg t)

theorem off_axis_agreement_already_forces_deck_covariance_on_the_whole_ball :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ : D → P := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    let deck := ASDAdjoint.deckCoordinates ν
    let E := Model 4
    let x₀ := C.chart.symm (Completion.surfaceMap disk s)
    ∀ r₁ : ℝ, 0 < r₁ →
    let W := Metric.ball x₀ r₁
    ∀ a : E → E →L[ℝ] ℝ, W ⊆ U → ContinuousOn a W →
    (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v)) →
    ∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hν α s C U D φ j deck E x₀ r₁ _hr₁ W a hWU ha hRead k
  let C₀ := S.atlas.charts s
  have hCenter :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
      S s
  obtain ⟨T, _, _, hT, hFixed, _⟩ :=
    OriginalAxisBallScalarOneFormsHaveTheirActualLocalPrimitive.the_same_original_axis_ball_scalar_one_forms_have_their_actual_local_primitive.{u}
      S hν s x₀ hCenter.1 hCenter.2.1
  let R := T k
  have hR (y : E) : R y = deck k y := hT k y
  have hMaps : MapsTo R W W := by
    intro x hx
    have hd : dist (R x) x₀ = dist x x₀ := by
      simpa only [hFixed k] using (T k).isometry.dist_eq x x₀
    change dist (R x) x₀ < r₁
    rw [hd]
    exact hx
  have hOff : D = U ∩ {y | ASDGeometry.normalProjection y ≠ 0} :=
    original_off_axis_source_eq ν C
  have hBase (x : E) (hx : x ∈ U) :
      ASDGeometry.uniformizingMap G ν C (R x) = ASDGeometry.uniformizingMap G ν C x := by
    rw [hR]
    exact C₀.deck_base k x hx
  let read : P → E → ℝ := fun q t =>
    α q (ASDGeometry.inclusionDerivativeInverse G q t)
  have hCov (x : E) (hx : x ∈ W) (hn : ASDGeometry.normalProjection x ≠ 0)
      (v : E) : a (R x) (R v) = a x v := by
    have hxU := hWU hx
    have hxD : x ∈ D := by
      rw [hOff]
      exact ⟨hxU, hn⟩
    have hwU : R x ∈ U := by
      rw [hR]
      exact C₀.deck_source k x hxU
    have hwD : R x ∈ D := by
      refine ⟨hwU, ?_⟩
      rw [hBase x hxU]
      exact hxD.2
    have hwN : ASDGeometry.normalProjection (R x) ≠ 0 :=
      (show R x ∈ U ∩ {y | ASDGeometry.normalProjection y ≠ 0} from hOff ▸ hwD).2
    let z : D := ⟨x, hxD⟩
    let w : D := ⟨R x, hwD⟩
    have hp : φ w = φ z := Subtype.ext (hBase x hxU)
    have heq : (ASDGeometry.uniformizingMap G ν C ∘ R) =ᶠ[𝓝 x]
        ASDGeometry.uniformizingMap G ν C := by
      filter_upwards [C₀.uniformizing_open.mem_nhds hxU] with y hy
      exact hBase y hy
    have hd := same_ambient_derivative G ν C R x hwU hwN heq v
    exact (hRead w (hMaps hx) (R v)).trans
      ((congrArg₂ read hp hd).trans (hRead z hx v).symm)
  intro x hx v
  rw [← hR x, ← hR v]
  exact extend_on_window W Metric.isOpen_ball a ha R hMaps hCov x hx v

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < ν →
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ) (s : Completion.Surface disk),
    let C := (S.atlas.charts s).chart
    let U := ASDGeometry.uniformizingSource G ν C
    let D := ASDAdjoint.OffAxisSource (G := G) ν C
    let φ : D → P := ASDAdjoint.coverPoint ν C
    let j := ASDAdjoint.coverTangent ν C
    let deck := ASDAdjoint.deckCoordinates ν
    let E := Model 4
    let x₀ := C.chart.symm (Completion.surfaceMap disk s)
    ∀ r₁ : ℝ, 0 < r₁ →
    let W := Metric.ball x₀ r₁
    ∀ a : E → E →L[ℝ] ℝ, W ⊆ U → ContinuousOn a W →
    (∀ z : D, z.val ∈ W → ∀ v : E, a z.val v = α (φ z) (j z v)) →
    ∀ (k : ℤ) (x : E), x ∈ W → ∀ v : E, a (deck k x) (deck k v) = a x v := off_axis_agreement_already_forces_deck_covariance_on_the_whole_ball.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOffAxisAgreementAlreadyForcesDeckCovarianceOnTheWholeBall
