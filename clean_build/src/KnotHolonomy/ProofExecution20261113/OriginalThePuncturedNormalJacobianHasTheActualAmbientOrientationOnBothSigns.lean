import KnotHolonomy.ProofExecution20261113.OriginalTheSignedTangentVolumeTracksEveryOrientationIncludingSingularFrames
import KnotHolonomy.ProofExecution20261113.OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
open Set Filter Function Bundle Manifold Module MeasureTheory
open scoped Classical Topology ContDiff Manifold BigOperators Bundle Matrix MeasureTheory ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalTheSignedTangentVolumeTracksEveryOrientationIncludingSingularFrames
open OriginalTheAdaptedNormalChartIdentifiesThePuncturedSourceAndItsInverseDifferential
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns

universe u

variable {K : Representative} {d : ImmersedDisk K}

private theorem column_determinant (G : Completion.Geometry d)
    (τ : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (h : Bijective (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z)) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G (τ z) (w j)).ofLp i
    let L := (ASDGeometry.tangentCoordinates G (τ z)).toContinuousLinearMap.comp
      ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
    L.det = M.det ∧ M.det ≠ 0 := by
  intro E w M L
  have hm : LinearMap.toMatrix E E L.toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  have he : L.det = M.det := by
    rw [← hm, LinearMap.det_toMatrix]
  have hi : Injective L.toLinearMap :=
    (ASDGeometry.tangentCoordinates G (τ z)).injective.comp
      (h.1.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective)
  refine ⟨he, ?_⟩
  rw [← he]
  change LinearMap.det L.toLinearMap ≠ 0
  intro hz
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz) (LinearMap.ker_eq_bot.mpr hi)

private theorem ambient_columns (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
    (hs : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
    (q : ASDGeometry.Complement G) (hq : q = ASDGeometry.normalChartPoint G C z hs hn)
    (w : Fin 4 → TangentSpace (𝓡 4) q)
    (hw : ∀ i, HEq (w i) (ASDGeometry.normalChartVector G C z hs hn
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i))) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let a := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    ASDGeometry.orientationForm G q w = G.ambientOrientation.topForm (C.chart z) a := by
  intro E a
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  subst q
  let p := ASDGeometry.normalChartPoint G C z hs hn
  let ι : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  have he : (fun i => mfderiv (𝓡 4) (𝓡 4) ι p (w i)) = a := by
    funext i
    have hi : mfderiv (𝓡 4) (𝓡 4) ι p = ContinuousLinearMap.id ℝ (Model 4) :=
      original_complement_inclusion_derivative_is_identity G p
    rw [hi]
    have hv : w i = ASDGeometry.normalChartVector G C z hs hn (E i) :=
      eq_of_heq (hw i)
    rw [hv]
    exact original_complement_inclusion_inverse_is_identity G p (a i)
  change G.ambientOrientation.topForm (C.chart z)
    (fun i => mfderiv (𝓡 4) (𝓡 4) ι p (w i)) = _
  rw [he]

private theorem pullback_columns {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Model 4) X] [IsManifold (𝓡 4) ∞ X]
    (τ : Model 4 → X) (y : Model 4) (b : X)
    (ht : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ y)
    (hp : τ y ∈ (extChartAt (𝓡 4) b).source) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (E i))
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) y
    let A := LinearMap.toMatrix E E D.toLinearMap
    ∀ i, w i = ∑ k, A k i • chartFrame b (e (τ y)) k := by
  intro E w e D A i
  let F := e ∘ τ
  have hs : τ y ∈ (chartAt (Model 4) b).source := by
    simpa only [extChartAt_source] using hp
  have hF : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) F y :=
    (mdifferentiableAt_extChartAt (I := 𝓡 4) hs).comp y ht
  have hz : F y ∈ e.target := e.map_source hp
  have ha : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) e.symm (F y) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := b) _ hz).mdifferentiableAt
      ((isOpen_extChartAt_target b).mem_nhds hz)
  have he : e.symm ∘ F =ᶠ[𝓝 y] τ := by
    filter_upwards [ht.continuousAt.eventually ((chartAt (Model 4) b).open_source.mem_nhds hs)]
      with t h
    exact e.left_inv (by unfold e; rw [extChartAt_source]; exact h)
  have hc := he.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (e.symm ∘ F) y = _ at hc
  rw [mfderiv_comp y ha hF] at hc
  have hw := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (E i))) hc
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at hw
  let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm (F y)
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F y)).symm
  have hv := congrArg (fun v : Model 4 => L (c v)) (E.sum_repr (D (E i)))
  simp only [map_sum, map_smul] at hv
  have hw' : w i = L (c (D (E i))) := by
    simpa [w, L, c, D, F, tangentSpaceCast, NormedSpace.fromTangentSpace,
      tangentSpaceCastModel] using hw.symm
  rw [hw']
  simp only [A, LinearMap.toMatrix_apply]
  exact hv.symm



private theorem ordinary_chart (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (τ : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (ht : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ z)
    (b : ASDGeometry.Complement G)
    (hb : τ z ∈ (extChartAt (𝓡 4) b).source) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      (ASDGeometry.tangentCoordinates G (τ z) (w j)).ofLp i
    let J := ASDGeometry.volumeCoefficient G g (τ z) * M.det
    let e := extChartAt (𝓡 4) b
    let D := fderiv ℝ (e ∘ τ) z
    let x := e (τ z)
    let ρ := AdjointCoordinateDensity.density G g b x
    J ≠ 0 →
    D.det ≠ 0 ∧ 0 < ρ ∧
    |D.det| * ρ = |J| ∧
    ASDGeometry.orientationForm G (τ z) w =
      ASDGeometry.orientationForm G (e.symm x) (chartFrame b x) * D.det := by
  intro E w M J e D x ρ hn
  let B := LinearMap.toMatrix E E D.toLinearMap
  have hd : B.det = D.det := by
    unfold B
    rw [LinearMap.det_toMatrix]
  have hw : ∀ i, w i = ∑ k, B k i • chartFrame b x k :=
    pullback_columns τ z b ht hb
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchange⟩ :=
    the_signed_tangent_volume_tracks_every_orientation_including_singular_frames G g (τ z) w
  obtain ⟨_, _, ho, _, ha, hne⟩ := hchange (chartFrame b x) B hw
  obtain ⟨hB, _, hpos⟩ := hne hn
  have he : e.symm x = τ z := e.left_inv hb
  let H := Matrix.of (fun i j => g.tensor (τ z) (chartFrame b x i) (chartFrame b x j))
  have hh : ASDGeometry.chartMetricGram G g b x = H := by
    ext i j
    change g.tensor (e.symm x) (chartFrame b x i) (chartFrame b x j) =
      g.tensor (τ z) (chartFrame b x i) (chartFrame b x j)
    rw [he]
  have hr : ρ = Real.sqrt H.det := by
    unfold ρ AdjointCoordinateDensity.density
    rw [hh]
  rw [← hd, hr, he]
  exact ⟨hB, hpos, ha.symm, ho⟩

private theorem corrected_integrands (J o : ℝ) (hn : J ≠ 0)
    (hs : Real.sign J = Real.sign o)
    (hpos : 0 < J ↔ 0 < o) (hneg : J < 0 ↔ o < 0) :
    (0 < o → |J| = J) ∧
    (o < 0 → |J| = -J) ∧
    (∀ a c : ℝ, a * J = c →
      a * |J| = Real.sign o * c ∧
      |a| * |J| = |c| ∧
      (0 < o → a * |J| = c) ∧
      (o < 0 → a * |J| = -c)) ∧
    (∀ f : ℝ, (f / J) * |J| = Real.sign o * f) := by
  have hp (h : 0 < o) := abs_of_pos (hpos.mpr h)
  have hm (h : o < 0) := abs_of_neg (hneg.mpr h)
  have ha (a c : ℝ) (he : a * J = c) : a * |J| = Real.sign o * c := by
    rw [← hs, ← he]
    rcases hn.lt_or_gt with h | h
    · rw [abs_of_neg h, Real.sign_of_neg h, neg_one_mul, mul_neg]
    · rw [abs_of_pos h, Real.sign_of_pos h, one_mul]
  refine ⟨hp, hm, ?_, fun f => ha _ _ (div_mul_cancel₀ f hn)⟩
  intro a c he
  refine ⟨ha a c he, ?_, ?_, ?_⟩
  · rw [← abs_mul, he]
  · intro h
    rw [hp h, he]
  · intro h
    rw [hm h, mul_neg, he]

theorem the_punctured_normal_jacobian_has_the_actual_ambient_orientation_on_both_signs :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint G C z h.1 h.2 else q₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let a := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let O := fun z => G.ambientOrientation.topForm (C.chart z) (a z)
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates G (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient G S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    S.GeometryConditions →
    (∀ z ∈ W,
      let L := (ASDGeometry.tangentCoordinates G (τ z)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
      let H := Matrix.of (fun i j => S.metricData.metric.tensor (τ z) (w z i) (w z j))
      L.det = (M z).det ∧
      V z ≠ 0 ∧ (M z).det ≠ 0 ∧ J z ≠ 0 ∧ O z ≠ 0 ∧
      ASDGeometry.orientationForm G (τ z) (w z) = O z ∧
      O z = ASDGeometry.orientationForm G (τ z) (ASDGeometry.tangentFrame G (τ z)) *
        (M z).det ∧
      Real.sign (J z) = Real.sign (O z) ∧
      (0 < J z ↔ 0 < O z) ∧ (J z < 0 ↔ O z < 0) ∧
      0 < H.det ∧ |J z| = Real.sqrt H.det ∧
      J z = Real.sign (O z) * Real.sqrt H.det ∧
      Real.sign (O z) * J z = |J z| ∧
      Real.sign (O z) * |J z| = J z ∧
      (0 < O z → |J z| = J z) ∧
      (O z < 0 → |J z| = -J z) ∧
      (∀ r c : ℝ, r * J z = c →
        r * |J z| = Real.sign (O z) * c ∧
        |r| * |J z| = |c| ∧
        (0 < O z → r * |J z| = c) ∧
        (O z < 0 → r * |J z| = -c)) ∧
      (∀ f : ℝ, (f / J z) * |J z| = Real.sign (O z) * f) ∧
      ∀ b : ASDGeometry.Complement G,
        let e := extChartAt (𝓡 4) b
        let D := fderiv ℝ (e ∘ τ) z
        let x := e (τ z)
        let ρ := AdjointCoordinateDensity.density G S.metricData.metric b x
        τ z ∈ e.source →
        D.det ≠ 0 ∧ 0 < ρ ∧
        |D.det| * ρ = |J z| ∧
        O z = ASDGeometry.orientationForm G (e.symm x) (chartFrame b x) * D.det ∧
        Real.sign (O z) * (|D.det| * ρ) = J z ∧
        (∀ r c : ℝ, r * J z = c →
          r * (|D.det| * ρ) = Real.sign (O z) * c)) ∧
    (letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
     ∀ b : ASDGeometry.Complement G,
       let e := extChartAt (𝓡 4) b
       Measure.map e (S.measure.restrict e.source) =
         ((volume : Measure (Model 4)).restrict e.target).withDensity
           (fun x => ENNReal.ofReal (AdjointCoordinateDensity.density G S.metricData.metric b x))) := by
  intro K d ν omega S C q₀ G W τ E w a O M V J hg
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hw, _, hτ, _, _, _, _, _, _, _, hpoint, _, hvec, _, _, _⟩ :=
    the_adapted_normal_chart_identifies_the_punctured_source_and_its_inverse_differential G C q₀
  constructor
  · intro z hz L H
    obtain ⟨_, _, _, hbij, he⟩ := hvec z hz
    obtain ⟨hL, hd⟩ := column_determinant G τ z hbij
    have heq : ASDGeometry.orientationForm G (τ z) (w z) = O z :=
      ambient_columns G C z hz.1 hz.2 (τ z) (hpoint z hz) (w z) (fun i => he (E i))
    obtain ⟨_, hv, _, _, ho, _, hp, hm, hzero, _, hs, hl, hr, _, _, _, _, ha, hj, hdiv, _⟩ :=
      the_signed_tangent_volume_tracks_every_orientation_including_singular_frames
        G S.metricData.metric (τ z) (w z)
    have hn : J z ≠ 0 := mul_ne_zero hv hd
    rw [heq] at ho hp hm hzero hs hl hr hj
    have hO : O z ≠ 0 := fun h => hn (hzero.mpr h)
    obtain ⟨hplus, hminus, hc, hf⟩ := corrected_integrands (J z) (O z) hn hs hp hm
    refine ⟨hL, hv, hd, hn, hO, heq, ho, hs, hp, hm, (hdiv hd).1,
      ha, hj, hl, hr, hplus, hminus, hc, hf, ?_⟩
    intro b e D x ρ hb
    have ht : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) τ z :=
      (hτ.mdifferentiableOn (by simp)).mdifferentiableAt (hw.mem_nhds hz)
    obtain ⟨hD, hρ, hvol, htop⟩ := ordinary_chart G S.metricData.metric τ z ht b hb hn
    change |D.det| * ρ = |J z| at hvol
    refine ⟨hD, hρ, hvol, heq.symm.trans htop, ?_, ?_⟩
    · rw [hvol]
      exact hr
    · intro r c h
      rw [hvol]
      exact (hc r c h).1
  · intro b e
    let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
    exact AdjointCoordinateDensity.metricVolume_map_density (G := G)
      S.metricData.metric b S.measure hg.volume

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (C : ASDGeometry.AdaptedNormalChart S.completion)
    (q₀ : ASDGeometry.Complement S.completion),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let W := {z : Model 4 | z ∈ C.chart.source ∧ ¬ (z 2 = 0 ∧ z 3 = 0)}
    let τ : Model 4 → ASDGeometry.Complement G := fun z =>
      if h : z ∈ W then ASDGeometry.normalChartPoint G C z h.1 h.2 else q₀
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let a := fun (z : Model 4) (i : Fin 4) => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (E i))
    let O := fun z => G.ambientOrientation.topForm (C.chart z) (a z)
    let M : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
      (ASDGeometry.tangentCoordinates G (τ z) (w z j)).ofLp i
    let V := fun z => ASDGeometry.volumeCoefficient G S.metricData.metric (τ z)
    let J := fun z => V z * (M z).det
    S.GeometryConditions →
    (∀ z ∈ W,
      let L := (ASDGeometry.tangentCoordinates G (τ z)).toContinuousLinearMap.comp
        ((mfderiv 𝓘(ℝ, Model 4) (𝓡 4) τ z).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)
      let H := Matrix.of (fun i j => S.metricData.metric.tensor (τ z) (w z i) (w z j))
      L.det = (M z).det ∧
      V z ≠ 0 ∧ (M z).det ≠ 0 ∧ J z ≠ 0 ∧ O z ≠ 0 ∧
      ASDGeometry.orientationForm G (τ z) (w z) = O z ∧
      O z = ASDGeometry.orientationForm G (τ z) (ASDGeometry.tangentFrame G (τ z)) *
        (M z).det ∧
      Real.sign (J z) = Real.sign (O z) ∧
      (0 < J z ↔ 0 < O z) ∧ (J z < 0 ↔ O z < 0) ∧
      0 < H.det ∧ |J z| = Real.sqrt H.det ∧
      J z = Real.sign (O z) * Real.sqrt H.det ∧
      Real.sign (O z) * J z = |J z| ∧
      Real.sign (O z) * |J z| = J z ∧
      (0 < O z → |J z| = J z) ∧
      (O z < 0 → |J z| = -J z) ∧
      (∀ r c : ℝ, r * J z = c →
        r * |J z| = Real.sign (O z) * c ∧
        |r| * |J z| = |c| ∧
        (0 < O z → r * |J z| = c) ∧
        (O z < 0 → r * |J z| = -c)) ∧
      (∀ f : ℝ, (f / J z) * |J z| = Real.sign (O z) * f) ∧
      ∀ b : ASDGeometry.Complement G,
        let e := extChartAt (𝓡 4) b
        let D := fderiv ℝ (e ∘ τ) z
        let x := e (τ z)
        let ρ := AdjointCoordinateDensity.density G S.metricData.metric b x
        τ z ∈ e.source →
        D.det ≠ 0 ∧ 0 < ρ ∧
        |D.det| * ρ = |J z| ∧
        O z = ASDGeometry.orientationForm G (e.symm x) (chartFrame b x) * D.det ∧
        Real.sign (O z) * (|D.det| * ρ) = J z ∧
        (∀ r c : ℝ, r * J z = c →
          r * (|D.det| * ρ) = Real.sign (O z) * c)) ∧
    (letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
     ∀ b : ASDGeometry.Complement G,
       let e := extChartAt (𝓡 4) b
       Measure.map e (S.measure.restrict e.source) =
         ((volume : Measure (Model 4)).restrict e.target).withDensity
           (fun x => ENNReal.ofReal (AdjointCoordinateDensity.density G S.metricData.metric b x))) := the_punctured_normal_jacobian_has_the_actual_ambient_orientation_on_both_signs.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedNormalJacobianHasTheActualAmbientOrientationOnBothSigns
