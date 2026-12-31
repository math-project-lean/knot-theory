import KnotHolonomy.ProofExecution20261113.OriginalAdaptedAxisSharesTheActualSurfaceChartSign
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrientationAlongSmoothMaps

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionOrientedNormalFrame ASDGeometry ASDNormalConventions
open OriginalAdaptedAxisSharesTheActualSurfaceChartSign
open OriginalASDMeasuredPRO002OrientationAlongSmoothMaps

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalFibresKeepTheActualSurfaceChartSign

-- Push each constant vector field forward as an actual section of the
-- tangent bundle along the parametrization. No identification of fibres
-- at different points is used to claim continuity of the derivative.
private theorem smoothOrderedCoefficient
    {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (Model n) P]
    [IsManifold (𝓡 n) ∞ P]
    (O : SmoothOrientation (n := n) P)
    (D : OpenPartialHomeomorph (Model n) P)
    (hD : ContMDiffOn 𝓘(ℝ, Model n) (𝓡 n) ∞ D D.source) :
    ContDiffOn ℝ ∞ (fun x => O.topForm (D x)
      (fun i => mfderiv 𝓘(ℝ, Model n) (𝓡 n) D x
        (EuclideanSpace.basisFun (Fin n) ℝ i))) D.source := by
  let I := 𝓘(ℝ, Model n)
  let Z := D.source
  have hDAt (x : Model n) (hx : x ∈ Z) : ContMDiffAt I (𝓡 n) ∞ D x :=
    hD.contMDiffAt (D.open_source.mem_nhds hx)
  let TZ : Set (TangentBundle I (Model n)) :=
    (Bundle.TotalSpace.proj : TangentBundle I (Model n) → Model n) ⁻¹' Z
  have ho : IsOpen TZ := D.open_source.preimage
    (FiberBundle.continuous_proj (Model n) (TangentSpace I : Model n → Type))
  have hT : ContMDiffOn I.tangent (𝓡 n).tangent ∞
      (tangentMap I (𝓡 n) D) TZ := by
    have hW := hD.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      D.open_source.uniqueMDiffOn
    apply hW.congr
    intro w hw
    exact (tangentMapWithin_eq_tangentMap (D.open_source.uniqueMDiffOn w.proj hw)
      ((hDAt w.proj hw).mdifferentiableAt (by simp))).symm
  intro z hz
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : (x : Model n) → Fin n → TangentSpace I x :=
    fun x i => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i)
  have frame (i : Fin n) : ContMDiffAt I (𝓡 n).tangent ∞
      (fun x => (⟨D x, mfderiv I (𝓡 n) D x (v x i)⟩ : TangentBundle (𝓡 n) P)) z := by
    have hv : ContMDiffAt I I.tangent ∞
        (fun x => (⟨x, v x i⟩ : TangentBundle I (Model n))) z := by
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
      exact contDiffAt_const
    let p : TangentBundle I (Model n) := ⟨z, v z i⟩
    have hp : p ∈ TZ := hz
    have hAt := hT.contMDiffAt (ho.mem_nhds hp)
    change ContMDiffAt I (𝓡 n).tangent ∞
      (fun x => tangentMap I (𝓡 n) D (⟨x, v x i⟩ : TangentBundle I (Model n))) z
    exact hAt.comp z hv
  have hs := same_physical_orientation_is_smooth_along_the_given_native_vectors I O D z
    (fun x i => mfderiv I (𝓡 n) D x (v x i)) (hDAt z hz) frame
  exact hs.contDiffAt.contDiffWithinAt

private def baseLinear : Model 4 →L[ℝ] Model 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private theorem smoothBase :
    ContDiff ℝ ∞ baseCoordinates := by
  change ContDiff ℝ ∞ (baseLinear : Model 4 → Model 2)
  exact baseLinear.contDiff

private theorem baseAxis (x : Model 2) :
    baseCoordinates (axisCoordinates x) = x := by
  ext i
  fin_cases i <;> simp [baseCoordinates, axisCoordinates, EuclideanSpace.basisFun_apply]

private theorem axisComponents (x : Model 2) :
    axisCoordinates x 2 = 0 ∧ axisCoordinates x 3 = 0 := by
  simp [axisCoordinates, EuclideanSpace.basisFun_apply]

-- The path remains in a single normal disk even when the base open
-- set has several connected components.
private def radial (w : Model 4) (r : ℝ) : Model 4 :=
  let z := axisCoordinates (baseCoordinates w)
  z + r • (w - z)

private theorem radialEndpoints (w : Model 4) :
    radial w 0 = axisCoordinates (baseCoordinates w) ∧ radial w 1 = w := by
  constructor
  · simp [radial]
  · unfold radial
    simp only [one_smul]
    abel

private theorem radialContinuous (w : Model 4) : Continuous (radial w) := by
  let z := axisCoordinates (baseCoordinates w)
  change Continuous (fun r : ℝ => z + r • (w - z))
  exact continuous_const.add (continuous_id.smul continuous_const)

private theorem radialBase (w : Model 4) (r : ℝ) :
    baseCoordinates (radial w r) = baseCoordinates w := by
  let z := axisCoordinates (baseCoordinates w)
  have h : baseLinear z = baseLinear w := baseAxis (baseCoordinates w)
  change baseLinear (z + r • (w - z)) = baseLinear w
  rw [map_add, map_smul, map_sub, h, sub_self, smul_zero, add_zero]

private theorem radialComponents (w : Model 4) (r : ℝ) :
    radial w r 2 = r * w 2 ∧ radial w r 3 = r * w 3 := by
  have h := axisComponents (baseCoordinates w)
  simp [radial, h.1, h.2, smul_eq_mul]

private theorem radialRadius (w : Model 4) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    normalRadius (radial w r) = r * normalRadius w := by
  have hc := radialComponents w r
  unfold normalRadius
  rw [hc.1, hc.2, mul_pow, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.1]

private theorem radialSource
    (U : Set (Model 2)) (a : ℝ) (D : Set (Model 4))
    (hD : D = {w | baseCoordinates w ∈ U ∧ normalRadius w < a})
    (w : Model 4) (hw : w ∈ D) :
    MapsTo (radial w) (Icc (0 : ℝ) 1) D := by
  rw [hD] at hw ⊢
  intro r hr
  constructor
  · rw [radialBase]
    exact hw.1
  · rw [radialRadius w r hr]
    have hn : 0 ≤ normalRadius w := Real.sqrt_nonneg _
    exact (mul_le_of_le_one_left hn hr.2).trans_lt hw.2

-- Apply the intermediate value theorem to the product with the fixed
-- surface coefficient, so both possible signs are handled together.
private theorem positiveAlongDisk
    (A : Model 4 → ℝ) (D : Set (Model 4)) (w : Model 4) (s : ℝ)
    (hc : ContinuousOn A D) (hn : ∀ z ∈ D, A z ≠ 0)
    (hm : MapsTo (radial w) (Icc (0 : ℝ) 1) D)
    (hs : s ≠ 0) (h₀ : 0 < A (axisCoordinates (baseCoordinates w)) * s) :
    ∀ r ∈ Icc (0 : ℝ) 1, 0 < A (radial w r) * s := by
  let f := fun r : ℝ => A (radial w r) * s
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (hc.comp (radialContinuous w).continuousOn hm).mul continuousOn_const
  have hnz (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : f r ≠ 0 :=
    mul_ne_zero (hn _ (hm hr)) hs
  have hp : 0 < f 0 := by
    change 0 < A (radial w 0) * s
    rw [(radialEndpoints w).1]
    exact h₀
  intro r hr
  change 0 < f r
  by_contra! h
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 1 := fun _ h => ⟨h.1, h.2.trans hr.2⟩
  have hz : (0 : ℝ) ∈ Icc (f r) (f 0) := ⟨h, hp.le⟩
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' hr.1 (hf.mono hsub) hz
  exact hnz q (hsub hq) he

-- Transfer from the common axis to any two points of one disk. No
-- tangential segment is needed and no convexity of U is assumed.
private theorem sameFibreProduct (b c s : ℝ)
    (hb : 0 < b * s) (hc : 0 < c * s) :
    0 < b * c := by
  rcases mul_pos_iff.mp hb with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rcases mul_pos_iff.mp hc with ⟨h₃,_⟩ | ⟨_,h₄⟩
    · exact mul_pos h₁ h₃
    · exact (h₂.not_gt h₄).elim
  · rcases mul_pos_iff.mp hc with ⟨_,h₄⟩ | ⟨h₃,_⟩
    · exact (h₂.not_gt h₄).elim
    · exact mul_pos_of_neg_of_neg h₁ h₃

-- The sign read by a further change of variables can now be expressed
-- in terms of the surface sign and its signed determinant. Even a zero
-- determinant makes the two weighted expressions equal.
private theorem signedJacobian (b s : ℝ) (h : 0 < b * s) :
    ((if 0 < b then (1 : ℝ) else -1) = (if 0 < s then 1 else -1)) ∧
    ((if 0 < s then (1 : ℝ) else -1) * b = |b|) ∧
    ∀ j : ℝ, (if 0 < b * j then (1 : ℝ) else -1) * |j| =
      (if 0 < s then 1 else -1) * j := by
  rcases mul_pos_iff.mp h with ⟨hb,hs⟩ | ⟨hb,hs⟩
  · refine ⟨by simp [hb,hs], by simp [hs,abs_of_pos hb], ?_⟩
    intro j
    rcases lt_trichotomy j 0 with hj | hj | hj
    · simp [hs, (mul_neg_of_pos_of_neg hb hj).not_gt, abs_of_neg hj]
    · simp [hj]
    · simp [hs, mul_pos hb hj, abs_of_pos hj]
  · refine ⟨by simp [hb.not_gt,hs.not_gt], by simp [hs.not_gt,abs_of_neg hb], ?_⟩
    intro j
    rcases lt_trichotomy j 0 with hj | hj | hj
    · simp [hs.not_gt, mul_pos_of_neg_of_neg hb hj, abs_of_neg hj]
    · simp [hj]
    · simp [hs.not_gt, (mul_neg_of_neg_of_pos hb hj).not_gt, abs_of_pos hj]

private theorem propagation
    (A : Model 4 → ℝ) (S : Model 2 → ℝ)
    (U : Set (Model 2)) (a : ℝ) (D : Set (Model 4))
    (hD : D = {w | baseCoordinates w ∈ U ∧ normalRadius w < a})
    (hc : ContinuousOn A D) (hn : ∀ z ∈ D, A z ≠ 0)
    (hs : ∀ x ∈ U, S x ≠ 0)
    (haxis : ∀ x ∈ U, 0 < A (axisCoordinates x) * S x) :
    ∀ w ∈ D,
      let x := baseCoordinates w
      x ∈ U ∧ A w ≠ 0 ∧ 0 < A w * S x ∧ 0 < A w / S x ∧
      (0 < A w ↔ 0 < S x) ∧ (A w < 0 ↔ S x < 0) ∧
      ((if 0 < A w then (1 : ℝ) else -1) = (if 0 < S x then 1 else -1)) ∧
      ((if 0 < S x then (1 : ℝ) else -1) * A w = |A w|) ∧
      (∀ j : ℝ, (if 0 < A w * j then (1 : ℝ) else -1) * |j| =
        (if 0 < S x then 1 else -1) * j) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, radial w r ∈ D ∧
        baseCoordinates (radial w r) = x ∧ 0 < A (radial w r) * S x) ∧
      ∀ z ∈ D, baseCoordinates z = x → 0 < A z * A w := by
  have hb (w : Model 4) (hw : w ∈ D) : baseCoordinates w ∈ U := by
    rw [hD] at hw
    exact hw.1
  have hpath (w : Model 4) (hw : w ∈ D) :
      ∀ r ∈ Icc (0 : ℝ) 1, 0 < A (radial w r) * S (baseCoordinates w) :=
    positiveAlongDisk A D w (S (baseCoordinates w)) hc hn
      (radialSource U a D hD w hw) (hs _ (hb w hw)) (haxis _ (hb w hw))
  have hp (w : Model 4) (hw : w ∈ D) : 0 < A w * S (baseCoordinates w) := by
    have h := hpath w hw 1 (right_mem_Icc.mpr zero_le_one)
    rw [(radialEndpoints w).2] at h
    exact h
  intro w hw
  have h := hp w hw
  have hdiv := div_pos_iff.mpr (mul_pos_iff.mp h)
  have hsign : (0 < A w ↔ 0 < S (baseCoordinates w)) ∧
      (A w < 0 ↔ S (baseCoordinates w) < 0) := by
    rcases mul_pos_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨iff_of_true h₁ h₂, iff_of_false h₁.not_gt h₂.not_gt⟩
    · exact ⟨iff_of_false h₁.not_gt h₂.not_gt, iff_of_true h₁ h₂⟩
  obtain ⟨heq, habs, hj⟩ := signedJacobian _ _ h
  refine ⟨hb w hw, hn w hw, h, hdiv, hsign.1, hsign.2, heq, habs, hj, ?_, ?_⟩
  · intro r hr
    exact ⟨radialSource U a D hD w hw hr, radialBase w r, hpath w hw r hr⟩
  · intro z hz he
    have h' := hp z hz
    rw [he] at h'
    exact sameFibreProduct _ _ _ h' h

/-- The actual ordered ambient coefficient divided by the surface one
is smooth and strictly positive everywhere on the tube. Every normal
radius carries the sign of its own base parametrization. -/
theorem normal_fibres_keep_the_actual_surface_chart_sign :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
    (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let S := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ContDiffOn ℝ ∞ A C.chart.source ∧
    ContDiffOn ℝ ∞ S U ∧
    (∀ x ∈ U, S x ≠ 0) ∧
    ContDiffOn ℝ ∞ (fun w => A w / S (baseCoordinates w)) C.chart.source ∧
    ∀ w ∈ C.chart.source,
      let x := baseCoordinates w
      let γ := fun r : ℝ => axisCoordinates x + r • (w - axisCoordinates x)
      x ∈ U ∧ A w ≠ 0 ∧ 0 < A w * S x ∧ 0 < A w / S x ∧
      (0 < A w ↔ 0 < S x) ∧ (A w < 0 ↔ S x < 0) ∧
      ((if 0 < A w then (1 : ℝ) else -1) = (if 0 < S x then 1 else -1)) ∧
      ((if 0 < S x then (1 : ℝ) else -1) * A w = |A w|) ∧
      (∀ j : ℝ, (if 0 < A w * j then (1 : ℝ) else -1) * |j| =
        (if 0 < S x then 1 else -1) * j) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ C.chart.source ∧
        baseCoordinates (γ r) = x ∧ 0 < A (γ r) * S x) ∧
      ∀ z ∈ C.chart.source, baseCoordinates z = x → 0 < A z * A w := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  dsimp only
  intro C t U a hpos ho hU ha hsrc haxis
  let χ := surfaceChart d t
  let A := fun w => G.ambientOrientation.topForm (C.chart w)
    (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
      (EuclideanSpace.basisFun (Fin 4) ℝ i))
  let S := fun x => G.surfaceOrientation.topForm (χ x)
    (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
      (EuclideanSpace.basisFun (Fin 2) ℝ i))
  obtain ⟨hn, hx⟩ := adapted_axis_shares_the_actual_surface_chart_sign
    d C t U a hpos ho hU ha hsrc haxis
  have hA : ContDiffOn ℝ ∞ A C.chart.source :=
    smoothOrderedCoefficient G.ambientOrientation C.chart C.smooth
  have hS : ContDiffOn ℝ ∞ S U :=
    (smoothOrderedCoefficient G.surfaceOrientation χ (surfaceChart_spec d t).2.2.1).mono hU
  have hSn (x : Model 2) (h : x ∈ U) : S x ≠ 0 := (hx x h).2.1
  have hax (x : Model 2) (h : x ∈ U) : 0 < A (axisCoordinates x) * S x :=
    (hx x h).2.2.1
  have hm : MapsTo baseCoordinates C.chart.source U := by
    intro w hw
    rw [hsrc] at hw
    exact hw.1
  have hcomp : ContDiffOn ℝ ∞ (S ∘ baseCoordinates) C.chart.source :=
    hS.comp smoothBase.contDiffOn hm
  have hratio : ContDiffOn ℝ ∞ (fun w => A w / S (baseCoordinates w)) C.chart.source :=
    hA.div hcomp (fun w hw => hSn _ (hm hw))
  exact ⟨hA, hS, hSn, hratio,
    propagation A S U a C.chart.source hsrc hA.continuousOn hn hSn hax⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  ∀ (C : AdaptedNormalChart G) (t : Completion.Surface d)
    (U : Set (Model 2)) (a : ℝ),
    let χ := surfaceChart d t
    PositiveNormalChartCondition G C →
    IsOpen U → U ⊆ χ.source → 0 < a →
    C.chart.source = {w | baseCoordinates w ∈ U ∧ normalRadius w < a} →
    (∀ x ∈ U, C.chart (axisCoordinates x) = Completion.surfaceMap d (χ x)) →
    let A := fun w => G.ambientOrientation.topForm (C.chart w)
      (fun i => mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart w
        (EuclideanSpace.basisFun (Fin 4) ℝ i))
    let S := fun x => G.surfaceOrientation.topForm (χ x)
      (fun i => mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ x
        (EuclideanSpace.basisFun (Fin 2) ℝ i))
    ContDiffOn ℝ ∞ A C.chart.source ∧
    ContDiffOn ℝ ∞ S U ∧
    (∀ x ∈ U, S x ≠ 0) ∧
    ContDiffOn ℝ ∞ (fun w => A w / S (baseCoordinates w)) C.chart.source ∧
    ∀ w ∈ C.chart.source,
      let x := baseCoordinates w
      let γ := fun r : ℝ => axisCoordinates x + r • (w - axisCoordinates x)
      x ∈ U ∧ A w ≠ 0 ∧ 0 < A w * S x ∧ 0 < A w / S x ∧
      (0 < A w ↔ 0 < S x) ∧ (A w < 0 ↔ S x < 0) ∧
      ((if 0 < A w then (1 : ℝ) else -1) = (if 0 < S x then 1 else -1)) ∧
      ((if 0 < S x then (1 : ℝ) else -1) * A w = |A w|) ∧
      (∀ j : ℝ, (if 0 < A w * j then (1 : ℝ) else -1) * |j| =
        (if 0 < S x then 1 else -1) * j) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ C.chart.source ∧
        baseCoordinates (γ r) = x ∧ 0 < A (γ r) * S x) ∧
      ∀ z ∈ C.chart.source, baseCoordinates z = x → 0 < A z * A w := normal_fibres_keep_the_actual_surface_chart_sign

end KnotHolonomy.ProofExecution20261113.OriginalNormalFibresKeepTheActualSurfaceChartSign
