import KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreLiftsOnItsActualCommonTubeCharts
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
import KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation

noncomputable section

open Set Filter Function Topology Manifold Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal InnerProductSpace BigOperators
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013
open SingularAnalysis SphereIntegration ReferenceConnection
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets

def ExpectedWholeB2365 : Prop :=
  ∀ (K : Representative) (n : ℕ), 0 < n → ∀ hn : (n : ℝ) ≠ 0,
    let P := KnotHolonomy.Family.KnotComplement.Complement K
    let E := EuclideanSpace ℝ (Fin 3)
    let JSpace := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let ASource := ℝ × E2
    let μ := patchedConeMeasure K (n : ℝ)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 3) ℝ
    let e := patchedConeFrame K (n : ℝ) 1
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let U₀ := fun r : ℝ => Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
    let Φ₀ := fun (s : Circle) (x : ASource) =>
      tubeMap K (tubeSourceCover n (tubeLongitudeCover s x))
    let R₀ := fun (c : CompatibleCover.deckSubgroup n) (x : ASource) =>
      (x.1, CompatibleCover.normalRotation c.val x.2)
    ∀ a : (q : P) → TangentSpace (𝓡 3) q →L[ℝ] ℝ,
      let T := fun q : P => ContinuousMultilinearMap.ofSubsingleton ℝ
        (TangentSpace (𝓡 3) q) ℝ (0 : Fin 1) (a q)
      let read0 := fun q : P => (WithLp.toLp 2 (fun i => a q (e q i)) : E)
      let read1 := fun q : P => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
        CovariantSobolev.jetAt ℝ g D T 1 q ![e q ij.1,e q ij.2]) : JSpace)
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ s : Circle, ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
        ∃ β : ASource → ASource →L[ℝ] ℝ, ContDiffOn ℝ ∞ β (U₀ r) ∧
        (∀ c x, x ∈ U₀ r → ∀ v : ASource, β (R₀ c x) (R₀ c v) = β x v) ∧
        ∀ x ∈ U₀ r, x.2 ≠ 0 → ∃ hx : Φ₀ s x ∉ range K, ∀ v : ASource,
          let q : P := ⟨Φ₀ s x,hx⟩
          β x v = a q ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse
            (mfderiv 𝓘(ℝ,ASource) (𝓡 3) (Φ₀ s) x
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)))) →
      MemLp read0 2 μ → MemLp read1 2 μ →
      ∀ (c : Circle) (R : ℝ), 0 < R → R ≤ innerRadius K →
        let A := tubeArclengthSpatialChart K c
        let W := tubeArclengthSpatialRegion K c R
        let V := complementTubeBall K R ∩ {q : P | (tubeInverse K q).1 ∈ tubeLongitudeArc c}
        let Φ : E → S3 := fun x => tubeMap K (tubeSourceCover n (A.symm x))
        let U := W ∩ {x : E | (A.symm x).2 ≠ 0}
        ∃ α : E → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ α W ∧
          (∀ x ∈ U, ∃ hx : Φ x ∉ range K,
            let q : P := ⟨Φ x,hx⟩
            let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : P → S3) q).inverse.comp
              ((mfderiv 𝓘(ℝ,E) (𝓡 3) Φ x).comp
                (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)
            (∀ u : E, α x u = a q (J u)) ∧
            ∀ i j : Fin 3, fderiv ℝ α x (b i) (b j) =
              CovariantSobolev.jetAt ℝ g D T 1 q ![J (b i),J (b j)]) ∧
          let ν := (volume : Measure E).restrict W
          let X := fun x : E => (WithLp.toLp 2 (fun i => α x (b i)) : E)
          let Y := fun x : E => (WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
            fderiv ℝ α x (b ij.1) (b ij.2)) : JSpace)
          MemLp X 2 ν ∧ MemLp Y 2 ν ∧
          (∫ x, ‖X x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖read0 q‖ ^ 2 ∂μ) ∧
          (∫ x, ‖Y x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖read1 q‖ ^ 2 ∂μ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Family.KnotComplement (complementOpen complement_isOpen)
open CovariantSobolev
open OriginalEndScalarCoreLiftsOnItsActualCommonTubeCharts
  (the_same_original_end_scalar_core_lifts_on_its_actual_common_tube_charts)
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
  (the_original_end_axis_cover_has_its_actual_flat_arclength_geometry)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev J3 := EuclideanSpace ℝ (Fin 3 × Fin 3)
private abbrev Ang := ℝ × E2
private abbrev P3 (K : Representative) := KnotHolonomy.Family.KnotComplement.Complement K
private abbrev I₃ := 𝓡 3
private abbrev Iₑ := 𝓘(ℝ,E3)
private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private abbrev Form3 (K : Representative) := (p : P3 K) → TangentSpace I₃ p →L[ℝ] ℝ
private abbrev formTensor {K : Representative} (a : Form3 K) :
    Tensor (n := 3) (V := Bundle.Trivial (P3 K) ℝ) 1 :=
  fun p => ContinuousMultilinearMap.ofSubsingleton ℝ (TangentSpace I₃ p) ℝ (0 : Fin 1) (a p)

private abbrev angleRegion (r : ℝ) : Set Ang := Ioo (-Real.pi) Real.pi ×ˢ Metric.ball (0 : E2) r
private abbrev angleMap (K : Representative) (n : ℕ) (c : Circle) (x : Ang) :=
  tubeMap K (tubeSourceCover n (tubeLongitudeCover c x))
private abbrev arcMap (K : Representative) (n : ℕ) (c : Circle) (x : E3) :=
  tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm x))
private abbrev arcRegion (K : Representative) (c : Circle) (R : ℝ) :=
  tubeArclengthSpatialRegion K c R
private abbrev puncturedRegion (K : Representative) (c : Circle) (R : ℝ) : Set E3 :=
  arcRegion K c R ∩ {x : E3 | ((tubeArclengthSpatialChart K c).symm x).2 ≠ 0}

private def toAngle (K : Representative) (c : Circle) (x : E3) : Ang :=
  ((tubeArclengthHomeomorph K c).symm (x 0), (arclengthSpatialCoordinates.symm x).2)

private theorem toAngle_smooth (K : Representative) (c : Circle) : ContDiff ℝ ∞ (toAngle K c) := by
  unfold toAngle
  exact ((tubeArclengthInverse_contDiff K c).comp (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff).prodMk
    (contDiff_snd.comp arclengthSpatialCoordinates.symm.contDiff)

private theorem toAngle_mem (K : Representative) (c : Circle) (R : ℝ)
    {x : E3} (hx : x ∈ arcRegion K c R) : toAngle K c x ∈ angleRegion R := by
  change arclengthSpatialCoordinates.symm x ∈
    (tubeArclengthChart K c).target ×ˢ Metric.ball (0 : E2) R at hx
  have h₁ : (tubeArclengthHomeomorph K c).symm (x 0) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := hx.1
  refine ⟨?_, hx.2⟩
  change -Real.pi < (tubeArclengthHomeomorph K c).symm (x 0) ∧
    (tubeArclengthHomeomorph K c).symm (x 0) < Real.pi
  exact ⟨by linarith [h₁.1, Real.pi_pos], by linarith [h₁.2, Real.pi_pos]⟩

private theorem toAngle_lift (K : Representative) (c : Circle) (x : E3) :
    tubeLongitudeCover c (toAngle K c x) = (tubeArclengthSpatialChart K c).symm x := by
  rw [tubeArclengthSpatialChart_symm_apply, tubeArclengthChart_symm_apply]
  rfl

private theorem angle_map_smooth (K : Representative) (n : ℕ) (c : Circle) {z : Ang}
    (hz : z.2 ≠ 0) : ContMDiffAt 𝓘(ℝ,Ang) I₃ ∞ (angleMap K n c) z :=
  ((tubeMap_contMDiff K).contMDiffAt.comp z
    ((tubeSourceCover_contMDiffAt n hz).comp z (tubeLongitudeCover_contMDiff c).contMDiffAt))

private def physicalDerivative (K : Representative) (n : ℕ) (c : Circle) (x : E3)
    (hx : arcMap K n c x ∉ range K) : E3 →L[ℝ] TangentSpace I₃ (⟨arcMap K n c x,hx⟩ : P3 K) :=
  let p : P3 K := ⟨arcMap K n c x,hx⟩
  (mfderiv I₃ I₃ (Subtype.val : P3 K → S3) p).inverse.comp
    ((mfderiv Iₑ I₃ (arcMap K n c) x).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap)

private theorem arc_scalar_pullback (K : Representative) (n : ℕ) (hn : 0 < n)
    (a : Form3 K) (hT : SmoothTensor ℝ (formTensor a))
    (hLocal : ∀ s : Circle, ∃ r : ℝ, 0 < r ∧ r ≤ tubeRadius K ∧
      ∃ β : Ang → Ang →L[ℝ] ℝ, ContDiffOn ℝ ∞ β (angleRegion r) ∧
      (∀ d : CompatibleCover.deckSubgroup n, ∀ x ∈ angleRegion r, ∀ v : Ang,
        β (x.1, CompatibleCover.normalRotation d.val x.2)
          (v.1, CompatibleCover.normalRotation d.val v.2) = β x v) ∧
      ∀ x ∈ angleRegion r, x.2 ≠ 0 → ∃ hx : angleMap K n s x ∉ range K, ∀ v : Ang,
        let p : P3 K := ⟨angleMap K n s x,hx⟩
        β x v = a p ((mfderiv I₃ I₃ (Subtype.val : P3 K → S3) p).inverse
          (mfderiv 𝓘(ℝ,Ang) I₃ (angleMap K n s) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))))
    (c : Circle) (R : ℝ) (hR : 0 < R) (hInner : R ≤ innerRadius K) :
    ∃ α : E3 → E3 →L[ℝ] ℝ, ContDiffOn ℝ ∞ α (arcRegion K c R) ∧
      ∀ x ∈ puncturedRegion K c R, ∃ hx : arcMap K n c x ∉ range K, ∀ v : E3,
        a (⟨arcMap K n c x,hx⟩ : P3 K) (physicalDerivative K n c x hx v) = α x v := by
  have hR' : R ≤ tubeRadius K := hInner.trans (by
    unfold innerRadius
    linarith [tubeRadius_pos K])
  obtain ⟨β, hβ, _⟩ :=
    (the_same_original_end_scalar_core_lifts_on_its_actual_common_tube_charts K n hn).2 a hT hLocal c R hR hR'
  let τ := toAngle K c
  let α (x : E3) := (β (τ x)).comp (fderiv ℝ τ x)
  have hτ : ContDiff ℝ ∞ τ := toAngle_smooth K c
  have hτD : ContDiff ℝ ∞ (fderiv ℝ τ) := hτ.fderiv_right (by simp)
  have hCoefficients := hβ.1.comp hτ.contDiffOn (fun _ hw => toAngle_mem K c R hw)
  have hα : ContDiffOn ℝ ∞ α (arcRegion K c R) := hCoefficients.clm_comp hτD.contDiffOn
  refine ⟨α, hα, ?_⟩
  intro x hx
  have hτx : τ x ∈ angleRegion R := toAngle_mem K c R hx.1
  have hτnz : (τ x).2 ≠ 0 := by
    have h := congrArg Prod.snd (toAngle_lift K c x)
    exact fun h0 => hx.2 (h.symm.trans h0)
  have hMap : arcMap K n c = angleMap K n c ∘ τ := by
    funext y
    change tubeMap K (tubeSourceCover n ((tubeArclengthSpatialChart K c).symm y)) =
      tubeMap K (tubeSourceCover n (tubeLongitudeCover c (τ y)))
    rw [toAngle_lift K c y]
  obtain ⟨hy, hRead⟩ := hβ.2.2 (τ x) hτx hτnz
  have hEq : arcMap K n c x = angleMap K n c (τ x) := congrFun hMap x
  have hp : arcMap K n c x ∉ range K := by
    rw [hEq]
    exact hy
  refine ⟨hp, ?_⟩
  intro v
  let p : P3 K := ⟨arcMap K n c x,hp⟩
  let q : P3 K := ⟨angleMap K n c (τ x), hy⟩
  have hpq : p = q := Subtype.ext hEq
  have hΦMD := (angle_map_smooth K n c hτnz).mdifferentiableAt (by simp)
  have hτD' : DifferentiableAt ℝ τ x := hτ.differentiable (by simp) x
  have hτMD := hτD'.mdifferentiableAt
  have hChain := mfderiv_comp_apply x hΦMD hτMD
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mfderiv_eq_fderiv] at hChain
  change mfderiv Iₑ I₃ (angleMap K n c ∘ τ) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) =
    mfderiv 𝓘(ℝ,Ang) I₃ (angleMap K n c) (τ x)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ x)).symm (fderiv ℝ τ x v)) at hChain
  change a p ((mfderiv I₃ I₃ (Subtype.val : P3 K → S3) p).inverse
    (mfderiv Iₑ I₃ (arcMap K n c) x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))) =
    β (τ x) (fderiv ℝ τ x v)
  rw [← hMap] at hChain
  rw [hpq, hChain]
  exact (hRead (fderiv ℝ τ x v)).symm

open private coordinateRows coordinateHessian firstRows derivative_of_eventual_gram
  coordinateHessian_symmetric firstRows_symmetric from
  KnotHolonomy.ProofExecution20261113.OriginalEndProductChristoffelTransfersItsActualAmbientConnectionRows
open private chartMetric_isUnit derivative_matrix_isUnit from
  KnotHolonomy.ProofExecution20261113.OriginalChristoffelFormulaUsesItsActualExtendedChartTransitions
open private chartRead Gamma chart_frame_sum actual_jet_of_fixed_chart_directions from
  KnotHolonomy.ProofExecution20261113.OriginalEndConeLocalRowsHaveTheirActualFlatPerturbation
open OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
  (christoffelRows original_christoffel_eq_rows
    the_original_christoffel_rows_keep_their_coordinate_and_product_formulas)
open OriginalEndScalarOneFormCurlIsItsActualChartDerivative
  (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative)
open scoped Matrix

private theorem apply_fderiv_clm {F : E3 → E3 →L[ℝ] ℝ} {x u v : E3}
    (hF : DifferentiableAt ℝ F x) : fderiv ℝ (fun w => F w v) x u = fderiv ℝ F x u v := by
  let ev : (E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have h := (ev.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h u

private theorem model_basis_sum (v : E3) : (∑ i : Fin 3, v i • basis3 i) = v := by
  simpa only [EuclideanSpace.basisFun_repr] using basis3.sum_repr v

private theorem flat_transition_correction {K : Representative}
    (g : SmoothMetric (n := 3) (P3 K)) (p : P3 K) (C : E3 → E3) (x : E3)
    (hC : ContDiffAt ℝ ∞ C x) (hx : C x ∈ (extChartAt I₃ p).target)
    (hInv : Injective (fderiv ℝ C x))
    (hGram : ∀ᶠ w in 𝓝 x, ∀ i j : Fin 3,
      let c := extChartAt I₃ p
      let D := mfderiv Iₑ I₃ c.symm (C w)
      g.tensor (c.symm (C w)) (D (fderiv ℝ C w (basis3 i))) (D (fderiv ℝ C w (basis3 j))) =
        ⟪basis3 i, basis3 j⟫_ℝ) (i j : Fin 3) :
    fderiv ℝ (fun w => fderiv ℝ C w (basis3 j)) x (basis3 i) =
      -Gamma g p (C x) (fderiv ℝ C x (basis3 i)) (fderiv ℝ C x (basis3 j)) := by
  let G (_ : E3) : Matrix (Fin 3) (Fin 3) ℝ := 1
  let B (z : E3) : Matrix (Fin 3) (Fin 3) ℝ := chartMetric g p z
  let J := coordinateRows C x
  let H := coordinateHessian C x
  have hSymmB (z : E3) (r s : Fin 3) : B z r s = B z s r := g.symmetric _ _ _
  have hBD (r s : Fin 3) : DifferentiableAt ℝ (fun w => B w r s) (C x) :=
    (((g.coefficients_smooth p r s) _ hx).contDiffAt
      ((isOpen_extChartAt_target (I := I₃) p).mem_nhds hx)).differentiableAt (by simp)
  have hEvent : ∀ᶠ w in 𝓝 x, ∀ i j : Fin 3, G w i j =
      ∑ r : Fin 3, ∑ s : Fin 3, coordinateRows C w r i * B (C w) r s * coordinateRows C w s j := by
    filter_upwards [hGram] with w hw i j
    let u := fderiv ℝ C w (basis3 i)
    let v := fderiv ℝ C w (basis3 j)
    have hb := ChartMetricCoefficients.chartMetric_bilinear g p (C w) (fun k => u k) (fun k => v k)
    rw [chart_frame_sum p (C w) u, chart_frame_sum p (C w) v] at hb
    have hInner : ⟪basis3 i, basis3 j⟫_ℝ = G w i j := by
      simp only [G, Matrix.one_apply, basis3.inner_eq_ite]
    calc
      G w i j = ⟪basis3 i, basis3 j⟫_ℝ := hInner.symm
      _ = _ := (hw i j).symm
      _ = ∑ r : Fin 3, ∑ s : Fin 3, chartMetric g p (C w) r s * u r * v s := hb.symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        change B (C w) r s * u r * v s = u r * B (C w) r s * v s
        ring
  have hFirst := derivative_of_eventual_gram G B C x hC hBD hEvent
  have hJU : IsUnit (coordinateRows C x).det := derivative_matrix_isUnit (fderiv ℝ C x) hInv
  have hTransfer := (the_original_christoffel_rows_keep_their_coordinate_and_product_formulas).1 3
    (G x) (B (C x)) J (firstRows G x) (firstRows B (C x)) H
    (by dsimp only [G]; rw [Matrix.det_one]; exact isUnit_one)
    (chartMetric_isUnit g p hx) hJU
    (hSymmB (C x)) (firstRows_symmetric B hSymmB (C x))
    (coordinateHessian_symmetric hC) (hEvent.self_of_nhds) hFirst
  have hZero (r s t : Fin 3) : christoffelRows (G x) (firstRows G x) r s t = 0 := by
    have hG (k l m : Fin 3) : firstRows G x k l m = 0 := by
      simp only [firstRows, G, fderiv_const_apply, _root_.zero_apply]
    simp only [christoffelRows, hG, add_zero, sub_zero, mul_zero, Finset.sum_const_zero]
  have hSlot : DifferentiableAt ℝ (fun w => fderiv ℝ C w (basis3 j)) x :=
    ((hC.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const (basis3 j))
  apply PiLp.ext
  intro r
  have hEval : H r i j =
      (fderiv ℝ (fun w => fderiv ℝ C w (basis3 j)) x (basis3 i)) r := by
    let l := EuclideanSpace.proj (𝕜 := ℝ) r
    change coordinateHessian C x r i j = _
    exact DFunLike.congr_fun (l.hasFDerivAt.comp x hSlot.hasFDerivAt).fderiv (basis3 i)
  have hh := hTransfer r i j
  simp only [hZero, mul_zero, Finset.sum_const_zero] at hh
  rw [hEval] at hh
  have hRows : (∑ a : Fin 3, ∑ b : Fin 3,
      christoffelRows (B (C x)) (firstRows B (C x)) r a b * J a i * J b j) =
      (Gamma g p (C x) (fderiv ℝ C x (basis3 i)) (fderiv ℝ C x (basis3 j))) r := by
    change _ = ∑ s : Fin 3, ∑ t : Fin 3, christoffel g p (C x) r s t * J s i * J t j
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    exact congrArg (fun f : ℝ => f * J s i * J t j) (original_christoffel_eq_rows g p (C x) r s t).symm
  rw [hRows] at hh
  change (fderiv ℝ (fun w => fderiv ℝ C w (basis3 j)) x (basis3 i)) r =
    -(Gamma g p (C x) (fderiv ℝ C x (basis3 i)) (fderiv ℝ C x (basis3 j))) r
  linarith only [hh]

private theorem scalar_jet_in_flat_transition {K : Representative} (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Form3 K) (hT : SmoothTensor ℝ (formTensor a)) (p : P3 K) (C : E3 → E3) (x : E3)
    (α : E3 → E3 →L[ℝ] ℝ) (hα : DifferentiableAt ℝ α x) (hC : ContDiffAt ℝ ∞ C x)
    (hx : C x ∈ (extChartAt I₃ p).target) (hInv : Injective (fderiv ℝ C x))
    (hGram : ∀ᶠ w in 𝓝 x, ∀ i j : Fin 3,
      let g := BoundaryConeMetric.metric K (n : ℝ) hn
      let c := extChartAt I₃ p
      let D := mfderiv Iₑ I₃ c.symm (C w)
      g.tensor (c.symm (C w)) (D (fderiv ℝ C w (basis3 i))) (D (fderiv ℝ C w (basis3 j))) =
        ⟪basis3 i, basis3 j⟫_ℝ)
    (hRead : ∀ᶠ w in 𝓝 x, ∀ u : E3, α w u = chartRead a p (C w) (fderiv ℝ C w u))
    (i j : Fin 3) :
    let c := extChartAt I₃ p
    let D := mfderiv Iₑ I₃ c.symm (C x)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let A := trivialNativeCovariantDerivative (M := P3 K) I₃ ℝ
    fderiv ℝ α x (basis3 i) (basis3 j) =
      jetAt ℝ g A (formTensor a) 1 (c.symm (C x))
        ![D (fderiv ℝ C x (basis3 i)),D (fderiv ℝ C x (basis3 j))] := by
  intro c D g A
  let B := chartRead a p
  let u := fderiv ℝ C x (basis3 i)
  let v := fderiv ℝ C x (basis3 j)
  let G := Gamma g p (C x) u v
  have hBD : DifferentiableAt ℝ B (C x) := by
    have h := (the_same_original_end_scalar_one_form_curl_is_its_actual_chart_derivative K n hn a hT p).1
    exact ((h (C x) hx).contDiffAt ((isOpen_extChartAt_target (I := I₃) p).mem_nhds hx)).differentiableAt
      (by simp)
  have hCD := hC.differentiableAt (by simp)
  have hSlot : DifferentiableAt ℝ (fun w => fderiv ℝ C w (basis3 j)) x :=
    ((hC.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply (differentiableAt_const (basis3 j))
  have hNear : (fun w => α w (basis3 j)) =ᶠ[𝓝 x] fun w => B (C w) (fderiv ℝ C w (basis3 j)) :=
    hRead.mono (fun w hw => hw (basis3 j))
  have hH := flat_transition_correction g p C x hC hx hInv hGram i j
  have hActual := actual_jet_of_fixed_chart_directions g a hT p (C x) u v hx
  change jetAt ℝ g A (formTensor a) 1 (c.symm (C x)) ![D u,D v] =
    fderiv ℝ (fun w => B w v) (C x) u - B (C x) G at hActual
  change fderiv ℝ α x (basis3 i) (basis3 j) = jetAt ℝ g A (formTensor a) 1 (c.symm (C x)) ![D u,D v]
  have hf := fderiv_clm_apply (hBD.comp x hCD) hSlot
  change fderiv ℝ (fun w => B (C w) (fderiv ℝ C w (basis3 j))) x =
    (B (C x)).comp (fderiv ℝ (fun w => fderiv ℝ C w (basis3 j)) x) +
      (fderiv ℝ (B ∘ C) x).flip v at hf
  rw [← apply_fderiv_clm hα, hNear.fderiv_eq, hf, fderiv_comp x hBD hCD]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [hH, map_neg, hActual, apply_fderiv_clm hBD]
  change -B (C x) G + fderiv ℝ B (C x) u v = fderiv ℝ B (C x) u v - B (C x) G
  ring

private theorem sphere_inclusion_derivative (K : Representative) (p : P3 K) :
    mfderiv I₃ I₃ (Subtype.val : P3 K → S3) p = ContinuousLinearMap.id ℝ E3 := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : writtenInExtChartAt I₃ I₃ p (Subtype.val : P3 K → S3) =ᶠ[𝓝 (extChartAt I₃ p p)]
      (id : E3 → E3) := by
    filter_upwards [(isOpen_extChartAt_target (I := I₃) p).mem_nhds
      (mem_extChartAt_target p)] with v hv
    change extChartAt I₃ p.val ((extChartAt I₃ p).symm v).val = v
    exact (extChartAt I₃ p).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I₃ p p)).congr_of_eventuallyEq he).hasFDerivWithinAt

private theorem actual_arc_covariant_rows (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (c : Circle) (R : ℝ) (a : Form3 K) (hT : SmoothTensor ℝ (formTensor a))
    (α : E3 → E3 →L[ℝ] ℝ) (hα : ContDiffOn ℝ ∞ α (arcRegion K c R))
    (hW : IsOpen (arcRegion K c R)) (hU : IsOpen (puncturedRegion K c R))
    (hAvoid : ∀ x ∈ puncturedRegion K c R, arcMap K n c x ∉ range K)
    (hΦ : ∀ x ∈ puncturedRegion K c R, ContMDiffAt Iₑ I₃ ∞ (arcMap K n c) x)
    (hIsom : ∀ x (hx : x ∈ puncturedRegion K c R),
      let p : P3 K := ⟨arcMap K n c x,hAvoid x hx⟩
      let J := physicalDerivative K n c x (hAvoid x hx)
      Function.Bijective J ∧ ∀ u v : E3, (BoundaryConeMetric.metric K (n : ℝ) hn).tensor p (J u) (J v) = ⟪u,v⟫_ℝ)
    (hValue : ∀ x (hx : x ∈ puncturedRegion K c R), ∀ u : E3,
      α x u = a (⟨arcMap K n c x,hAvoid x hx⟩ : P3 K) (physicalDerivative K n c x (hAvoid x hx) u))
    (x : E3) (hx : x ∈ puncturedRegion K c R) (i j : Fin 3) :
    let p : P3 K := ⟨arcMap K n c x,hAvoid x hx⟩
    let J := physicalDerivative K n c x (hAvoid x hx)
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let D := trivialNativeCovariantDerivative (M := P3 K) I₃ ℝ
    fderiv ℝ α x (basis3 i) (basis3 j) = jetAt ℝ g D (formTensor a) 1 p ![J (basis3 i),J (basis3 j)] := by
  intro p J g A
  let Φ := arcMap K n c
  let ec := extChartAt I₃ p
  let ea := extChartAt I₃ p.val
  let C := ea ∘ Φ
  let Ω := puncturedRegion K c R ∩ Φ ⁻¹' ea.source
  have hΦC : ContinuousOn Φ (puncturedRegion K c R) :=
    fun w hw => (hΦ w hw).continuousAt.continuousWithinAt
  have hΩ : IsOpen Ω := hΦC.isOpen_inter_preimage hU (isOpen_extChartAt_source (I := I₃) p.val)
  have hxΩ : x ∈ Ω := ⟨hx, mem_extChartAt_source p.val⟩
  let native (w : E3) (hw : w ∈ Ω) : P3 K := ⟨Φ w,hAvoid w hw.1⟩
  have hSource (w : E3) (hw : w ∈ Ω) : native w hw ∈ ec.source := by
    change native w hw ∈ (extChartAt I₃ p).source
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    change Φ w ∈ (chartAt E3 p.val).source
    have ht : Φ w ∈ (extChartAt I₃ p.val).source := hw.2
    rwa [extChartAt_source] at ht
  have hRead (w : E3) (hw : w ∈ Ω) : C w = ec (native w hw) := rfl
  have hTarget (w : E3) (hw : w ∈ Ω) : C w ∈ ec.target :=
    (hRead w hw).symm ▸ ec.map_source (hSource w hw)
  have hBack (w : E3) (hw : w ∈ Ω) : ec.symm (C w) = native w hw := by
    rw [hRead w hw, ec.left_inv (hSource w hw)]
  have hC (w : E3) (hw : w ∈ Ω) : ContDiffAt ℝ ∞ C w := by
    have hAt : Φ w ∈ (chartAt E3 p.val).source := by
      have ht : Φ w ∈ (extChartAt I₃ p.val).source := hw.2
      rwa [extChartAt_source] at ht
    exact ((contMDiffAt_extChartAt' (I := I₃) (n := ∞) hAt).comp w (hΦ w hw.1)).contDiffAt
  have hCoordDeriv (w : E3) (hw : w ∈ Ω) (v : E3) :
      (physicalDerivative K n c w (hAvoid w hw.1) v : E3) =
        (mfderiv Iₑ I₃ ec.symm (C w) (fderiv ℝ C w v) : E3) := by
    let inc : P3 K → S3 := Subtype.val
    have hEq : Φ =ᶠ[𝓝 w] inc ∘ (ec.symm ∘ C) := by
      filter_upwards [hΩ.mem_nhds hw] with y hy
      exact congrArg Subtype.val (hBack y hy).symm
    have hc : MDifferentiableAt Iₑ Iₑ C w := (hC w hw).differentiableAt (by simp) |>.mdifferentiableAt
    have he : MDifferentiableAt Iₑ I₃ ec.symm (C w) :=
      ((contMDiffOn_extChartAt_symm (I := I₃) (n := ∞) p (C w) (hTarget w hw)).contMDiffAt
        ((isOpen_extChartAt_target (I := I₃) p).mem_nhds (hTarget w hw))).mdifferentiableAt (by simp)
    have hi : MDifferentiableAt I₃ I₃ inc (ec.symm (C w)) :=
      (contMDiff_subtype_val (I := I₃) (n := ∞) (U := complementOpen K)).mdifferentiableAt (by simp)
    let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v
    have h : (mfderiv Iₑ I₃ Φ w v₀ : E3) =
        (mfderiv Iₑ I₃ (inc ∘ (ec.symm ∘ C)) w v₀ : E3) :=
      DFunLike.congr_fun (hEq.mfderiv_eq (I := Iₑ) (I' := I₃)) v₀
    rw [mfderiv_comp_apply w hi (he.comp w hc), mfderiv_comp_apply w he hc, mfderiv_eq_fderiv] at h
    let T := mfderiv Iₑ I₃ ec.symm (C w) (fderiv ℝ C w v)
    have hApplied : (mfderiv Iₑ I₃ Φ w v₀ : E3) = (mfderiv I₃ I₃ inc (ec.symm (C w)) T : E3) := h
    have hInc : (mfderiv I₃ I₃ inc (ec.symm (C w)) T : E3) = T :=
      DFunLike.congr_fun (sphere_inclusion_derivative K (ec.symm (C w))) T
    have hPre : (mfderiv I₃ I₃ inc (native w hw)).inverse = ContinuousLinearMap.id ℝ E3 :=
      (congrArg (fun A : E3 →L[ℝ] E3 => A.inverse) (sphere_inclusion_derivative K (native w hw))).trans
        (ContinuousLinearMap.inverse_id (R := ℝ) (M := E3))
    change (mfderiv I₃ I₃ inc (native w hw)).inverse (mfderiv Iₑ I₃ Φ w v₀) = T
    exact (DFunLike.congr_fun hPre _).trans (hApplied.trans hInc)
  have hGram : ∀ᶠ w in 𝓝 x, ∀ i j : Fin 3,
      let D := mfderiv Iₑ I₃ ec.symm (C w)
      g.tensor (ec.symm (C w)) (D (fderiv ℝ C w (basis3 i))) (D (fderiv ℝ C w (basis3 j))) =
        ⟪basis3 i,basis3 j⟫_ℝ := by
    filter_upwards [hΩ.mem_nhds hxΩ] with w hw i j
    dsimp only
    rw [← hCoordDeriv w hw (basis3 i), ← hCoordDeriv w hw (basis3 j)]
    rw [hBack w hw]
    exact (hIsom w hw.1).2 (basis3 i) (basis3 j)
  have hValue' : ∀ᶠ w in 𝓝 x, ∀ v : E3, α w v = chartRead a p (C w) (fderiv ℝ C w v) := by
    filter_upwards [hΩ.mem_nhds hxΩ] with w hw v
    change α w v = a (ec.symm (C w)) (mfderiv Iₑ I₃ ec.symm (C w) (fderiv ℝ C w v))
    rw [← hCoordDeriv w hw v, hBack w hw]
    exact hValue w hw.1 v
  have hCJ : Injective (fderiv ℝ C x) := by
    intro v w hvw
    apply (hIsom x hx).1.injective
    rw [hCoordDeriv x hxΩ v, hCoordDeriv x hxΩ w, hvw]
  have hαD := ((hα x hx.1).contDiffAt (hW.mem_nhds hx.1)).differentiableAt (by simp)
  have hJet := scalar_jet_in_flat_transition n hn a hT p C x α hαD (hC x hxΩ) (hTarget x hxΩ)
    hCJ hGram hValue' i j
  change fderiv ℝ α x (basis3 i) (basis3 j) = jetAt ℝ g A (formTensor a) 1 (ec.symm (C x))
    ![mfderiv Iₑ I₃ ec.symm (C x) (fderiv ℝ C x (basis3 i)),
      mfderiv Iₑ I₃ ec.symm (C x) (fderiv ℝ C x (basis3 j))] at hJet
  rw [← hCoordDeriv x hxΩ (basis3 i), ← hCoordDeriv x hxΩ (basis3 j), hBack x hxΩ] at hJet
  exact hJet

open FirstCovariantTensor (firstTensor firstTensor_full_value)

private theorem covector_sum_sq (ℓ : E3 →L[ℝ] ℝ) (b d : OrthonormalBasis (Fin 3) ℝ E3) :
    (∑ i, (ℓ (b i)) ^ 2) = ∑ i, (ℓ (d i)) ^ 2 := by
  let v := (InnerProductSpace.toDual ℝ E3).symm ℓ
  have h (B : OrthonormalBasis (Fin 3) ℝ E3) : (∑ i, (ℓ (B i)) ^ 2) = ‖v‖ ^ 2 := by
    rw [← B.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [B.repr_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  exact (h b).trans (h d).symm

private theorem physical_read_sq (K : Representative) (n : ℕ) (hn : (n : ℝ) ≠ 0)
    (a : Form3 K) (hT : SmoothTensor ℝ (formTensor a)) (p : P3 K)
    (J : E3 →L[ℝ] TangentSpace I₃ p) (hJ : Function.Bijective J)
    (hInner : ∀ u v : E3, (BoundaryConeMetric.metric K (n : ℝ) hn).tensor p (J u) (J v) = ⟪u,v⟫_ℝ) :
    let g := BoundaryConeMetric.metric K (n : ℝ) hn
    let A := trivialNativeCovariantDerivative (M := P3 K) I₃ ℝ
    let e := patchedConeFrame K (n : ℝ) 1 p
    ‖(WithLp.toLp 2 (fun i : Fin 3 => a p (J (basis3 i))) : E3)‖ ^ 2 =
      ‖(WithLp.toLp 2 (fun i : Fin 3 => a p (e i)) : E3)‖ ^ 2 ∧
    ‖(WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
      jetAt ℝ g A (formTensor a) 1 p ![J (basis3 ij.1),J (basis3 ij.2)]) : J3)‖ ^ 2 =
      ‖(WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => jetAt ℝ g A (formTensor a) 1 p ![e ij.1,e ij.2]) : J3)‖ ^ 2 := by
  intro g A e
  let L := LinearEquiv.ofBijective J.toLinearMap hJ
  let v (i : Fin 3) : E3 := L.symm (e i)
  have hVe (i : Fin 3) : J (v i) = e i := L.apply_symm_apply _
  have hOrtho : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rw [← hInner, hVe i, hVe j]
    exact patchedConeFrame_inner K hn 1 p i j
  have hSpan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro w _
    have hReconstruct : (∑ i : Fin 3,
        patchedConeCoframe K (n : ℝ) 1 p i (J w) • v i) = w := by
      have h := congrArg L.symm (patchedConeFrame_expansion K hn 1 p (J w))
      simp only [map_sum, map_smul] at h
      exact h.trans (L.symm_apply_apply w)
    rw [← hReconstruct]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  let d := OrthonormalBasis.mk hOrtho hSpan
  have hd (i : Fin 3) : J (d i) = e i := by
    change J ((OrthonormalBasis.mk hOrtho hSpan) i) = e i
    rw [OrthonormalBasis.coe_mk hOrtho hSpan]
    exact hVe i
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h := covector_sum_sq ((a p).comp J) basis3 d
    simpa only [ContinuousLinearMap.comp_apply, hd] using h
  · let T := firstTensor ℝ g A (formTensor a) hT p
    let val (v w : E3) := T ![J v,J w]
    have hTVal (t : Fin 2 → TangentSpace I₃ p) :
        T t = jetAt ℝ g A (formTensor a) 1 p t :=
      congrFun (firstTensor_full_value ℝ g A (formTensor a) hT p) t
    have hLeft (w : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ v, ℓ v = val v w := by
      refine ⟨(T.toContinuousLinearMap ![0,J w] 0).comp J, ?_⟩
      intro v
      change T (Function.update ![0,J w] 0 (J v)) = T ![J v,J w]
      congr 1
      funext k
      fin_cases k <;> simp
    have hRight (v : E3) : ∃ ℓ : E3 →L[ℝ] ℝ, ∀ w, ℓ w = val v w := by
      refine ⟨(T.toContinuousLinearMap ![J v,0] 1).comp J, ?_⟩
      intro w
      change T (Function.update ![J v,0] 1 (J w)) = T ![J v,J w]
      congr 1
      funext k
      fin_cases k <;> simp
    have hFrame : (∑ i : Fin 3, ∑ j : Fin 3, val (basis3 i) (basis3 j) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3, val (d i) (d j) ^ 2 := by
      calc
        _ = ∑ i : Fin 3, ∑ j : Fin 3, val (basis3 i) (d j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          obtain ⟨ℓ, hℓ⟩ := hRight (basis3 i)
          simpa only [hℓ] using covector_sum_sq ℓ basis3 d
        _ = ∑ j : Fin 3, ∑ i : Fin 3, val (basis3 i) (d j) ^ 2 := Finset.sum_comm
        _ = ∑ j : Fin 3, ∑ i : Fin 3, val (d i) (d j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          obtain ⟨ℓ, hℓ⟩ := hLeft (d j)
          simpa only [hℓ] using covector_sum_sq ℓ basis3 d
        _ = _ := Finset.sum_comm
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_prod_type]
    simpa only [val, hTVal, hd] using hFrame

private theorem measure_cover_l2 {K : Representative} {Y : Type}
    [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (n : ℕ) (Φ : E3 → S3) (ν : Measure E3) (μ : Measure (P3 K)) (V : Set (P3 K))
    (hΦ : AEMeasurable Φ ν)
    (hMap : Measure.map Φ ν = (n : ℝ≥0∞) • Measure.map (Subtype.val : P3 K → S3) (μ.restrict V))
    (H : E3 → Y) (R : P3 K → Y) (hH : AEStronglyMeasurable H ν) (hR : MemLp R 2 μ)
    (hNorm : ∀ᵐ x ∂ν, ∃ hx : Φ x ∉ range K, ‖H x‖ = ‖R ⟨Φ x,hx⟩‖) :
    MemLp H 2 ν ∧ (∫ x, ‖H x‖ ^ 2 ∂ν) = (n : ℝ) * (∫ q in V, ‖R q‖ ^ 2 ∂μ) := by
  classical
  let inc : P3 K → S3 := Subtype.val
  let N (y : S3) : Y := if hy : y ∉ range K then R ⟨y,hy⟩ else 0
  have hInc : MeasurableEmbedding inc :=
    MeasurableEmbedding.subtype_coe (complement_isOpen K).measurableSet
  have hnR : N ∘ inc = R := by
    funext p
    exact dite_eq_left p.property
  have hnLp : MemLp N 2 (Measure.map inc (μ.restrict V)) :=
    (hInc.memLp_map_measure_iff).2 (by rw [hnR]; exact MemLp.restrict V hR)
  have hnPush : MemLp N 2 (Measure.map Φ ν) := by
    rw [hMap]
    exact hnLp.smul_measure (by simp)
  have hComp := hnPush.comp_of_map hΦ
  have hNorm' : ∀ᵐ x ∂ν, ‖H x‖ = ‖(N ∘ Φ) x‖ := by
    filter_upwards [hNorm] with x hx
    obtain ⟨hp, h⟩ := hx
    change ‖H x‖ = ‖(if hy : Φ x ∉ range K then R ⟨Φ x,hy⟩ else 0)‖
    rw [dite_eq_left hp]
    exact h
  refine ⟨hComp.congr_norm hH (hNorm'.mono (fun _ hx => hx.symm)), ?_⟩
  have hnSq : AEStronglyMeasurable (fun y => ‖N y‖ ^ 2) (Measure.map Φ ν) :=
    (continuous_pow 2 : Continuous (fun z : ℝ => z ^ 2)).comp_aestronglyMeasurable
      hnPush.aestronglyMeasurable.norm
  calc
    _ = ∫ x, ‖N (Φ x)‖ ^ 2 ∂ν := integral_congr_ae (hNorm'.mono (fun _ hx => congrArg (fun z : ℝ => z ^ 2) hx))
    _ = ∫ y, ‖N y‖ ^ 2 ∂Measure.map Φ ν := (integral_map hΦ hnSq).symm
    _ = (n : ℝ) * ∫ y, ‖N y‖ ^ 2 ∂Measure.map inc (μ.restrict V) := by
      rw [hMap, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
    _ = _ := by
      rw [hInc.integral_map]
      have h : (fun q => ‖N (inc q)‖ ^ 2) = fun q => ‖R q‖ ^ 2 := by
        funext p
        rw [show N (inc p) = R p from congrFun hnR p]
      rw [h]

set_option maxHeartbeats 9000000 in
theorem the_same_original_end_scalar_core_keeps_its_actual_axis_arclength_jets :
    ExpectedWholeB2365 := by
  intro K n hn hn' P E JSpace ASource μ g D e b U₀ Φ₀ R₀ a T read0 read1 hT hLocal h0 h1
    c R hR hRInner A W V Φ U
  obtain ⟨hW, hU, hAvoid, hΦ, hGeom, hΦMeas, hMeasure, hMap⟩ :=
    the_original_end_axis_cover_has_its_actual_flat_arclength_geometry K n hn hn' c R hR hRInner
  obtain ⟨α, hα, hReadRaw⟩ := arc_scalar_pullback K n hn a hT hLocal c R hR hRInner
  have hIsom (x : E) (hx : x ∈ U) := hGeom x hx (hAvoid x hx)
  have hVal (x : E) (hx : x ∈ U) (u : E) :
      α x u = a (⟨Φ x,hAvoid x hx⟩ : P) (physicalDerivative K n c x (hAvoid x hx) u) := by
    obtain ⟨_, h⟩ := hReadRaw x hx
    exact (h u).symm
  have hJet (x : E) (hx : x ∈ U) (i j : Fin 3) :
      fderiv ℝ α x (b i) (b j) = jetAt ℝ g D T 1 (⟨Φ x,hAvoid x hx⟩ : P)
        ![physicalDerivative K n c x (hAvoid x hx) (b i),
          physicalDerivative K n c x (hAvoid x hx) (b j)] :=
    actual_arc_covariant_rows K n hn' c R a hT α hα hW hU hAvoid hΦ hIsom hVal x hx i j
  refine ⟨α, hα, ?_, ?_⟩
  · intro x hx
    exact ⟨hAvoid x hx, hVal x hx, hJet x hx⟩
  · intro ν X Y
    have hX : ContinuousOn X W := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
      exact continuousOn_pi.mpr (fun i => hα.continuousOn.clm_apply continuousOn_const)
    have hαD : ContDiffOn ℝ ∞ (fderiv ℝ α) W := hα.fderiv_of_isOpen hW (by simp)
    have hY : ContinuousOn Y W := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 => ℝ)).comp_continuousOn
      exact continuousOn_pi.mpr (fun ij =>
        (hαD.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)
    have hUae : ∀ᵐ x ∂ν, x ∈ U := by
      change ∀ᵐ x ∂((volume : Measure E).restrict W), x ∈ U
      rw [hMeasure]
      exact ae_restrict_mem hU.measurableSet
    have hSq (x : E) (hx : x ∈ U) :
        ‖X x‖ ^ 2 = ‖read0 ⟨Φ x,hAvoid x hx⟩‖ ^ 2 ∧
        ‖Y x‖ ^ 2 = ‖read1 ⟨Φ x,hAvoid x hx⟩‖ ^ 2 := by
      let p : P := ⟨Φ x,hAvoid x hx⟩
      let J := physicalDerivative K n c x (hAvoid x hx)
      have hPhys := physical_read_sq K n hn' a hT p J (hIsom x hx).1 (hIsom x hx).2
      have hXRead : X x = WithLp.toLp 2 (fun i => a p (J (b i))) :=
        congrArg (WithLp.toLp 2) (funext fun i => hVal x hx (b i))
      have hYRead : Y x = WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 =>
          jetAt ℝ g D T 1 p ![J (b ij.1),J (b ij.2)]) :=
        congrArg (WithLp.toLp 2) (funext fun ij => hJet x hx ij.1 ij.2)
      rw [hXRead, hYRead]
      exact hPhys
    have hXNorm : ∀ᵐ x ∂ν, ∃ hx : Φ x ∉ range K, ‖X x‖ = ‖read0 ⟨Φ x,hx⟩‖ :=
      hUae.mono fun x hx => ⟨hAvoid x hx, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hSq x hx).1⟩
    have hYNorm : ∀ᵐ x ∂ν, ∃ hx : Φ x ∉ range K, ‖Y x‖ = ‖read1 ⟨Φ x,hx⟩‖ :=
      hUae.mono fun x hx => ⟨hAvoid x hx, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hSq x hx).2⟩
    obtain ⟨hXLp, hXInt⟩ := measure_cover_l2 n Φ ν μ V hΦMeas hMap X read0
      (hX.aestronglyMeasurable hW.measurableSet) h0 hXNorm
    obtain ⟨hYLp, hYInt⟩ := measure_cover_l2 n Φ ν μ V hΦMeas hMap Y read1
      (hY.aestronglyMeasurable hW.measurableSet) h1 hYNorm
    exact ⟨hXLp, hYLp, hXInt, hYInt⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndScalarCoreKeepsItsActualAxisArclengthJets
