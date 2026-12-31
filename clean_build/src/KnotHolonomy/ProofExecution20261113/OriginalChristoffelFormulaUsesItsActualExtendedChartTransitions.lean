import KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas

noncomputable section

open Set Filter Function Topology Manifold Bundle Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped Manifold ContDiff BigOperators Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalChristoffelFormulaUsesItsActualExtendedChartTransitions

universe u

def ExpectedWholeB2341 : Prop :=
  ∀ (d : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
    (g : SmoothMetric (n := d) M) (a b q : M),
    let ea := extChartAt (𝓡 d) a
    let eb := extChartAt (𝓡 d) b
    q ∈ ea.source → q ∈ eb.source →
    let x := ea q
    let y := eb q
    let F := eb ∘ ea.symm
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    let jRow := fun z (r i : Fin d) => fderiv ℝ F z (e i) r
    let J : Matrix (Fin d) (Fin d) ℝ := jRow x
    let H := fun (r i j : Fin d) => fderiv ℝ (fun z => jRow z r j) x (e i)
    IsUnit J.det ∧
    (∀ (i j : Fin d), CovariantSobolev.chartMetric g a x i j =
      ∑ r : Fin d, ∑ s : Fin d, J r i * CovariantSobolev.chartMetric g b y r s * J s j) ∧
    ∀ (r i j : Fin d),
      (∑ k : Fin d, J r k * CovariantSobolev.christoffel g a x k i j) =
        H r i j + ∑ u' : Fin d, ∑ v' : Fin d,
          CovariantSobolev.christoffel g b y r u' v' * J u' i * J v' j

open KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold (𝓡 d) ∞ M]

local notation "𝓘ₘ" => 𝓡 d
local notation "I₀" => 𝓘(ℝ, Model d)
local notation "frameBasis" => EuclideanSpace.basisFun (Fin d) ℝ

private def chartOverlap (a b : M) : Set (Model d) :=
  (extChartAt 𝓘ₘ a).target ∩ (extChartAt 𝓘ₘ a).symm ⁻¹' (extChartAt 𝓘ₘ b).source

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartOverlap_open (a b : M) : IsOpen (chartOverlap (d := d) a b) :=
  (continuousOn_extChartAt_symm (I := 𝓘ₘ) a).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := 𝓘ₘ) a) (isOpen_extChartAt_source (I := 𝓘ₘ) b)

private theorem contMDiffAt_chartInverse (a : M) {z : Model d}
    (hz : z ∈ (extChartAt 𝓘ₘ a).target) :
    ContMDiffAt I₀ 𝓘ₘ ∞ (extChartAt 𝓘ₘ a).symm z :=
  (contMDiffWithinAt_extChartAt_symm_target a hz).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)

private theorem contDiffAt_transition (a b : M) {z : Model d} (hz : z ∈ chartOverlap a b) :
    ContDiffAt ℝ ∞ ((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z := by
  have hb : (extChartAt 𝓘ₘ a).symm z ∈ (chartAt (Model d) b).source := by
    rw [← extChartAt_source 𝓘ₘ b]
    exact hz.2
  exact ((contMDiffAt_extChartAt' (I := 𝓘ₘ) (x := b) hb).comp z
    (contMDiffAt_chartInverse a hz.1)).contDiffAt

private theorem range_model : range 𝓘ₘ = (univ : Set (Model d)) :=
  ModelWithCorners.range_eq_univ 𝓘ₘ

private theorem mfderiv_chartInverse_invertible (a : M) {z : Model d}
    (hz : z ∈ (extChartAt 𝓘ₘ a).target) :
    (mfderiv I₀ 𝓘ₘ (extChartAt 𝓘ₘ a).symm z).IsInvertible := by
  simpa only [range_model, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘ₘ) (x := a) hz

private theorem transition_fderiv (a b : M) {z : Model d} (hz : z ∈ chartOverlap a b) :
    fderiv ℝ ((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z =
      (mfderiv 𝓘ₘ I₀ (extChartAt 𝓘ₘ b) ((extChartAt 𝓘ₘ a).symm z)) ∘L
        (mfderiv I₀ 𝓘ₘ (extChartAt 𝓘ₘ a).symm z) := by
  have hb : (extChartAt 𝓘ₘ a).symm z ∈ (chartAt (Model d) b).source := by
    rw [← extChartAt_source 𝓘ₘ b]
    exact hz.2
  have h := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓘ₘ) hb)
    ((contMDiffAt_chartInverse a hz.1).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact h

private theorem sum_model_basis (v : Model d) :
    (∑ r : Fin d, v r • frameBasis r) = v := by
  simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v

private def inverseFrameMap (a : M) (z : Model d) :
    Model d →L[ℝ] TangentSpace 𝓘ₘ ((extChartAt 𝓘ₘ a).symm z) :=
  mfderiv I₀ 𝓘ₘ (extChartAt 𝓘ₘ a).symm z

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartFrame_eq_inverseFrameMap (a : M) (z : Model d) (i : Fin d) :
    chartFrame a z i = inverseFrameMap a z (frameBasis i) := rfl

private theorem chartFrame_transition (a b : M) {z : Model d}
    (hz : z ∈ chartOverlap a b) (i : Fin d) :
    chartFrame a z i =
      ∑ r : Fin d, fderiv ℝ ((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z (frameBasis i) r •
        chartFrame b (((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z) r := by
  let q := (extChartAt 𝓘ₘ a).symm z
  let F := (extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm
  let v : Model d := fderiv ℝ F z (frameBasis i)
  have hinverse := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝓘ₘ) (x := b) (y := q) hz.2
  rw [range_model, mfderivWithin_univ] at hinverse
  simp only [chartFrame_eq_inverseFrameMap]
  change inverseFrameMap a z (frameBasis i) =
    ∑ r : Fin d, v r • inverseFrameMap b (F z) (frameBasis r)
  simp_rw [← (inverseFrameMap b (F z)).map_smul]
  rw [← map_sum (inverseFrameMap b (F z)), sum_model_basis]
  dsimp only [v, inverseFrameMap]
  rw [show fderiv ℝ F z = _ from transition_fderiv a b hz]
  exact (congrArg (fun L : TangentSpace 𝓘ₘ q →L[ℝ] TangentSpace 𝓘ₘ q =>
    L (mfderiv I₀ 𝓘ₘ (extChartAt 𝓘ₘ a).symm z (frameBasis i))) hinverse).symm

private theorem evaluate_frame_sums {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (s t : Fin d → ℝ) (v w : Fin d → V) :
    B (∑ r : Fin d, s r • v r) (∑ r : Fin d, t r • w r) =
      ∑ r : Fin d, ∑ j : Fin d, s r * B (v r) (w j) * t j := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem chartMetric_on_overlap (g : SmoothMetric (n := d) M) (a b : M)
    {z : Model d} (hz : z ∈ chartOverlap a b) (i j : Fin d) :
    CovariantSobolev.chartMetric g a z i j =
      ∑ r : Fin d, ∑ s : Fin d,
        fderiv ℝ ((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z (frameBasis i) r *
        CovariantSobolev.chartMetric g b (((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z) r s *
        fderiv ℝ ((extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm) z (frameBasis j) s := by
  let q := (extChartAt 𝓘ₘ a).symm z
  let F := (extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm
  have hq : (extChartAt 𝓘ₘ b).symm (F z) = q := (extChartAt 𝓘ₘ b).left_inv hz.2
  unfold CovariantSobolev.chartMetric
  rw [chartFrame_transition a b hz i, chartFrame_transition a b hz j]
  have hB : (g.tensor ((extChartAt 𝓘ₘ b).symm (F z)) : Model d →L[ℝ] Model d →L[ℝ] ℝ) =
      g.tensor q := by
    exact congrArg (β := Model d →L[ℝ] Model d →L[ℝ] ℝ) (fun p : M => g.tensor p) hq
  change _ = ∑ r : Fin d, ∑ s : Fin d, fderiv ℝ F z (frameBasis i) r *
    (g.tensor ((extChartAt 𝓘ₘ b).symm (F z)) : Model d →L[ℝ] Model d →L[ℝ] ℝ)
      (chartFrame b (F z) r) (chartFrame b (F z) s) * fderiv ℝ F z (frameBasis j) s
  rw [hB]
  exact evaluate_frame_sums (g.tensor q) _ _ (chartFrame b (F z)) (chartFrame b (F z))

private theorem derivative_matrix_isUnit (L : Model d →L[ℝ] Model d)
    (hL : Function.Injective L) :
    IsUnit (Matrix.of (fun r i : Fin d => L (frameBasis i) r)).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have read (v : Fin d → ℝ) (r : Fin d) :
      ((Matrix.of (fun r i : Fin d => L (frameBasis i) r)) *ᵥ v) r =
        L (WithLp.toLp 2 v) r := by
    rw [← sum_model_basis (WithLp.toLp 2 v), map_sum]
    change (∑ i : Fin d, L (frameBasis i) r * v i) =
      (∑ i : Fin d, L ((WithLp.toLp 2 v) i • frameBasis i)).ofLp r
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  intro v w eq
  have h : WithLp.toLp 2 v = WithLp.toLp 2 w := hL (by
    ext r
    exact (read v r).symm.trans ((congrFun eq r).trans (read w r)))
  exact (WithLp.toLp_injective 2) h

private theorem chartMetric_isUnit (g : SmoothMetric (n := d) M) (a : M)
    {z : Model d} (hz : z ∈ (extChartAt 𝓘ₘ a).target) :
    IsUnit (CovariantSobolev.chartMetric g a z).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.PosDef.isUnit
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    change (starRingEnd ℝ) (CovariantSobolev.chartMetric g a z j i) =
      CovariantSobolev.chartMetric g a z i j
    simp only [starRingEnd_apply, star_trivial]
    exact g.symmetric _ _ _
  · intro v hv
    let L := inverseFrameMap a z
    let w : Model d := WithLp.toLp 2 v
    let B := g.tensor ((extChartAt 𝓘ₘ a).symm z)
    have hL : Function.Injective L := by
      obtain ⟨E, hE⟩ := mfderiv_chartInverse_invertible a hz
      change Function.Injective (mfderiv I₀ 𝓘ₘ (extChartAt 𝓘ₘ a).symm z)
      rw [← hE]
      exact E.injective
    have hw : w ≠ 0 := fun h => hv (WithLp.toLp_injective 2 h)
    have hLw : L w ≠ 0 := fun h => hw (hL (h.trans L.map_zero.symm))
    have hsum : L w = ∑ r : Fin d, v r • chartFrame a z r := by
      rw [← sum_model_basis w, map_sum]
      simp only [map_smul, chartFrame_eq_inverseFrameMap, L, w]
    have heval := evaluate_frame_sums B v v (chartFrame a z) (chartFrame a z)
    rw [← hsum] at heval
    have hgram : star v ⬝ᵥ (CovariantSobolev.chartMetric g a z *ᵥ v) =
        ∑ r : Fin d, ∑ j : Fin d, v r * B (chartFrame a z r) (chartFrame a z j) * v j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
        CovariantSobolev.chartMetric, B, mul_assoc]
    rw [hgram, ← heval]
    exact g.positive _ _ hLw
private def transitionRows (F : Model d → Model d) (z : Model d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun r i => fderiv ℝ F z (frameBasis i) r

private def transitionHessian (F : Model d → Model d) (x : Model d) (r i j : Fin d) : ℝ :=
  fderiv ℝ (fun z => transitionRows F z r j) x (frameBasis i)

private def chartFirstDerivatives (g : SmoothMetric (n := d) M) (a : M) (z : Model d) :
    Fin d → Matrix (Fin d) (Fin d) ℝ :=
  fun k i j => fderiv ℝ (fun w => CovariantSobolev.chartMetric g a w i j) z (frameBasis k)

private def readDerivative (r j : Fin d) : (Model d →L[ℝ] Model d) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin d => ℝ) (𝕜 := ℝ) r).comp (ContinuousLinearMap.apply ℝ (Model d) (frameBasis j))

private theorem transitionRows_hasFDerivAt {F : Model d → Model d} {x : Model d}
    (hF : ContDiffAt ℝ ∞ F x) (r j : Fin d) :
    HasFDerivAt (fun z => transitionRows F z r j)
      ((readDerivative r j).comp (fderiv ℝ (fderiv ℝ F) x)) x :=
  (readDerivative r j).hasFDerivAt.comp x
    ((hF.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt

private theorem transitionHessian_symmetric {F : Model d → Model d} {x : Model d}
    (hF : ContDiffAt ℝ ∞ F x) (r i j : Fin d) :
    transitionHessian F x r i j = transitionHessian F x r j i := by
  unfold transitionHessian
  rw [(transitionRows_hasFDerivAt hF r j).fderiv, (transitionRows_hasFDerivAt hF r i).fderiv]
  exact congrArg (fun v : Model d => v r) (hF.isSymmSndFDerivAt (by simp) (frameBasis i) (frameBasis j))

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartMetric_symmetric (g : SmoothMetric (n := d) M) (a : M)
    (z : Model d) (i j : Fin d) :
    CovariantSobolev.chartMetric g a z i j = CovariantSobolev.chartMetric g a z j i :=
  g.symmetric _ _ _

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartFirstDerivatives_symmetric (g : SmoothMetric (n := d) M) (a : M)
    (z : Model d) (k i j : Fin d) :
    chartFirstDerivatives g a z k i j = chartFirstDerivatives g a z k j i := by
  have h : (fun w => CovariantSobolev.chartMetric g a w i j) =
      (fun w => CovariantSobolev.chartMetric g a w j i) :=
    funext fun w => chartMetric_symmetric g a w i j
  unfold chartFirstDerivatives
  rw [h]

omit [IsManifold (𝓡 d) ∞ M] in
private theorem chartMetric_differentiableAt (g : SmoothMetric (n := d) M) (a : M)
    {z : Model d} (hz : z ∈ (extChartAt 𝓘ₘ a).target) (i j : Fin d) :
    DifferentiableAt ℝ (fun w => CovariantSobolev.chartMetric g a w i j) z := by
  have hSmooth := (g.coefficients_smooth a i j z hz).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓘ₘ) a).mem_nhds hz)
  exact hSmooth.differentiableAt (by simp)

private theorem chartFirstDerivatives_transition (g : SmoothMetric (n := d) M) (a b : M)
    {x : Model d} (hx : x ∈ chartOverlap a b) (k i j : Fin d) :
    let F := (extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm
    let J := transitionRows F x
    let H := transitionHessian F x
    let h := CovariantSobolev.chartMetric g b (F x)
    let dh := chartFirstDerivatives g b (F x)
    chartFirstDerivatives g a x k i j =
      (∑ p : Fin d, ∑ q : Fin d, (H p k i * h p q * J q j + J p i * h p q * H q k j)) +
      ∑ p : Fin d, ∑ q : Fin d, ∑ r : Fin d, J p i * J q j * J r k * dh r p q := by
  let F := (extChartAt 𝓘ₘ b) ∘ (extChartAt 𝓘ₘ a).symm
  let J := transitionRows F x
  let H := transitionHessian F x
  let h := CovariantSobolev.chartMetric g b (F x)
  let dh := chartFirstDerivatives g b (F x)
  let B := fun w p q => CovariantSobolev.chartMetric g b w p q
  let C := fun w p q => B (F w) p q
  let row := fun w p q => transitionRows F w p q
  let summand := fun w p q => row w p i * C w p q * row w q j
  have hF := contDiffAt_transition a b hx
  have hF' := hF.differentiableAt (by simp)
  have hy : F x ∈ (extChartAt 𝓘ₘ b).target := (extChartAt 𝓘ₘ b).map_source hx.2
  have hdB (p q : Fin d) : DifferentiableAt ℝ (fun w => B w p q) (F x) :=
    chartMetric_differentiableAt g b hy p q
  have hdC (p q : Fin d) : DifferentiableAt ℝ (fun w => C w p q) x :=
    (hdB p q).comp x hF'
  have hdRow (p q : Fin d) : DifferentiableAt ℝ (fun w => row w p q) x :=
    (transitionRows_hasFDerivAt hF p q).differentiableAt
  have hdSummand (p q : Fin d) : DifferentiableAt ℝ (fun w => summand w p q) x :=
    ((hdRow p i).mul (hdC p q)).mul (hdRow q j)
  have hchain (p q : Fin d) : fderiv ℝ (fun w => C w p q) x (frameBasis k) =
      ∑ r : Fin d, J r k * dh r p q := by
    change fderiv ℝ ((fun w => B w p q) ∘ F) x (frameBasis k) = _
    rw [fderiv_comp x (hdB p q) hF']
    change fderiv ℝ (fun w => B w p q) (F x) (fderiv ℝ F x (frameBasis k)) = _
    rw [← sum_model_basis (fderiv ℝ F x (frameBasis k)), map_sum]
    simp only [map_smul, smul_eq_mul, J, transitionRows, dh, B, chartFirstDerivatives]
  have hproduct (p q : Fin d) :
      fderiv ℝ (fun w => summand w p q) x (frameBasis k) =
        (H p k i * h p q * J q j + J p i * h p q * H q k j) +
        ∑ r : Fin d, J p i * J q j * J r k * dh r p q := by
    unfold summand
    rw [fderiv_fun_mul (c := fun w => row w p i * C w p q) ((hdRow p i).mul (hdC p q)) (hdRow q j),
      fderiv_fun_mul (hdRow p i) (hdC p q)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hchain p q]
    change (J p i * h p q) * H q k j + J q j *
        (J p i * (∑ r : Fin d, J r k * dh r p q) + h p q * H p k i) = _
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    calc
      _ = (H p k i * h p q * J q j + J p i * h p q * H q k j) +
          ∑ r : Fin d, J q j * (J p i * (J r k * dh r p q)) := by ring
      _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
  have hmetric :
      (fun z => CovariantSobolev.chartMetric g a z i j) =ᶠ[𝓝 x]
        (fun z => ∑ p : Fin d, ∑ q : Fin d, summand z p q) := by
    filter_upwards [(chartOverlap_open a b).mem_nhds hx] with z hz
    exact chartMetric_on_overlap g a b hz i j
  change fderiv ℝ (fun z => CovariantSobolev.chartMetric g a z i j) x (frameBasis k) = _
  rw [hmetric.fderiv_eq]
  rw [fderiv_fun_sum (fun p _ => DifferentiableAt.fun_sum (fun q _ => hdSummand p q))]
  simp only [_root_.sum_apply]
  calc
    _ = ∑ p : Fin d, ∑ q : Fin d, fderiv ℝ (fun w => summand w p q) x (frameBasis k) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [fderiv_fun_sum (fun q _ => hdSummand p q), _root_.sum_apply]
    _ = _ := by
      simp only [hproduct, Finset.sum_add_distrib, H, h, J, dh, F]

theorem the_original_christoffel_formula_uses_its_actual_extended_chart_transitions :
    ExpectedWholeB2341.{u} := by
  intro d M _ _ _ g a b q
  dsimp only
  intro ha hb
  let ea := extChartAt (𝓡 d) a
  let eb := extChartAt (𝓡 d) b
  let x := ea q
  let y := eb q
  let F := eb ∘ ea.symm
  have hq : ea.symm x = q := ea.left_inv ha
  have hy : F x = y := congrArg eb hq
  have hx : x ∈ chartOverlap a b :=
    ⟨ea.map_source ha, show ea.symm x ∈ eb.source by rw [hq]; exact hb⟩
  have hF := contDiffAt_transition a b hx
  have hJ : IsUnit (transitionRows F x).det := by
    apply derivative_matrix_isUnit (fderiv ℝ F x)
    have h := (isInvertible_mfderiv_extChartAt (I := 𝓡 d) (x := b) hx.2).comp
      (mfderiv_chartInverse_invertible a hx.1)
    rw [← transition_fderiv a b hx] at h
    obtain ⟨E, hE⟩ := h
    rw [← hE]
    exact E.injective
  have hmetric (i j : Fin d) : CovariantSobolev.chartMetric g a x i j =
      ∑ p : Fin d, ∑ q : Fin d, transitionRows F x p i *
        CovariantSobolev.chartMetric g b y p q * transitionRows F x q j := by
    have h := chartMetric_on_overlap g a b hx i j
    change _ = ∑ p : Fin d, ∑ q : Fin d, transitionRows F x p i *
      CovariantSobolev.chartMetric g b (F x) p q * transitionRows F x q j at h
    simpa only [hy] using h
  refine ⟨hJ, hmetric, ?_⟩
  intro r i j
  simp only [original_christoffel_eq_rows]
  apply christoffelRows_coordinate_change d
    (CovariantSobolev.chartMetric g a x) (CovariantSobolev.chartMetric g b y)
    (transitionRows F x) (chartFirstDerivatives g a x) (chartFirstDerivatives g b y)
    (transitionHessian F x)
    (chartMetric_isUnit g a hx.1) (chartMetric_isUnit g b (eb.map_source hb))
    hJ (chartMetric_symmetric g b y) (chartFirstDerivatives_symmetric g b y)
    (transitionHessian_symmetric hF) hmetric
  intro k p q
  have hFxy : ((extChartAt (𝓡 d) b) ∘ (extChartAt (𝓡 d) a).symm) x = y := hy
  simpa only [hFxy] using chartFirstDerivatives_transition g a b hx k p q

end KnotHolonomy.ProofExecution20261113.OriginalChristoffelFormulaUsesItsActualExtendedChartTransitions
