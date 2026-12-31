import KnotHolonomy.FullContracts20261013.CovariantSobolev
import KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeChartFrame
import KnotHolonomy.ProofExecution20261113.FiniteTensoriality

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {p : ℕ}

/-- Finite-coordinate interpolation of the actual first jet, using the actual
native tangent trivialization. Its equality with the complete jet function and
independence of smooth local extensions remain proof obligations. -/
def firstTensor (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (_hT : SmoothTensor F T) (q : M) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) => TangentSpace (𝓡 n) q) F :=
  ∑ β : Fin (p + 1) → Fin n,
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (p + 1)) ℝ).compContinuousLinearMap
      (fun i => ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord (β i)).toContinuousLinearMap.comp
        (tangentCoordinates q).toContinuousLinearMap)).smulRight
      (jetAt F g A T 1 q (fun i => tangentFrame q (β i)))


open KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- Actual chart components of a smooth tensor define smooth local sections. -/
theorem chartComponent_smoothAt
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (hT : SmoothTensor F T) (q : M) (β : Fin p → Fin n) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, T x (fun j => nativeChartCoordinateField (𝓡 n) q
        (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)⟩ :
          TotalSpace F (Bundle.Trivial M F))) q := by
  let e := extChartAt (𝓡 n) q
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hz : e q ∈ e.target := e.map_source hq
  have hc := (original_smooth_iff_chart F T).mp hT q β
  have hc' := (hc (e q) hz).contDiffAt ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz)
  have he : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e q :=
    contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model n) q)
  have hf := hc'.contMDiffAt.comp q he
  have hlocal : (fun x => T x (fun j => nativeChartCoordinateField (𝓡 n) q
      (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)) =ᶠ[nhds q]
      (fun x => T (e.symm (e x)) (fun j => chartFrame q (e x) (β j))) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) q).mem_nhds hq] with x hx
    have hxe : e x ∈ e.target := e.map_source hx
    have hleft : e.symm (e x) = x := e.left_inv hx
    have hv : (fun j => nativeChartCoordinateField (𝓡 n) q
        (EuclideanSpace.basisFun (Fin n) ℝ (β j)) (e.symm (e x))) =
        (fun j => chartFrame q (e x) (β j)) := by
      funext j
      exact nativeChartCoordinateField_inverseChart (𝓡 n) q _ hxe
    have ht := congrArg (T (e.symm (e x))) hv
    calc
      T x (fun j => nativeChartCoordinateField (𝓡 n) q
          (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x) =
          T (e.symm (e x)) (fun j => nativeChartCoordinateField (𝓡 n) q
          (EuclideanSpace.basisFun (Fin n) ℝ (β j)) (e.symm (e x))) := by
            conv_lhs => rw [← hleft]
      _ = T (e.symm (e x)) (fun j => chartFrame q (e x) (β j)) := ht
  have hs : ContMDiffAt (𝓡 n) 𝓘(ℝ, F) ∞
      (fun x => T x (fun j => nativeChartCoordinateField (𝓡 n) q
        (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)) q :=
    hf.congr_of_eventuallyEq hlocal
  rw [Bundle.contMDiffAt_section (IB := 𝓡 n) (E := Bundle.Trivial M F) q]
  simpa [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization,
    Bundle.Trivial.homeomorphProd, TotalSpace.toProd] using hs

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CHART_COMPONENT_NOT_PASS"
/-- The original chart push-forward of a differentiable local vector field is differentiable. -/
theorem chartVector_differentiableAt (q : M) (Y : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q) :
    DifferentiableAt ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q) := by
  let e := extChartAt (𝓡 n) q
  let Z := VectorField.mpullbackWithin 𝓘(ℝ, Model n) (𝓡 n) e.symm Y (Set.range (𝓡 n))
  have hZ : DifferentiableAt ℝ Z (e q) := by
    have h := hY.mdifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_vectorField
      (s := Set.univ)
    have h' := h.differentiableAt (by simp)
    simpa only [Z, e] using h'
  have hz : e q ∈ e.target := e.map_source (mem_extChartAt_source q)
  apply hZ.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz] with z hz'
  dsimp only [Z, VectorField.mpullbackWithin_apply, chartVector]
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hz'
  symm
  apply hi.inverse_apply_eq.mpr
  symm
  have hc := congrArg (fun f => f (Y (e.symm z)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz')
  change (mfderivWithin 𝓘(ℝ, Model n) (𝓡 n) e.symm (Set.range (𝓡 n)) z)
    ((mfderiv (𝓡 n) 𝓘(ℝ, Model n) e (e.symm z)) (Y (e.symm z))) = Y (e.symm z)
  dsimp only [e] at hc ⊢
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
  convert! hc using 1

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CHART_VECTOR_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- The original chart push-forward respects pointwise scalar multiplication. -/
theorem chartVector_smul (q : M) (f : M → ℝ)
    (Y : VectorField (n := n) (M := M)) :
    chartVector q (f • Y) = fun z => f ((extChartAt (𝓡 n) q).symm z) • chartVector q Y z := by
  funext z
  simp [chartVector]

/-- An actual differentiable scalar section has differentiable chart coordinates. -/
theorem chartScalar_differentiableAt (q : M) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q) :
    DifferentiableAt ℝ (fun z => f ((extChartAt (𝓡 n) q).symm z))
      ((extChartAt (𝓡 n) q) q) := by
  let e := extChartAt (𝓡 n) q
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hz : e q ∈ e.target := e.map_source hq
  have he : ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ e.symm (e q) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q (e q) hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz)
  have hf' : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f (e.symm (e q)) := by
    simpa only [e, extChartAt_to_inv] using hf
  exact (hf'.comp (e q) (he.mdifferentiableAt (by simp))).differentiableAt

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CHART_SCALAR_NOT_PASS"
/-- The actual chart frame reconstructs every vector on the chart target. -/
theorem chartFrame_reconstruct (q : M) (Y : VectorField (n := n) (M := M))
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    (∑ i : Fin n, (chartVector q Y z) i • chartFrame q z i) =
      Y ((extChartAt (𝓡 n) q).symm z) := by
  let e := extChartAt (𝓡 n) q
  let w := chartVector q Y z
  have hb := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  simp only [EuclideanSpace.basisFun_repr] at hb
  have hm := congrArg (fun v =>
    (mfderiv 𝓘(ℝ, Model n) (𝓡 n) e.symm z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hb
  have hc := congrArg (fun f => f (Y (e.symm z)))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hc
  simp only [map_sum, map_smul] at hm
  unfold chartFrame
  convert! hm.trans hc using 1

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CHART_FRAME_NOT_PASS"
/-- The scalar chart derivative is the original manifold derivative in the
actual pushed-forward direction. -/
theorem chartScalar_directional (q : M) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (X : VectorField (n := n) (M := M)) :
    (fderiv ℝ (fun z => f ((extChartAt (𝓡 n) q).symm z))
      ((extChartAt (𝓡 n) q) q)) (chartVector q X ((extChartAt (𝓡 n) q) q)) =
      (mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q) := by
  let e := extChartAt (𝓡 n) q
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hz : e q ∈ e.target := e.map_source hq
  have he : MDifferentiableAt 𝓘(ℝ, Model n) (𝓡 n) e.symm (e q) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) q (e q) hz).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hz)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f (e.symm (e q)) := by
    simpa only [e, extChartAt_to_inv] using hf
  have hchain := mfderiv_comp_apply (e q) hf' he (chartVector q X (e q))
  have hback := congrArg (fun L => L (X (e.symm (e q))))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hz)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hback
  have hb : (mfderiv (𝓡 n) 𝓘(ℝ) f (e.symm (e q)))
      ((mfderiv 𝓘(ℝ, Model n) (𝓡 n) e.symm (e q)) (chartVector q X (e q))) =
      (mfderiv (𝓡 n) 𝓘(ℝ) f (e.symm (e q))) (X (e.symm (e q))) := by
    have h := congrArg (mfderiv (𝓡 n) 𝓘(ℝ) f (e.symm (e q))) hback
    dsimp only [e, chartVector]
    dsimp only [e] at h
    convert! h using 1
  have hresult := hchain.trans hb
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at hresult
  dsimp only [e] at hresult
  rw [extChartAt_to_inv] at hresult
  convert! hresult using 1

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:DIRECTION_NOT_PASS"
/-- Product rule for the derivative term in the original LC formula. -/
theorem chartVector_fderiv_smul (q : M) (f : M → ℝ)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Y X : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q) (out : Fin n) :
    (fderiv ℝ (chartVector q (f • Y)) ((extChartAt (𝓡 n) q) q)
      (chartVector q X ((extChartAt (𝓡 n) q) q))) out =
    f q * (fderiv ℝ (chartVector q Y) ((extChartAt (𝓡 n) q) q)
      (chartVector q X ((extChartAt (𝓡 n) q) q))) out +
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q)) ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))) *
      (chartVector q Y ((extChartAt (𝓡 n) q) q)) out := by
  rw [chartVector_smul, fderiv_fun_smul (chartScalar_differentiableAt q f hf)
    (chartVector_differentiableAt q Y hY)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, PiLp.add_apply,
    smul_eq_mul, extChartAt_to_inv, chartScalar_directional q f hf X]
  rfl

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:VECTOR_PRODUCT_NOT_PASS"
/-- The original LC formula satisfies the scalar Leibniz rule at the point. -/
theorem leviCivitaFormula_smul (g : SmoothMetric (n := n) M) (q : M)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Y X : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q) :
    leviCivitaFormula g (f • Y) X q =
      f q • leviCivitaFormula g Y X q +
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
        ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))) • Y q := by
  let z := (extChartAt (𝓡 n) q) q
  have hz : z ∈ (extChartAt (𝓡 n) q).target :=
    (extChartAt (𝓡 n) q).map_source (mem_extChartAt_source q)
  have hframe : (∑ i : Fin n, (chartVector q Y z) i • chartFrame q z i) = Y q := by
    have h := chartFrame_reconstruct q Y z hz
    dsimp only [z] at h ⊢
    convert! h using 1
    convert! congrArg (fun x => (Y x : Model n)) (extChartAt_to_inv (I := 𝓡 n) q).symm using 1
  have hg (out : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * (chartVector q X z) i * (f q * (chartVector q Y z) j)) =
      f q * (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * (chartVector q X z) i * (chartVector q Y z) j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  dsimp only [leviCivitaFormula]
  simp only [chartVector_fderiv_smul q f hf Y X hY]
  simp only [chartVector_smul, extChartAt_to_inv, PiLp.smul_apply, smul_eq_mul]
  rw [← hframe]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro out _
  dsimp only [z] at hg ⊢
  simp only [smul_smul, ← add_smul]
  rw [hg out]
  congr 1
  ring

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:LC_LEIBNIZ_NOT_PASS"
/-- Each actual chart coefficient of a differentiable vector field is differentiable. -/
theorem chartVector_coeff_mdifferentiableAt (q : M)
    (Y : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q) (i : Fin n) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ)
      (fun x => (chartVector q Y ((extChartAt (𝓡 n) q) x)) i) q := by
  have hv : DifferentiableAt ℝ (fun z => (chartVector q Y z) i)
      ((extChartAt (𝓡 n) q) q) := by
    exact (PiLp.proj 2 (fun _ : Fin n => ℝ) i).differentiableAt.comp _
      (chartVector_differentiableAt q Y hY)
  have he : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) q) q :=
    mdifferentiableAt_extChartAt (mem_chart_source (Model n) q)
  exact hv.comp_mdifferentiableAt he

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:VECTOR_COEFF_NOT_PASS"
/-- Each field expands in the actual smooth coordinate frame near the point. -/
theorem nativeFrame_eventually_reconstruct (q : M)
    (Y : VectorField (n := n) (M := M)) :
    (fun x => Y x) =ᶠ[nhds q]
      (fun x => ∑ i : Fin n, (chartVector q Y ((extChartAt (𝓡 n) q) x)) i •
        nativeChartCoordinateField (𝓡 n) q (EuclideanSpace.basisFun (Fin n) ℝ i) x) := by
  let e := extChartAt (𝓡 n) q
  have hq : q ∈ e.source := mem_extChartAt_source q
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) q).mem_nhds hq] with x hx
  have hz : e x ∈ e.target := e.map_source hx
  have hleft : e.symm (e x) = x := e.left_inv hx
  have hv : (fun i : Fin n => nativeChartCoordinateField (𝓡 n) q
      (EuclideanSpace.basisFun (Fin n) ℝ i) (e.symm (e x))) =
      (fun i => chartFrame q (e x) i) := by
    funext i
    exact nativeChartCoordinateField_inverseChart (𝓡 n) q _ hz
  have hsum := congrArg (fun fields : Fin n → TangentSpace (𝓡 n) (e.symm (e x)) =>
    ∑ i : Fin n, (chartVector q Y (e x)) i • fields i) hv
  have hframe := chartFrame_reconstruct q Y (e x) hz
  have h := hsum.trans hframe
  rw [hleft] at h
  exact h.symm

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:FIELD_EXPANSION_NOT_PASS"
/-- The actual tensor evaluation has the finite local coordinate expansion. -/
theorem tensorEvaluation_eventually (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) :
    (fun x => T x (fun j => Y j x)) =ᶠ[nhds q]
      (fun x => ∑ β : Fin p → Fin n,
        (∏ j : Fin p, (chartVector q (Y j) ((extChartAt (𝓡 n) q) x)) (β j)) •
          T x (fun j => nativeChartCoordinateField (𝓡 n) q
            (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)) := by
  have h : ∀ᶠ x in nhds q, ∀ j : Fin p,
      Y j x = ∑ i : Fin n, (chartVector q (Y j) ((extChartAt (𝓡 n) q) x)) i •
        nativeChartCoordinateField (𝓡 n) q (EuclideanSpace.basisFun (Fin n) ℝ i) x :=
    Filter.eventually_all.mpr (fun j => nativeFrame_eventually_reconstruct q (Y j))
  filter_upwards [h] with x hx
  have he : (fun j => Y j x) = (fun j => ∑ i : Fin n,
      (chartVector q (Y j) ((extChartAt (𝓡 n) q) x)) i •
        nativeChartCoordinateField (𝓡 n) q (EuclideanSpace.basisFun (Fin n) ℝ i) x) :=
    funext hx
  rw [he]
  change (T x).toMultilinearMap (fun j => ∑ i : Fin n,
      (chartVector q (Y j) ((extChartAt (𝓡 n) q) x)) i •
        nativeChartCoordinateField (𝓡 n) q (EuclideanSpace.basisFun (Fin n) ℝ i) x) = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro β _
  exact (T x).toMultilinearMap.map_smul_univ _ _

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:TENSOR_EXPANSION_NOT_PASS"
/-- Evaluating an original smooth tensor on locally differentiable fields
produces an actually differentiable section of the original trivial bundle. -/
theorem tensorEvaluation_mdifferentiableAt
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M))
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, T x (fun j => Y j x)⟩ : TotalSpace F (Bundle.Trivial M F))) q := by
  let c (β : Fin p → Fin n) (x : M) :=
    ∏ j : Fin p, (chartVector q (Y j) ((extChartAt (𝓡 n) q) x)) (β j)
  let s (β : Fin p → Fin n) (x : M) :=
    T x (fun j => nativeChartCoordinateField (𝓡 n) q
      (EuclideanSpace.basisFun (Fin n) ℝ (β j)) x)
  have hc (β : Fin p → Fin n) : MDifferentiableAt (𝓡 n) 𝓘(ℝ) (c β) q := by
    have heq : c β = ∏ j : Fin p, (fun x =>
        (chartVector q (Y j) ((extChartAt (𝓡 n) q) x)) (β j)) := by
      funext x
      simp only [c, Finset.prod_apply]
    rw [heq]
    exact MDifferentiableAt.prod (t := Finset.univ)
      (fun j _ => chartVector_coeff_mdifferentiableAt q (Y j) (hY j) (β j))
  have hs (β : Fin p → Fin n) :
      MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
        (fun x => (⟨x, s β x⟩ : TotalSpace F (Bundle.Trivial M F))) q :=
    (chartComponent_smoothAt F T hT q β).mdifferentiableAt (by simp)
  have hsum : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F))
      (fun x => (⟨x, ∑ β : Fin p → Fin n, c β x • s β x⟩ :
        TotalSpace F (Bundle.Trivial M F))) q := by
    apply MDifferentiableAt.sum_section
    intro β _
    exact (hc β).smul_section (hs β)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [tensorEvaluation_eventually F T q Y] with x hx
  exact congrArg (fun a : F => (⟨x, a⟩ : TotalSpace F (Bundle.Trivial M F))) hx

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:EVALUATION_MDIFF_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- The original chart push-forward respects vector-field addition. -/
theorem chartVector_add (q : M) (Y Z : VectorField (n := n) (M := M)) :
    chartVector q (Y + Z) = chartVector q Y + chartVector q Z := by
  funext z
  dsimp only [chartVector, Pi.add_apply]
  rw [map_add, map_add]

/-- The original LC expression is additive in its differentiated field. -/
theorem leviCivitaFormula_add (g : SmoothMetric (n := n) M) (q : M)
    (Y Z X : VectorField (n := n) (M := M))
    (hY : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) q)
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    leviCivitaFormula g (Y + Z) X q =
      leviCivitaFormula g Y X q + leviCivitaFormula g Z X q := by
  let z := (extChartAt (𝓡 n) q) q
  have hd (out : Fin n) :
      (fderiv ℝ (chartVector q (Y + Z)) z (chartVector q X z)) out =
      (fderiv ℝ (chartVector q Y) z (chartVector q X z)) out +
      (fderiv ℝ (chartVector q Z) z (chartVector q X z)) out := by
    rw [chartVector_add, fderiv_add (chartVector_differentiableAt q Y hY)
      (chartVector_differentiableAt q Z hZ)]
    simp only [add_apply, PiLp.add_apply, z]
  have hg (out : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j * (chartVector q X z) i *
        ((chartVector q Y z) j + (chartVector q Z z) j)) =
      (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j * (chartVector q X z) i *
        (chartVector q Y z) j) +
      (∑ i : Fin n, ∑ j : Fin n, christoffel g q z out i j * (chartVector q X z) i *
        (chartVector q Z z) j) := by
    simp only [mul_add, Finset.sum_add_distrib]
  dsimp only [z] at hd hg
  dsimp only [leviCivitaFormula]
  simp only [hd]
  simp only [chartVector_add, Pi.add_apply, PiLp.add_apply, hg]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro out _
  rw [← add_smul]
  congr 1
  abel

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:LC_ADD_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- Exact section-level scalar linearity in one original tensor slot. -/
theorem tensorEvaluation_update_smul
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (f : M → ℝ) (Z : VectorField (n := n) (M := M)) :
    (fun x => T x (fun j => (Function.update Y i (f • Z)) j x)) =
      f • (fun x => T x (fun j => (Function.update Y i Z) j x)) := by
  funext x
  have h1 : (fun j => (Function.update Y i (f • Z)) j x) =
      Function.update (fun j => Y j x) i (f x • Z x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have h2 : (fun j => (Function.update Y i Z) j x) =
      Function.update (fun j => Y j x) i (Z x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  change T x _ = f x • T x _
  rw [h1, h2, ContinuousMultilinearMap.map_update_smul]

omit [IsManifold (𝓡 n) ∞ M] in
/-- Exact section-level additivity in one original tensor slot. -/
theorem tensorEvaluation_update_add
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (Z W : VectorField (n := n) (M := M)) :
    (fun x => T x (fun j => (Function.update Y i (Z + W)) j x)) =
      (fun x => T x (fun j => (Function.update Y i Z) j x)) +
      (fun x => T x (fun j => (Function.update Y i W) j x)) := by
  funext x
  have h1 : (fun j => (Function.update Y i (Z + W)) j x) =
      Function.update (fun j => Y j x) i (Z x + W x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have h2 : (fun j => (Function.update Y i Z) j x) =
      Function.update (fun j => Y j x) i (Z x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  have h3 : (fun j => (Function.update Y i W) j x) =
      Function.update (fun j => Y j x) i (W x) := by
    funext j
    by_cases hj : j = i <;> simp [hj, Function.update]
  change T x _ = T x _ + T x _
  rw [h1, h2, h3, ContinuousMultilinearMap.map_update_add]

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:SLOT_LINEARITY_NOT_PASS"
/-- Actual coefficient-connection Leibniz rule in an old tensor slot. -/
theorem connectionEvaluation_update_smul
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Z X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    A (fun x => T x (fun j => (Function.update Y i (f • Z)) j x)) q (X q) =
      f q • A (fun x => T x (fun j => (Function.update Y i Z) j x)) q (X q) +
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
        ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))) •
          T q (fun j => (Function.update Y i Z) j q) := by
  have hσ := tensorEvaluation_mdifferentiableAt F T hT q (Function.update Y i Z) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hZ
    · simpa [Function.update, hj] using hY j)
  rw [tensorEvaluation_update_smul F T Y i f Z,
    A.isCovariantDerivativeOnUniv.leibniz hσ hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, mvfderiv]
  rfl

/-- Actual coefficient-connection additivity in an old tensor slot. -/
theorem connectionEvaluation_update_add
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (Z W X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) q) :
    A (fun x => T x (fun j => (Function.update Y i (Z + W)) j x)) q (X q) =
      A (fun x => T x (fun j => (Function.update Y i Z) j x)) q (X q) +
      A (fun x => T x (fun j => (Function.update Y i W) j x)) q (X q) := by
  have hσ := tensorEvaluation_mdifferentiableAt F T hT q (Function.update Y i Z) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hZ
    · simpa [Function.update, hj] using hY j)
  have hτ := tensorEvaluation_mdifferentiableAt F T hT q (Function.update Y i W) (by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hW
    · simpa [Function.update, hj] using hY j)
  rw [tensorEvaluation_update_add F T Y i Z W,
    A.isCovariantDerivativeOnUniv.add hσ hτ]
  simp only [add_apply]

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CONNECTION_SLOT_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- The finite correction sum has exactly one scalar-derivative term. -/
theorem correction_scale_algebra (q : M)
    (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) F)
    (v w : Fin p → TangentSpace (𝓡 n) q) (i : Fin p) (a b : ℝ) :
    (∑ j : Fin p, t (Function.update (Function.update v i (a • v i)) j
      (if j = i then a • w j + b • v i else w j))) =
      a • (∑ j : Fin p, t (Function.update v j (w j))) + b • t v := by
  classical
  have hterm (j : Fin p) :
      t (Function.update (Function.update v i (a • v i)) j
        (if j = i then a • w j + b • v i else w j)) =
        a • t (Function.update v j (w j)) + if j = i then b • t v else 0 := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true, Function.update_idem, ContinuousMultilinearMap.map_update_add,
        ContinuousMultilinearMap.map_update_smul, Function.update_eq_self]
    · simp only [hj, ite_false, add_zero]
      rw [Function.update_comm (Ne.symm hj), ContinuousMultilinearMap.map_update_smul]
      congr 1
      have hv : (Function.update v j (w j)) i = v i := by simp [Function.update, Ne.symm hj]
      rw [← hv, Function.update_eq_self]
  calc
    _ = ∑ j : Fin p, (a • t (Function.update v j (w j)) + if j = i then b • t v else 0) := by
      exact Finset.sum_congr rfl (fun j _ => hterm j)
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CORRECTION_ALGEBRA_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- Additivity of the finite correction sum in a single differentiated slot. -/
theorem correction_add_algebra (q : M)
    (t : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) F)
    (v w : Fin p → TangentSpace (𝓡 n) q) (i : Fin p)
    (u k : TangentSpace (𝓡 n) q) :
    (∑ j : Fin p, t (Function.update (Function.update v i (v i + u)) j
      (if j = i then w j + k else w j))) =
    (∑ j : Fin p, t (Function.update v j (w j))) +
    (∑ j : Fin p, t (Function.update (Function.update v i u) j
      (if j = i then k else w j))) := by
  classical
  have hterm (j : Fin p) :
      t (Function.update (Function.update v i (v i + u)) j
        (if j = i then w j + k else w j)) =
      t (Function.update v j (w j)) +
      t (Function.update (Function.update v i u) j (if j = i then k else w j)) := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true, Function.update_idem, ContinuousMultilinearMap.map_update_add]
    · simp only [hj, ite_false]
      rw [Function.update_comm (Ne.symm hj), ContinuousMultilinearMap.map_update_add]
      have hv : (Function.update v j (w j)) i = v i := by simp [Function.update, Ne.symm hj]
      rw [← hv, Function.update_eq_self, Function.update_comm (Ne.symm hj)]
  calc
    _ = ∑ j : Fin p, (t (Function.update v j (w j)) +
        t (Function.update (Function.update v i u) j (if j = i then k else w j))) := by
      exact Finset.sum_congr rfl (fun j _ => hterm j)
    _ = _ := Finset.sum_add_distrib

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CORRECTION_ADD_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- Evaluating an updated family of fields is the corresponding fiber update. -/
theorem update_evaluate (Y : Fin p → VectorField (n := n) (M := M))
    (j : Fin p) (Z : VectorField (n := n) (M := M)) (q : M) :
    (fun k => (Function.update Y j Z) k q) =
      Function.update (fun k => Y k q) j (Z q) := by
  funext k
  by_cases hk : k = j <;> simp [Function.update, hk]

/-- The original LC correction sum produces the one required Leibniz term. -/
theorem correction_update_smul (g : SmoothMetric (n := n) M) (q : M)
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Z X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (f • Z)) j
      (leviCivitaFormula g ((Function.update Y i (f • Z)) j) X)) k q)) =
    f q • (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i Z) j
      (leviCivitaFormula g ((Function.update Y i Z) j) X)) k q)) +
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
      ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))) •
      T q (fun k => (Function.update Y i Z) k q) := by
  classical
  let v : Fin p → TangentSpace (𝓡 n) q := fun j => (Function.update Y i Z) j q
  let w : Fin p → TangentSpace (𝓡 n) q := fun j =>
    leviCivitaFormula g ((Function.update Y i Z) j) X q
  let d : ℝ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f q))
    ((mfderiv (𝓡 n) 𝓘(ℝ) f q) (X q))
  have hv : (fun j => (Function.update Y i (f • Z)) j q) =
      Function.update v i (f q • v i) := by
    funext j
    by_cases hj : j = i <;> simp [v, Function.update, hj]
  have hw (j : Fin p) :
      leviCivitaFormula g ((Function.update Y i (f • Z)) j) X q =
        if j = i then f q • w j + d • v i else w j := by
    by_cases hj : j = i
    · subst j
      simpa [v, w, d, Function.update] using leviCivitaFormula_smul g q f hf Z X hZ
    · simp [w, Function.update, hj]
  have hs : (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (f • Z)) j
      (leviCivitaFormula g ((Function.update Y i (f • Z)) j) X)) k q)) =
      ∑ j : Fin p, T q (Function.update (Function.update v i (f q • v i)) j
        (if j = i then f q • w j + d • v i else w j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate, hv, hw]
  rw [hs, correction_scale_algebra F q (T q) v w i (f q) d]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [update_evaluate]

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CORRECTION_ACTUAL_SMUL_NOT_PASS"
/-- The actual LC correction sum is additive in one differentiated slot. -/
theorem correction_update_add (g : SmoothMetric (n := n) M) (q : M)
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (Z W X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) q) :
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (Z + W)) j
      (leviCivitaFormula g ((Function.update Y i (Z + W)) j) X)) k q)) =
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i Z) j
      (leviCivitaFormula g ((Function.update Y i Z) j) X)) k q)) +
    (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i W) j
      (leviCivitaFormula g ((Function.update Y i W) j) X)) k q)) := by
  classical
  let v : Fin p → TangentSpace (𝓡 n) q := fun j => (Function.update Y i Z) j q
  let w : Fin p → TangentSpace (𝓡 n) q := fun j =>
    leviCivitaFormula g ((Function.update Y i Z) j) X q
  have hv : (fun j => (Function.update Y i (Z + W)) j q) =
      Function.update v i (v i + W q) := by
    funext j
    by_cases hj : j = i <;> simp [v, Function.update, hj]
  have hw (j : Fin p) :
      leviCivitaFormula g ((Function.update Y i (Z + W)) j) X q =
        if j = i then w j + leviCivitaFormula g W X q else w j := by
    by_cases hj : j = i
    · subst j
      simpa [w, Function.update] using leviCivitaFormula_add g q Z W X hZ hW
    · simp [w, Function.update, hj]
  have hvW : (fun j => (Function.update Y i W) j q) = Function.update v i (W q) := by
    funext j
    by_cases hj : j = i <;> simp [v, Function.update, hj]
  have hwW (j : Fin p) : leviCivitaFormula g ((Function.update Y i W) j) X q =
      if j = i then leviCivitaFormula g W X q else w j := by
    by_cases hj : j = i <;> simp [w, Function.update, hj]
  have hs : (∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i (Z + W)) j
      (leviCivitaFormula g ((Function.update Y i (Z + W)) j) X)) k q)) =
      ∑ j : Fin p, T q (Function.update (Function.update v i (v i + W q)) j
        (if j = i then w j + leviCivitaFormula g W X q else w j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate, hv, hw]
  have hsZ : (∑ j : Fin p, T q (Function.update v j (w j))) =
      ∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i Z) j
        (leviCivitaFormula g ((Function.update Y i Z) j) X)) k q) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate]
  have hsW : (∑ j : Fin p, T q (Function.update (Function.update v i (W q)) j
      (if j = i then leviCivitaFormula g W X q else w j))) =
      ∑ j : Fin p, T q (fun k => (Function.update (Function.update Y i W) j
        (leviCivitaFormula g ((Function.update Y i W) j) X)) k q) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [update_evaluate, hvW, hwW]
  rw [hs, correction_add_algebra F q (T q) v w i (W q) (leviCivitaFormula g W X q), hsZ, hsW]

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:CORRECTION_ACTUAL_ADD_NOT_PASS"
/-- The original first step, with its derivative direction and old slots separated. -/
def firstStep (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (X : VectorField (n := n) (M := M))
    (Y : Fin p → VectorField (n := n) (M := M)) (q : M) : F :=
  A (fun x => T x (fun j => Y j x)) q (X q) -
    ∑ j : Fin p, T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) X)) k q)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The separated expression is exactly the original step, not a replacement formula. -/
theorem covariantStep_eq_firstStep (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (X : Fin (p + 1) → VectorField (n := n) (M := M)) (q : M) :
    covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q =
      firstStep F g A T (X 0) (fun j => X j.succ) q := rfl

/-- The literal induced first step is scalar-linear in each old slot at q. -/
theorem firstStep_update_smul (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (f : M → ℝ) (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ) f q)
    (Z X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q) :
    firstStep F g A T X (Function.update Y i (f • Z)) q =
      f q • firstStep F g A T X (Function.update Y i Z) q := by
  unfold firstStep
  rw [connectionEvaluation_update_smul F A T hT q Y i hY f hf Z X hZ,
    correction_update_smul F g q T Y i f hf Z X hZ]
  rw [smul_sub]
  abel

/-- The literal induced first step is additive in each old slot at q. -/
theorem firstStep_update_add (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (Z W X : VectorField (n := n) (M := M))
    (hZ : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 n) M)) q)
    (hW : MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) q) :
    firstStep F g A T X (Function.update Y i (Z + W)) q =
      firstStep F g A T X (Function.update Y i Z) q +
      firstStep F g A T X (Function.update Y i W) q := by
  unfold firstStep
  rw [connectionEvaluation_update_add F A T hT q Y i hY Z W X hZ hW,
    correction_update_add F g q T Y i Z W X hZ hW]
  abel

/-- Tensoriality in each old slot is supplied by the original A and LC formula. -/
theorem firstStep_oldSlot_tensorialAt (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) (i : Fin p)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y j x⟩ : TangentBundle (𝓡 n) M)) q)
    (X : VectorField (n := n) (M := M)) :
    TensorialAt (𝓡 n) (Model n)
      (fun Z => firstStep F g A T X (Function.update Y i Z) q) q where
  smul := fun hf hZ => firstStep_update_smul F g A T hT q Y i hY _ hf _ X hZ
  add := fun hZ hW => firstStep_update_add F g A T hT q Y i hY _ _ X hZ hW

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:ACTUAL_OLD_TENSORIAL_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- The original LC formula is scalar-linear in its derivative direction. -/
theorem leviCivitaFormula_direction_smul (g : SmoothMetric (n := n) M) (q : M)
    (f : M → ℝ) (Y X : VectorField (n := n) (M := M)) :
    leviCivitaFormula g Y (f • X) q = f q • leviCivitaFormula g Y X q := by
  let z := (extChartAt (𝓡 n) q) q
  have hg (out : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * (f q * (chartVector q X z) i) * (chartVector q Y z) j) =
      f q * (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * (chartVector q X z) i * (chartVector q Y z) j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  dsimp only [z] at hg
  dsimp only [leviCivitaFormula]
  simp only [chartVector_smul, extChartAt_to_inv, map_smul, PiLp.smul_apply, smul_eq_mul, hg]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro out _
  rw [smul_smul]
  congr 1
  ring

omit [IsManifold (𝓡 n) ∞ M] in
/-- The original LC formula is additive in its derivative direction. -/
theorem leviCivitaFormula_direction_add (g : SmoothMetric (n := n) M) (q : M)
    (Y X W : VectorField (n := n) (M := M)) :
    leviCivitaFormula g Y (X + W) q =
      leviCivitaFormula g Y X q + leviCivitaFormula g Y W q := by
  let z := (extChartAt (𝓡 n) q) q
  have hg (out : Fin n) :
      (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * ((chartVector q X z) i + (chartVector q W z) i) *
          (chartVector q Y z) j) =
      (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * (chartVector q X z) i * (chartVector q Y z) j) +
      (∑ i : Fin n, ∑ j : Fin n,
        christoffel g q z out i j * (chartVector q W z) i * (chartVector q Y z) j) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  dsimp only [z] at hg
  dsimp only [leviCivitaFormula]
  simp only [chartVector_add, Pi.add_apply, map_add, PiLp.add_apply, hg]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro out _
  rw [← add_smul]
  congr 1
  abel

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:LC_DIRECTION_NOT_PASS"
omit [IsManifold (𝓡 n) ∞ M] in
/-- The literal first step is scalar-linear in its direction field. -/
theorem firstStep_direction_smul (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M))
    (f : M → ℝ) (X : VectorField (n := n) (M := M)) :
    firstStep F g A T (f • X) Y q = f q • firstStep F g A T X Y q := by
  have hc (j : Fin p) :
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) (f • X))) k q) =
      f q • T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) X)) k q) := by
    rw [update_evaluate, leviCivitaFormula_direction_smul,
      ContinuousMultilinearMap.map_update_smul, ← update_evaluate]
  unfold firstStep
  simp only [hc, ← Finset.smul_sum, smul_sub]
  congr 1
  change (A (fun x => T x (fun j => Y j x)) q) (f q • X q) = _
  exact map_smul (A (fun x => T x (fun j => Y j x)) q) (f q) (X q)

omit [IsManifold (𝓡 n) ∞ M] in
/-- The literal first step is additive in its direction field. -/
theorem firstStep_direction_add (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M))
    (X W : VectorField (n := n) (M := M)) :
    firstStep F g A T (X + W) Y q = firstStep F g A T X Y q + firstStep F g A T W Y q := by
  have hc (j : Fin p) :
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) (X + W))) k q) =
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) X)) k q) +
      T q (fun k => (Function.update Y j (leviCivitaFormula g (Y j) W)) k q) := by
    rw [update_evaluate, leviCivitaFormula_direction_add,
      ContinuousMultilinearMap.map_update_add, ← update_evaluate, ← update_evaluate]
  unfold firstStep
  simp only [Pi.add_apply, map_add, hc, Finset.sum_add_distrib]
  abel

/-- Tensoriality in the direction slot follows from the actual linear maps. -/
theorem firstStep_direction_tensorialAt (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p)
    (q : M) (Y : Fin p → VectorField (n := n) (M := M)) :
    TensorialAt (𝓡 n) (Model n) (fun X => firstStep F g A T X Y q) q where
  smul := fun _ _ => firstStep_direction_smul F g A T q Y _ _
  add := fun _ _ => firstStep_direction_add F g A T q Y _ _

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:DIRECTION_TENSORIAL_NOT_PASS"

/-- Every actual slot of the literal original first step is tensorial at q. -/
theorem covariantStep_separately_tensorial (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T)
    (q : M) :
    FiniteTensoriality.SeparatelyTensorial q
      (fun X => covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q) := by
  intro X hX i
  cases i using Fin.cases with
  | zero =>
    have heq : (fun Z => covariantStep F g A p (fun Y x => T x (fun j => Y j x))
        (Function.update X 0 Z) q) =
        (fun Z => firstStep F g A T Z (fun j => X j.succ) q) := by
      funext Z
      rw [covariantStep_eq_firstStep]
      simp
    rw [heq]
    exact firstStep_direction_tensorialAt F g A T q (fun j => X j.succ)
  | succ i =>
    have heq : (fun Z => covariantStep F g A p (fun Y x => T x (fun j => Y j x))
        (Function.update X i.succ Z) q) =
        (fun Z => firstStep F g A T (X 0) (Function.update (fun j => X j.succ) i Z) q) := by
      funext Z
      rw [covariantStep_eq_firstStep]
      simp only [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · have hsucc : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective p h)
        simp [Function.update, hj, hsucc]
    rw [heq]
    exact firstStep_oldSlot_tensorialAt F g A T hT q (fun j => X j.succ) i
      (fun j => hX j.succ) (X 0)

/-- The actual tensor interpolation is the verified finite tensoriality construction. -/
theorem firstTensor_eq_pointTensor (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T) (q : M) :
    firstTensor F g A T hT q = FiniteTensoriality.pointTensor q
      (fun X => covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q) := by
  rfl

/-- The entire function is literally the original first jet. -/
theorem firstTensor_full_value (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T) (q : M) :
    ⇑(firstTensor F g A T hT q) = fun v => jetAt F g A T 1 q v := by
  rw [firstTensor_eq_pointTensor]
  convert! FiniteTensoriality.pointTensor_full_value q
    (fun X => covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q)
    (covariantStep_separately_tensorial F g A T hT q) using 1

/-- Every locally smooth family evaluates the literal original first step. -/
theorem covariantStep_eq_firstTensor (g : SmoothMetric (n := n) M)
    (A : CovariantDerivative (𝓡 n) F (Bundle.Trivial M F))
    (T : Tensor (n := n) (V := Bundle.Trivial M F) p) (hT : SmoothTensor F T) (q : M)
    (X : Fin (p + 1) → VectorField (n := n) (M := M))
    (hX : ∀ i, ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q =
      firstTensor F g A T hT q (fun i => X i q) := by
  rw [firstTensor_eq_pointTensor]
  exact (FiniteTensoriality.pointTensor_apply q
    (fun X => covariantStep F g A p (fun Y x => T x (fun j => Y j x)) X q)
    (covariantStep_separately_tensorial F g A T hT q) X
    (fun i => (hX i).mdifferentiableAt (by simp))).symm

run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:FULL_CONTRACT_DRAFT_NOT_PASS"
-- Full contract is a draft until guarded verification passes.
-- Registered mutable draft; full contract remains unproved and NOT_PASS.
end KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
run_cmd Lean.logInfo "FIRST_COVARIANT_TENSOR:SOURCE_EOF_NOT_PASS"
