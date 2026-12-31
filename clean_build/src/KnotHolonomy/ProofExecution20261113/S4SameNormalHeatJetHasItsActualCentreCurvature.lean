import KnotHolonomy.ProofExecution20261113.S4ActualNormalHeatCurvatureInAmbientSpinGaugeFrame
import KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology BigOperators ContDiff InnerProductSpace Manifold Pointwise Matrix ComplexConjugate Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameNormalHeatJetHasItsActualCentreCurvature

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B761:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B724_AND_B732_IMPORTS"

private theorem first_slice_derivative
    {X Y V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (X × Y)} {f : X × Y → V} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x : X} {y : Y} (hxy : (x,y) ∈ U) (v : X) :
    fderiv ℝ (fun x' : X => f (x',y)) x v = fderiv ℝ f (x,y) (v,0) := by
  have hDiff : DifferentiableAt ℝ f (x,y) :=
    (hf.differentiableOn (by simp) (x,y) hxy).differentiableAt (hU.mem_nhds hxy)
  have hComp := hDiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  exact DFunLike.congr_fun hComp.fderiv v

private theorem read_in_pullback_basis
    {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (J : F ≃L[ℂ] EuclideanSpace ℂ ι) (T : F →L[ℂ] F) (S : Matrix ι ι ℂ)
    (hT : ∀ v : F, J (T v) = Matrix.toEuclideanLin S (J v)) :
    LinearMap.toMatrixAlgEquiv ((EuclideanSpace.basisFun ι ℂ).toBasis.map J.symm.toLinearEquiv)
      T.toLinearMap = S := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  have hMatrix : LinearMap.toMatrix b b (Matrix.toEuclideanLin S) = S := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  ext k l
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change b.repr (J (T (J.symm (b l)))) k = S k l
  rw [hT, J.apply_symm_apply]
  exact (LinearMap.toMatrix_apply b b _ k l).symm.trans (congrFun (congrFun hMatrix k) l)

set_option linter.unusedTactic false in
theorem the_same_radial_matrix_jet_reads_its_native_normal_curvature :
  let F₈ := EuclideanSpace ℂ (Fin 8);
  let I := (Fin 2 ⊕ Fin 2) × Fin 2;
  let H := EuclideanSpace ℂ I;
  let M := S4AmbientClifford.M;
  let K := Matrix (Fin 2) (Fin 2) ℂ;
  let W := Matrix I I ℂ;
  let b := S4StereographicMetric.basis;
  let Z := E4 × E4;
  let M₈ := F₈ →L[ℂ] F₈;
  let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
    (a : S4) (c : Bool) (r : ℝ) (Y : Set E4) (N : Z → S4),
    0 < r → IsOpen Y →
    (∀ z : Z, (N z : E5) =
      Real.cos ‖z.1‖ • ((S4StereographicMetric.sphereMap c z.2 : S4) : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
  let Ω := Metric.ball (0 : E4) r ×ˢ Y;
    ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  let nD := fun (i : Fin 4) (z : Z) =>
    fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (b i);
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
  let γG := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A a (N z) (tN i z);
  let dG := fun (i : Fin 4) (f : Z → K) (z : Z) =>
    fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (b i);
  let FG := fun (i j : Fin 4) (z : Z) =>
    dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z;
  let Λmat := fun (i : Fin 4) (z : Z) => Matrix.kronecker
    (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
      Matrix.kronecker (1 : M) (γG i z);
  let Cmat := fun (i : Fin 4) (z : Z) => S4NativeClifford.nativeClifford (N z) (tN i z);
    (∀ i, ContDiffOn ℝ ∞ (γG i) Ω) →
  ∀ (Γ : Fin 4 → Z → M₈) (J : Z → F₈ →L[ℂ] H),
    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) → ContDiffOn ℝ ∞ J Ω →
    (∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
      (fderiv ℝ J z (b i, (0 : E4))) v + Matrix.toEuclideanLin (Λmat i z) (J z v) = J z (Γ i z v)) →
  let d := fun (i : Fin 4) (Q : Z → M₈) (z : Z) => fderiv ℝ Q z (b i, (0 : E4));
  let ΩΓ := fun (i j : Fin 4) (z : Z) =>
    d i (Γ j) z - d j (Γ i) z + Γ i z * Γ j z - Γ j z * Γ i z;
  let Ωphys := fun (i j : Fin 4) (z : Z) =>
    (if i = j then (0 : W) else (-1 / 2 : ℂ) • Matrix.kronecker (Cmat i z * Cmat j z) (1 : K)) +
      Matrix.kronecker (1 : M) (FG i j z);
  ∀ y ∈ Y, ∀ (Jy : F₈ ≃L[ℂ] H), Jy.toContinuousLinearMap = J (0,y) →
    let readMat := fun (T : M₈) => LinearMap.toMatrixAlgEquiv (hBasis.map Jy.symm.toLinearEquiv) T.toLinearMap;
    ∀ i j : Fin 4, readMat (ΩΓ i j (0,y)) = Ωphys i j (0,y) := by
  intro F₈ I H M K W b Z M₈ hBasis E A a c r Y N hr hY hN Ω hNSmooth
    nD tN γG dG FG Λmat Cmat hγG Γ J hΓ hJ hCompat d ΩΓ Ωphys y hy Jy hJy readMat i j
  let O := Metric.ball (0 : E4) r
  let q : E4 → S4 := fun x => N (x,y)
  have hO : IsOpen O := Metric.isOpen_ball
  have hΩ : IsOpen Ω := hO.prod hY
  have h0 : (0 : E4) ∈ O := Metric.mem_ball_self hr
  have hSlice : MapsTo (fun x : E4 => (x,y)) O Ω := fun _ hx => ⟨hx, hy⟩
  have hSmoothSlice : ContDiff ℝ ∞ (fun x : E4 => (x,y)) := contDiff_id.prodMk contDiff_const
  have hq : ContDiffOn ℝ ∞ (fun x : E4 => (q x : E5)) O :=
    hNSmooth.comp hSmoothSlice.contDiffOn hSlice
  have hγSlice (k : Fin 4) : ContDiffOn ℝ ∞ (fun x : E4 => γG k (x,y)) O :=
    (hγG k).comp hSmoothSlice.contDiffOn hSlice
  have hΓSlice (k : Fin 4) : ContDiffOn ℝ ∞ (fun x : E4 => Γ k (x,y)) O :=
    (hΓ k).comp hSmoothSlice.contDiffOn hSlice
  have hJSlice : ContDiffOn ℝ ∞ (fun x : E4 => J (x,y)) O :=
    hJ.comp hSmoothSlice.contDiffOn hSlice
  have hCompatSlice (k : Fin 4) (x : E4) (hx : x ∈ O) (v : F₈) :
      (fderiv ℝ (fun x' : E4 => J (x',y)) x (b k)) v +
        Matrix.toEuclideanLin (Λmat k (x,y)) (J (x,y) v) = J (x,y) (Γ k (x,y) v) := by
    rw [first_slice_derivative hΩ hJ (hSlice hx)]
    exact hCompat (x,y) (hSlice hx) k v
  run_tac do liftM (recordBoundary "LITERAL_FIRST_SLOT_AND_CONNECTION_IDENTITY")
  obtain ⟨B, hColumn, _, hRound⟩ :=
    (S4SameNormalCenterIdentityHeatTrace.same_normal_center_has_its_original_identity_heat_trace
      E A a c y N hN).2.2.1
  have hCentre (k l : Fin 4) :
      S4StereographicMetric.roundInner (q 0) (tN k (0,y)) (tN l (0,y)) =
        if k = l then 1 else 0 := by
    have hBasisValue (m : Fin 4) : B m = tN m (0,y) := hColumn m
    calc
      _ = S4StereographicMetric.roundInner (q 0) (B k) (B l) :=
        congrArg₂ (S4StereographicMetric.roundInner (q 0))
          (hBasisValue k).symm (hBasisValue l).symm
      _ = _ := hRound k l
  have hNormal :=
    S4ActualNormalHeatCurvatureInAmbientSpinGaugeFrame.the_same_actual_normal_curvature_has_its_spin_and_fundamental_blocks
      E A a O q hO hq hγSlice
        (fun k x => Γ k (x,y)) (fun x => J (x,y)) hΓSlice hJSlice hCompatSlice
  have hCentreTransport (v : F₈) :
      J (0,y) (ΩΓ i j (0,y) v) =
        Matrix.toEuclideanLin (Ωphys i j (0,y)) (J (0,y) v) := by
    have hValue := (hNormal.1 0 h0 i j).2.2.2.2 v
    rw [hNormal.2 0 h0 hCentre i j] at hValue
    change J (0,y)
      ((fderiv ℝ (fun x : E4 => Γ j (x,y)) 0 (b i) -
        fderiv ℝ (fun x : E4 => Γ i (x,y)) 0 (b j) +
        Γ i (0,y) * Γ j (0,y) - Γ j (0,y) * Γ i (0,y)) v) = _ at hValue
    rw [first_slice_derivative hΩ (hΓ j) (hSlice h0),
      first_slice_derivative hΩ (hΓ i) (hSlice h0)] at hValue
    exact hValue
  run_tac do liftM (recordBoundary "SAME_CENTRE_ORTHONORMAL_FRAME_AND_NATIVE_CURVATURE")
  apply read_in_pullback_basis Jy (ΩΓ i j (0,y)) (Ωphys i j (0,y))
  intro v
  change Jy.toContinuousLinearMap (ΩΓ i j (0,y) v) =
    Matrix.toEuclideanLin (Ωphys i j (0,y)) (Jy.toContinuousLinearMap v)
  rw [hJy]
  exact hCentreTransport v

run_cmd recordBoundary "ACTUAL_PULLBACK_BASIS_MATRIX"

end KnotHolonomy.ProofExecution20261113.S4SameNormalHeatJetHasItsActualCentreCurvature
