import KnotHolonomy.ProofExecution20261113.S4SameSpectralTraceInActualLocalTensorFrames
import KnotHolonomy.ProofExecution20261113.S4NativeSpinLift

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualTwistedSpinGaugeActionReadInItsHeatFrame

universe u

private def recordBoundary (phase : String) : IO Unit := do
  let message := "B749:" ++ phase ++ ":NOT_PASS"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_959c0e500573_B749_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem matrix_entry_in_euclidean_basis
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℂ) (i j : ι) :
    Matrix.toEuclideanLin S (EuclideanSpace.basisFun ι ℂ j) i = S i j := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  have h : LinearMap.toMatrix b b (Matrix.toEuclideanLin S) = S := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  exact (LinearMap.toMatrix_apply b b _ i j).symm.trans (congrFun (congrFun h i) j)

private theorem tensor_basis_kronecker
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Matrix ι ι ℂ) (F : Matrix κ κ ℂ) (x : EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ κ) :
    let bS := (EuclideanSpace.basisFun ι ℂ).toBasis
    let bF := (EuclideanSpace.basisFun κ ℂ).toBasis
    let h := (EuclideanSpace.basisFun (ι × κ) ℂ).toBasis
    let r := (bS.tensorProduct bF).equiv h (Equiv.refl (ι × κ))
    r (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin F) x) =
      Matrix.toEuclideanLin (Matrix.kronecker S F) (r x) := by
  intro bS bF h r
  let b := bS.tensorProduct bF
  have hr (z : EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ κ) (i : ι × κ) : r z i = b.repr z i := by
    change h.repr (r z) i = b.repr z i
    simp [r, Basis.equiv, b]
  have hMap : r.toLinearMap.comp (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin F)) =
      (Matrix.toEuclideanLin (Matrix.kronecker S F)).comp r.toLinearMap := by
    apply b.ext
    rintro ⟨j,k⟩
    apply (WithLp.ofLp_injective 2)
    funext ik
    obtain ⟨i,l⟩ := ik
    change r (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin F) (b (j,k))) (i,l) =
      Matrix.toEuclideanLin (Matrix.kronecker S F) (r (b (j,k))) (i,l)
    rw [hr, show r (b (j,k)) = h (j,k) from b.equiv_apply (j,k) h (Equiv.refl _)]
    rw [show b (j,k) = bS j ⊗ₜ[ℂ] bF k from Basis.tensorProduct_apply bS bF j k]
    rw [TensorProduct.map_tmul]
    change (bS.tensorProduct bF).repr
        (Matrix.toEuclideanLin S (bS j) ⊗ₜ[ℂ] Matrix.toEuclideanLin F (bF k)) (i,l) = _
    rw [Basis.tensorProduct_repr_tmul_apply]
    change (Matrix.toEuclideanLin F (EuclideanSpace.basisFun κ ℂ k) l) *
      (Matrix.toEuclideanLin S (EuclideanSpace.basisFun ι ℂ j) i) =
        Matrix.toEuclideanLin (Matrix.kronecker S F) (EuclideanSpace.basisFun (ι × κ) ℂ (j,k)) (i,l)
    rw [matrix_entry_in_euclidean_basis, matrix_entry_in_euclidean_basis, matrix_entry_in_euclidean_basis,
      mul_comm]
    rfl
  exact congrArg (fun L => L x) hMap

private theorem read_standard_matrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (L : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis L) =
      L := by
  change Matrix.toEuclideanLin
    (LinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
      (EuclideanSpace.basisFun ι ℂ).toBasis L) = L
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

private theorem tensor_read_commutes
    {S X Y F : Type*} [AddCommGroup S] [Module ℂ S]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup F] [Module ℂ F]
    (ιx : X →ₗ[ℂ] S) (ιy : Y →ₗ[ℂ] S) (spin : S →ₗ[ℂ] S)
    {Fx Fy : Type*} [AddCommGroup Fx] [Module ℂ Fx] [AddCommGroup Fy] [Module ℂ Fy]
    (readX : Fx →ₗ[ℂ] F) (readY : Fy →ₗ[ℂ] F) (gauge : F →ₗ[ℂ] F)
    (lift : X →ₗ[ℂ] Y) (d : Fx →ₗ[ℂ] Fy) (action : X ⊗[ℂ] Fx →ₗ[ℂ] Y ⊗[ℂ] Fy)
    (hSpin : ∀ v, ιy (lift v) = spin (ιx v))
    (hGauge : ∀ s, readY (d s) = gauge (readX s))
    (hAction : ∀ v s, action (v ⊗ₜ[ℂ] s) = lift v ⊗ₜ[ℂ] d s)
    (z : X ⊗[ℂ] Fx) :
    TensorProduct.map ιy readY (action z) =
      TensorProduct.map spin gauge (TensorProduct.map ιx readX z) := by
  have h : (TensorProduct.map ιy readY).comp action =
      (TensorProduct.map spin gauge).comp (TensorProduct.map ιx readX) := by
    apply TensorProduct.ext'
    intro v s
    simp only [LinearMap.comp_apply, hAction, TensorProduct.map_tmul, hSpin, hGauge]
  exact DFunLike.congr_fun h z

run_cmd recordBoundary "STANDARD_KRONECKER_AND_TENSOR_READ"

set_option linter.style.haveILetI false in
theorem the_same_actual_fibre_lift_is_the_twisted_heat_matrix :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b x : S4StereographicMetric.S4) (θ : ℝ),
  let y := RoundS4CyclicGeometry.sphereRotate θ x;
  x ∈ S4LocalTwistedCharts.plusBase E a b →
  x ∈ S4LocalTwistedCharts.minusBase E a b →
  y ∈ S4LocalTwistedCharts.plusBase E a b →
  y ∈ S4LocalTwistedCharts.minusBase E a b →
let B := Fin 2 × Fin 2;
let I := (Fin 2 ⊕ Fin 2) × Fin 2;
let C := EuclideanSpace ℂ B;
let Pair := WithLp 2 (C × C);
let F₈ := EuclideanSpace ℂ (Fin 8);
let H := EuclideanSpace ℂ I;
let W := Matrix I I ℂ;
let idx : B ⊕ B ≃ Fin 8 := (Fintype.equivFin (B ⊕ B)).trans
  (Equiv.cast (congrArg Fin (by decide : Fintype.card (B ⊕ B) = 8)));
let Xi : Pair ≃ₗᵢ[ℂ] F₈ :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : B ⊕ B => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ idx);
let e := S4LocalTwistedCharts.fundamentalChart E b;
let V := H4 ⊗[ℂ] ASDSectors.SU2Model;
let tBasis : Basis I ℂ V := (EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
let rT : V ≃ₗ[ℂ] H := tBasis.equiv hBasis (Equiv.refl I);
let eP := fun p : S4StereographicMetric.S4 =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype
    (e.continuousLinearMapAt ℂ p).toLinearMap;
let eM := fun p : S4StereographicMetric.S4 =>
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype
    (e.continuousLinearMapAt ℂ p).toLinearMap;
let cp := fun (p : S4StereographicMetric.S4) (j : B) =>
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let cm := fun (p : S4StereographicMetric.S4) (j : B) =>
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let unP := fun (p : S4StereographicMetric.S4) (z : C) => ∑ j : B, z j • cp p j;
let unM := fun (p : S4StereographicMetric.S4) (z : C) => ∑ j : B, z j • cm p j;
let grade := fun p : S4StereographicMetric.S4 =>
  Matrix.kronecker (S4AmbientClifford.G (p : E5)) (1 : Matrix (Fin 2) (Fin 2) ℂ);
∃ J : S4StereographicMetric.S4 → F₈ ≃ₗ[ℂ] H,
  (∀ p ∈ ({x,y} : Set S4StereographicMetric.S4), ∀ z w : C,
    J p (Xi (WithLp.toLp 2 (z,w))) =
      rT (eP p (unP p z) + eM p (unM p w))) ∧
  ∀ (n : ℕ),
  let Ca := EuclideanSpace ℂ (Fin n);
  let Fa := EuclideanSpace ℂ (Fin (n+n));
  ∀ (IP : (p : S4StereographicMetric.S4) → TwistedPlus E p →ₗᵢ[ℂ] Ca)
    (IM : (p : S4StereographicMetric.S4) → TwistedMinus E p →ₗᵢ[ℂ] Ca)
    (JP : (p : S4StereographicMetric.S4) → Ca →ₗ[ℂ] TwistedPlus E p)
    (JM : (p : S4StereographicMetric.S4) → Ca →ₗ[ℂ] TwistedMinus E p)
    (XiA : WithLp 2 (Ca × Ca) ≃ₗᵢ[ℂ] Fa)
    (Ga : Fa →L[ℂ] Fa),
    (∀ v w : Ca, Ga (XiA (WithLp.toLp 2 (v,w))) = XiA (WithLp.toLp 2 (v,-w))) →
  ∀ (Gx Gy : Pair →L[ℂ] Fa) (Hy : Fa →L[ℂ] Pair),
    (∀ z w : C, Gx (WithLp.toLp 2 (z,w)) =
      XiA (WithLp.toLp 2 (IP x (unP x z), IM x (unM x w)))) →
    (∀ z w : C, Gy (WithLp.toLp 2 (z,w)) =
      XiA (WithLp.toLp 2 (IP y (unP y z), IM y (unM y w)))) →
    (∀ v w : Ca, Hy (XiA (WithLp.toLp 2 (v,w))) =
      WithLp.toLp 2
        ((WithLp.toLp 2 (fun i : B => inner ℂ (cp y i) (JP y v)) : C),
         (WithLp.toLp 2 (fun i : B => inner ℂ (cm y i) (JM y w)) : C))) →
    (∀ u : Pair, Hy (Gy u) = u) →
  ∀ (d : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y)
    (P : TwistedPlus E x ≃ₗᵢ[ℂ] TwistedPlus E y)
    (M : TwistedMinus E x ≃ₗᵢ[ℂ] TwistedMinus E y),
    (∀ (v : S4NativeSpinBundles.NativePlus x) (s : E.Fiber x),
      P (v ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftPlus θ x v ⊗ₜ[ℂ] d s) →
    (∀ (v : S4NativeSpinBundles.NativeMinus x) (s : E.Fiber x),
      M (v ⊗ₜ[ℂ] s) = S4NativeSpinLift.liftMinus θ x v ⊗ₜ[ℂ] d s) →
    (∀ v : TwistedPlus E x, JP x (IP x v) = v) →
    (∀ v : TwistedMinus E x, JM x (IM x v) = v) →
    ∀ (T : Fa →L[ℂ] Fa),
      (∀ (v w : Ca), T (XiA (WithLp.toLp 2 (v,w))) =
        XiA (WithLp.toLp 2 (IP y (P (JP x v)), IM y (M (JM x w))))) →
    let j := fun (p : S4StereographicMetric.S4) =>
      Xi.toContinuousLinearEquiv.trans (J p).toContinuousLinearEquiv;
    let readW := fun (L : H →ₗ[ℂ] H) => LinearMap.toMatrixAlgEquiv hBasis L;
    let gaugeMap := (e.continuousLinearMapAt ℂ y).toLinearMap.comp
      (d.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap);
    let gauge := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis gaugeMap;
    let twisted := readW ((j y).toLinearEquiv.toLinearMap.comp
      (Hy.toLinearMap.comp (T.toLinearMap.comp
        (Gx.toLinearMap.comp (j x).symm.toLinearEquiv.toLinearMap))));
    (∀ v : ASDSectors.SU2Model,
      Matrix.toEuclideanLin gauge v =
        e.continuousLinearMapAt ℂ y (d (e.symmL ℂ x v))) ∧
    twisted = Matrix.kronecker (S4AmbientClifford.U θ) gauge ∧
    ∀ (Q : F₈ →L[ℂ] F₈),
      let L := ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
      let matrixQ := readW ((J x).toLinearMap.comp (Q.toLinearMap.comp (J y).symm.toLinearMap));
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp (T.toLinearMap.comp L.toLinearMap)) =
        Matrix.trace (grade y * Matrix.kronecker (S4AmbientClifford.U θ) gauge * matrixQ) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b x θ y hxP hxM hyP hyM B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm
    unP unM grade
  obtain ⟨J, hJ, hTrace⟩ :=
    S4SameSpectralTraceInActualLocalTensorFrames.the_actual_spectral_trace_reads_the_same_local_tensor_kernel
      E a b x y hxP hxM hyP hyM
  refine ⟨J, hJ, ?_⟩
  have hxe : x ∈ e.baseSet := hxP.2
  obtain ⟨_, hColsP⟩ := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 y hyP
  obtain ⟨_, hColsM⟩ := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 y hyM
  let rdP (v : TwistedPlus E y) : C := WithLp.toLp 2 (fun i : B => inner ℂ (cp y i) v)
  let rdM (v : TwistedMinus E y) : C := WithLp.toLp 2 (fun i : B => inner ℂ (cm y i) v)
  have hRecP (v : TwistedPlus E y) : unP y (rdP v) = v := (hColsP v).1
  have hRecM (v : TwistedMinus E y) : unM y (rdM v) = v := (hColsM v).1
  run_tac do liftM (recordBoundary "ACTUAL_B725_FRAME_AND_TARGET_COLUMNS")
  intro n Ca Fa IP IM JP JM XiA Ga hGa Gx Gy Hy hGx hGy hRead hHy d P M hP hM hJxP hJxM T hT
    j readW gaugeMap gauge twisted
  have hgauge : Matrix.toEuclideanLin gauge = gaugeMap := read_standard_matrix gaugeMap
  have hgaugeValue (v : ASDSectors.SU2Model) :
      Matrix.toEuclideanLin gauge v =
        e.continuousLinearMapAt ℂ y (d (e.symmL ℂ x v)) :=
    DFunLike.congr_fun hgauge v
  let spin : H4 →ₗ[ℂ] H4 := Matrix.toEuclideanLin (S4AmbientClifford.U θ)
  let tensorAction : V →ₗ[ℂ] V := TensorProduct.map spin gaugeMap
  have hspin (v : H4) : spin v = S4NativeSpinBundles.act (S4AmbientClifford.U θ) v := by
    simp only [spin, Matrix.toLpLin_apply, S4NativeSpinBundles.act, S4ProjectorFrames.pact]
  have hLiftP (v : NativePlus x) :
      (S4NativeSpinLift.liftPlus θ x v : H4) = spin (v : H4) := by
    exact (congrFun (congrFun (congrFun S4NativeSpinLift.lift_function_values.1 θ) x) v).trans
      (hspin (v : H4)).symm
  have hLiftM (v : NativeMinus x) :
      (S4NativeSpinLift.liftMinus θ x v : H4) = spin (v : H4) := by
    exact (congrFun (congrFun (congrFun S4NativeSpinLift.lift_function_values.2 θ) x) v).trans
      (hspin (v : H4)).symm
  have hGauge (s : E.Fiber x) :
      e.continuousLinearMapAt ℂ y (d s) = gaugeMap (e.continuousLinearMapAt ℂ x s) := by
    change e.continuousLinearMapAt ℂ y (d s) =
      e.continuousLinearMapAt ℂ y (d (e.symmL ℂ x (e.continuousLinearMapAt ℂ x s)))
    rw [e.symmL_continuousLinearMapAt hxe]
  have hTensorP (v : TwistedPlus E x) : eP y (P v) = tensorAction (eP x v) := by
    exact tensor_read_commutes
      (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus x)).subtype
      (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus y)).subtype spin
      (e.continuousLinearMapAt ℂ x).toLinearMap (e.continuousLinearMapAt ℂ y).toLinearMap gaugeMap
      (S4NativeSpinLift.liftPlus θ x) d.toLinearEquiv.toLinearMap P.toLinearEquiv.toLinearMap
      hLiftP hGauge hP v
  have hTensorM (v : TwistedMinus E x) : eM y (M v) = tensorAction (eM x v) := by
    exact tensor_read_commutes
      (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus x)).subtype
      (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus y)).subtype spin
      (e.continuousLinearMapAt ℂ x).toLinearMap (e.continuousLinearMapAt ℂ y).toLinearMap gaugeMap
      (S4NativeSpinLift.liftMinus θ x) d.toLinearEquiv.toLinearMap M.toLinearEquiv.toLinearMap
      hLiftM hGauge hM v
  run_tac do liftM (recordBoundary "NATIVE_SPIN_GAUGE_TENSOR_ACTION")
  have hCoord (z w : C) :
      Hy (T (Gx (WithLp.toLp 2 (z,w)))) =
        WithLp.toLp 2 (rdP (P (unP x z)), rdM (M (unM x w))) := by
    have hAmbient :
        T (Gx (WithLp.toLp 2 (z,w))) =
          Gy (WithLp.toLp 2 (rdP (P (unP x z)), rdM (M (unM x w)))) := by
      rw [hGx, hT, hJxP, hJxM, hGy, hRecP, hRecM]
    rw [hAmbient, hHy]
  have hJx (z w : C) :
      j x (WithLp.toLp 2 (z,w)) = rT (eP x (unP x z) + eM x (unM x w)) :=
    hJ x (by simp) z w
  have hJy (z w : C) :
      j y (WithLp.toLp 2 (z,w)) = rT (eP y (unP y z) + eM y (unM y w)) :=
    hJ y (by simp) z w
  let K := Matrix.kronecker (S4AmbientClifford.U θ) gauge
  have hK (v : V) : rT (tensorAction v) = Matrix.toEuclideanLin K (rT v) := by
    have h := tensor_basis_kronecker (S4AmbientClifford.U θ) gauge v
    rw [hgauge] at h
    exact h
  have hActionOnCoordinates (z w : C) :
      j y (Hy (T (Gx (WithLp.toLp 2 (z,w))))) =
        Matrix.toEuclideanLin K (j x (WithLp.toLp 2 (z,w))) := by
    rw [hCoord, hJy, hRecP, hRecM, hTensorP, hTensorM, hJx, ← map_add, hK]
  let lifted : H →ₗ[ℂ] H := (j y).toLinearEquiv.toLinearMap.comp
    (Hy.toLinearMap.comp (T.toLinearMap.comp
      (Gx.toLinearMap.comp (j x).symm.toLinearEquiv.toLinearMap)))
  have hLifted : lifted = Matrix.toEuclideanLin K := by
    apply LinearMap.ext
    intro v
    let s := WithLp.ofLp ((j x).symm v)
    have h : (j x) (WithLp.toLp 2 (s.1,s.2)) = v := (j x).apply_symm_apply v
    change j y (Hy (T (Gx (WithLp.toLp 2 (s.1,s.2))))) = Matrix.toEuclideanLin K v
    exact (hActionOnCoordinates s.1 s.2).trans (congrArg (Matrix.toEuclideanLin K) h)
  have hTwisted : twisted = K := by
    change LinearMap.toMatrix hBasis hBasis lifted = K
    rw [hLifted, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  run_tac do liftM (recordBoundary "ACTUAL_ACTION_IN_SAME_TWO_FRAMES")
  refine ⟨hgaugeValue, hTwisted, ?_⟩
  intro Q L matrixQ
  have h :
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp (T.toLinearMap.comp L.toLinearMap)) =
        Matrix.trace (grade y * twisted * matrixQ) :=
    (hTrace n IP IM JP JM XiA Ga hGa Gx Gy Hy hGx hGy hRead hHy).2.1 Q T
  rw [hTwisted] at h
  exact h

run_cmd recordBoundary "ORIGINAL_GRADED_TRACE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualTwistedSpinGaugeActionReadInItsHeatFrame
