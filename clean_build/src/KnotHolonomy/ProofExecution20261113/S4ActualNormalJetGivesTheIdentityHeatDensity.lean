import KnotHolonomy.ProofExecution20261113.S4SameNormalLinearHeatJetTracesVanish
import KnotHolonomy.ProofExecution20261113.S4SameNormalHeatJetHasItsActualCentreCurvature
import KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualNormalJetGivesTheIdentityHeatDensity

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B766:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6885280707b5_B766_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev TensorIndex := (Fin 2 ⊕ Fin 2) × Fin 2
private abbrev InputSpace := EuclideanSpace ℂ (Fin 8)
private abbrev NativeSpace := EuclideanSpace ℂ TensorIndex

private theorem read_same_intertwined_matrix
    (Jy : InputSpace ≃L[ℂ] NativeSpace) (T : InputSpace →L[ℂ] InputSpace)
    (P : Matrix TensorIndex TensorIndex ℂ)
    (h : ∀ w : InputSpace, Jy (T w) = Matrix.toEuclideanLin P (Jy w)) :
    LinearMap.toMatrixAlgEquiv
      ((EuclideanSpace.basisFun TensorIndex ℂ).toBasis.map Jy.symm.toLinearEquiv) T.toLinearMap = P := by
  let B := (EuclideanSpace.basisFun TensorIndex ℂ).toBasis
  have hP : LinearMap.toMatrix B B (Matrix.toEuclideanLin P) = P := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact (LinearMap.toMatrix B B).apply_symm_apply P
  ext i j
  conv_rhs => rw [← hP]
  change (LinearMap.toMatrixAlgEquiv (B.map Jy.symm.toLinearEquiv) T.toLinearMap) i j = _
  simp only [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, Basis.map_apply]
  change B.repr (Jy (T (Jy.symm (B j)))) i = B.repr (Matrix.toEuclideanLin P (B j)) i
  rw [h, Jy.apply_symm_apply]

run_cmd recordBoundary "ACTUAL_CENTER_MATRIX_READ_HELPER_CHECKED"

end KnotHolonomy.ProofExecution20261113.S4ActualNormalJetGivesTheIdentityHeatDensity

/- The fixed literal retains potMatrix for the physical readback in the proof. -/
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.S4ActualNormalJetGivesTheIdentityHeatDensity

universe u

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_normal_radial_jet_has_its_identity_heat_density :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b : S4StereographicMetric.S4) (c : Bool) (N : E4 × E4 → S4StereographicMetric.S4),
  (∀ z : E4 × E4, (N z : E5) =
    Real.cos ‖z.1‖ • ((S4StereographicMetric.sphereMap c z.2 : S4StereographicMetric.S4) : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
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
∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (r : ℝ) (Y : Set E4),
  0 < r → r < Real.pi / 2 → IsOpen Y →
let Z := E4 × E4;
let M₈ := F₈ →L[ℂ] F₈;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let M := S4AmbientClifford.M;
let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  (∀ z ∈ Ω, N z ∈ S4LocalTwistedCharts.plusBase E a b ∧
    N z ∈ S4LocalTwistedCharts.minusBase E a b) →
let bN := S4StereographicMetric.basis;
let nD := fun (i : Fin 4) (z : Z) =>
  fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (bN i);
let metricN := fun (z : Z) (i j : Fin 4) => inner ℝ (nD i z) (nD j z);
let gramN : Z → Matrix (Fin 4) (Fin 4) ℝ := metricN;
let giN := fun (i j : Fin 4) (z : Z) =>
  (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramN z)) i j;
let dR := fun (i : Fin 4) (f : Z → ℝ) (z : Z) =>
  fderiv ℝ f z (bN i, (0 : E4));
let lcN := fun (k i j : Fin 4) (z : Z) => (1 / 2 : ℝ) * ∑ l : Fin 4,
  giN k l z * (dR i (fun w => metricN w j l) z +
    dR j (fun w => metricN w i l) z - dR l (fun w => metricN w i j) z);
let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
let γG := fun (i : Fin 4) (z : Z) =>
  S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tN i z);
let dG := fun (i : Fin 4) (f : Z → K) (z : Z) =>
  fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (bN i);
let FG := fun (i j : Fin 4) (z : Z) =>
  dG i (γG j) z - dG j (γG i) z + γG i z * γG j z - γG j z * γG i z;
let Λmat := fun (i : Fin 4) (z : Z) => Matrix.kronecker
  (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
    Matrix.kronecker (1 : M) (γG i z);
let Cmat := fun (i : Fin 4) (z : Z) => S4NativeClifford.nativeClifford (N z) (tN i z);
let pullGauge := fun (z : Z) (T : K) =>
  (e.symmL ℂ (N z)).toLinearMap.comp
    ((S4NativeSpinBundles.matrixActionComplex T).toLinearMap.comp
      (e.continuousLinearMapAt ℂ (N z)).toLinearMap);
let readP := fun (z : Z) (s : TwistedPlus E (N z)) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cp (N z) j) s) : C);
let readMch := fun (z : Z) (s : TwistedMinus E (N z)) =>
  (WithLp.toLp 2 (fun j : B => inner ℂ (cm (N z) j) s) : C);
let curvP := fun (z : Z) (i k j l : Fin 4) (u : C) =>
  readP z (S4TwistedClifford.twistedCliffordMinus E (N z) (tN i z)
    (S4TwistedClifford.twistedCliffordPlus E (N z) (tN j z)
      (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (unP (N z) u))));
let curvM := fun (z : Z) (i k j l : Fin 4) (u : C) =>
  readMch z (S4TwistedClifford.twistedCliffordPlus E (N z) (tN i z)
    (S4TwistedClifford.twistedCliffordMinus E (N z) (tN j z)
      (TensorProduct.map LinearMap.id (pullGauge z (FG k l z)) (unM (N z) u))));
let potMatrix := fun (z : Z) => (3 : ℂ) • (1 : W) + (1 / 2 : ℂ) •
  ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
    (giN i k z * giN j l z) • Matrix.kronecker (Cmat i z * Cmat j z) (FG k l z);
let aN := fun (z : Z) => (Real.sqrt (Real.sinc ‖z.1‖ ^ 3))⁻¹;
  (∀ i, ContDiffOn ℝ ∞ (γG i) Ω) → (∀ i, ContDiffOn ℝ ∞ (Λmat i) Ω) →
  ContDiffOn ℝ ∞ aN Ω → (∀ z ∈ Ω, aN z ≠ 0) →
  (∀ i j, ContDiffOn ℝ ∞ (giN i j) Ω) → (∀ k i j, ContDiffOn ℝ ∞ (lcN k i j) Ω) →
∀ (Γ : Fin 4 → Z → M₈) (Rpar Vpot : Z → M₈)
  (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈),
  (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) → ContDiffOn ℝ ∞ Rpar Ω → ContDiffOn ℝ ∞ Vpot Ω →
  ContDiffOn ℝ ∞ J Ω → ContDiffOn ℝ ∞ Jinv Ω →
  (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) →
  (∀ z ∈ Ω, ∀ v : H, J z (Jinv z v) = v) →
  (∀ z ∈ Ω, ∃ Jy : F₈ ≃L[ℂ] H, Jy.toContinuousLinearMap = J z ∧
    Jy.symm.toContinuousLinearMap = Jinv z) →
  (∀ z ∈ Ω, ∀ v w : C, J z (Xi (WithLp.toLp 2 (v,w))) =
    rT (eP (N z) (unP (N z) v) + eM (N z) (unM (N z) w))) →
  (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧ Rpar z * (Rpar z).adjoint = (1 : M₈)) →
  (∀ y ∈ Y, Rpar (0,y) = (1 : M₈)) →
  (∀ z ∈ Ω, fderiv ℝ Rpar z (z.1, (0 : E4)) =
    -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) →
  (∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
    (fderiv ℝ J z (bN i, (0 : E4))) v + Matrix.toEuclideanLin (Λmat i z) (J z v) = J z (Γ i z v)) →
  (∀ z ∈ Ω, ∀ u : Pair,
    let v := WithLp.ofLp u;
    Vpot z (Xi u) = Xi (WithLp.toLp 2
      ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • curvP z i k j l v.1,
       (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (giN i k z * giN j l z) • curvM z i k j l v.2))) →
let d := fun (i : Fin 4) (Q : Z → M₈) (z : Z) => fderiv ℝ Q z (bN i, (0 : E4));
let Ar := fun (i : Fin 4) (z : Z) => (Rpar z).adjoint * (d i Rpar z + Γ i z * Rpar z);
let Vr := fun (z : Z) => (Rpar z).adjoint * Vpot z * Rpar z;
let Lrad := fun z : Z => ∑ i : Fin 4, ∑ j : Fin 4, giN i j z •
  (d i (Ar j) z + ((aN z)⁻¹ * dR i aN z) • Ar j z +
    ((aN z)⁻¹ * dR j aN z) • Ar i z - ∑ k : Fin 4, lcN k i j z • Ar k z);
let dLap := fun (T : Z → M₈) (z : Z) => ∑ i : Fin 4, d i (d i T) z;
  ContDiffOn ℝ ∞ Lrad Ω →
let qrad := fun z : Z => (aN z)⁻¹ *
  (∑ i : Fin 4, ∑ j : Fin 4, giN i j z *
    (dR i (dR j aN) z - ∑ k : Fin 4, lcN k i j z * dR k aN z));
let cScal := fun z : Z => 2 + (1/6 : ℝ) * (∑ i : Fin 4, dR i (dR i qrad) z);
let ΩΓ := fun (i j : Fin 4) (z : Z) =>
  d i (Γ j) z - d j (Γ i) z + Γ i z * Γ j z - Γ j z * Γ i z;
  ∀ (U : ℕ → Z → M₈) (y : E4), y ∈ Y →
  ∀ (Jy : F₈ ≃L[ℂ] H), Jy.toContinuousLinearMap = J (0,y) →
    let p := N (0,y);
    let readMat := fun (T : M₈) => LinearMap.toMatrixAlgEquiv (hBasis.map Jy.symm.toLinearEquiv) T.toLinearMap;
    let grade := Matrix.kronecker (S4AmbientClifford.G (p : E5)) (1 : K);
    let str := fun (Q : W) => Matrix.trace (grade * Q);
    readMat (U 0 (0,y)) = (1 : W) →
    readMat (U 1 (0,y)) = (2 : ℝ) • (1 : W) - readMat (Vpot (0,y)) →
    readMat (U 2 (0,y)) =
      (1/2 : ℝ) • (readMat (Vpot (0,y)) * readMat (Vpot (0,y))) -
      (2 : ℝ) • readMat (Vpot (0,y)) - (1/6 : ℝ) • readMat (dLap Vr (0,y)) +
      (1/12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, readMat (ΩΓ i j (0,y)) * readMat (ΩΓ i j (0,y))) +
      cScal (0,y) • (1 : W) + (1/6 : ℝ) • readMat (dLap Lrad (0,y)) →
    (∃ bphys : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
      (∀ i, bphys i = tN i (0,y)) ∧
      bphys.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
      (∀ i j, S4StereographicMetric.roundInner p (bphys i) (bphys j) = if i = j then 1 else 0)) ∧
    str (readMat (U 0 (0,y))) = 0 ∧ str (readMat (U 1 (0,y))) = 0 ∧
    str (readMat (U 2 (0,y))) / ((4 * (Real.pi : ℂ))^2) =
      -((2 : ℂ) * Matrix.trace
        (FG 0 1 (0,y) * FG 2 3 (0,y) - FG 0 2 (0,y) * FG 1 3 (0,y) +
          FG 0 3 (0,y) * FG 1 2 (0,y))) / (8 * (Real.pi : ℂ)^2)
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c N hN B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm unP unM
    A r Y hr hrHalf hY Z M₈ K M Ω hNSmooth hBase bN nD metricN gramN giN dR lcN tN γG dG FG
    Λmat Cmat pullGauge readP readMch curvP curvM potMatrix aN hγ hΛ haN haNNe hGi hLc
    Γ Rpar Vpot J Jinv hΓ hRpar hVpot hJ hJinv hJLeft hJRight hJy hFrameValue
    hRUnit hRZero hROde hFrame hPotValue d Ar Vr Lrad dLap hLrad
  run_tac do liftM (recordBoundary "ACTUAL_B760_ARGUMENTS_READY")
  have hReadAndZeros :=
    S4SameNormalLinearHeatJetTracesVanish.the_same_normal_radial_linear_heat_jets_have_zero_actual_supertrace
      E a b c N hN A r Y hr hrHalf hY hNSmooth hBase hγ hΛ haN haNNe hGi hLc
      Γ Rpar Vpot J Jinv hΓ hRpar hVpot hJ hJinv hJLeft hJRight hJy hFrameValue
      hRUnit hRZero hROde hFrame
      (by
        run_tac do
          Lean.Elab.Tactic.closeMainGoalUsing `useOriginalPotential fun expected _ => do
            liftM (recordBoundary "ACTUAL_B760_POTENTIAL_COMPARISON_BEGIN")
            let witness := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hPotValue).fvarId
            let original ← Lean.Meta.inferType witness
            let started ← liftM IO.getNumHeartbeats
            let linked ← withTheReader Lean.Core.Context
              (fun ctx => {ctx with initHeartbeats := started, maxHeartbeats := 100000000}) do
              Lean.Meta.withReducible do
                let a ← Lean.Meta.whnf original
                let e ← Lean.Meta.whnf expected
                if a == e then pure true else Lean.Meta.isDefEq a e
            unless linked do throwError "B760's actual potential differs from the original radial jet input"
            liftM (recordBoundary "ACTUAL_B760_POTENTIAL_COMPARISON_CHECKED")
            pure witness)
      hLrad
  run_tac do liftM (recordBoundary "ACTUAL_B760_SAME_POTENTIAL_AND_LAPLACIANS_LINKED")
  intro qrad cScal ΩΓ U y hy Jy hJyValue p readMat grade str hU₀ hU₁ hU₂
  have hz : ((0 : E4),y) ∈ Ω := ⟨Metric.mem_ball_self hr, hy⟩
  have hCenterValue (v : F₈) : Jy v = J (0,y) v := DFunLike.congr_fun hJyValue v
  have hPot : readMat (Vpot (0,y)) = potMatrix (0,y) :=
    read_same_intertwined_matrix Jy (Vpot (0,y)) (potMatrix (0,y))
      (fun v => by
        simpa only [hCenterValue] using hReadAndZeros.1 (0,y) hz v)
  have hZeros : str (readMat (dLap Vr (0,y))) = 0 ∧ str (readMat (dLap Lrad (0,y))) = 0 :=
    hReadAndZeros.2 y hy Jy hJyValue
  run_tac do liftM (recordBoundary "ORIGINAL_POTENTIAL_READ_AND_TWO_ACTUAL_ZEROS")
  let physicalCurv (i j : Fin 4) : W :=
    (if i = j then (0 : W) else (-1 / 2 : ℂ) •
      Matrix.kronecker (Cmat i (0,y) * Cmat j (0,y)) (1 : K)) +
      Matrix.kronecker (1 : M) (FG i j (0,y))
  have hCurvature : ∀ i j : Fin 4, readMat (ΩΓ i j (0,y)) = physicalCurv i j :=
    S4SameNormalHeatJetHasItsActualCentreCurvature.the_same_radial_matrix_jet_reads_its_native_normal_curvature
      E A b c r Y N hr hY hN hNSmooth hγ Γ J hΓ hJ hFrame y hy Jy hJyValue
  have hSquare :
      (∑ i : Fin 4, ∑ j : Fin 4, readMat (ΩΓ i j (0,y)) * readMat (ΩΓ i j (0,y))) =
        ∑ i : Fin 4, ∑ j : Fin 4, physicalCurv i j * physicalCurv i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hCurvature i j]
  run_tac do liftM (recordBoundary "ACTUAL_B761_SAME_CENTER_CURVATURE_SQUARE")
  have hCenter :=
    S4SameNormalCenterIdentityHeatTrace.same_normal_center_has_its_original_identity_heat_trace E A b c y N hN
  obtain ⟨_, _, hOutwardBasis, _, _, _, hDensity⟩ := hCenter
  rw [hPot] at hU₁ hU₂
  rw [hSquare] at hU₂
  refine ⟨hOutwardBasis, ?_⟩
  run_tac do liftM (recordBoundary "SAME_THREE_COEFFICIENTS_AND_SCALAR_JET_READY")
  exact hDensity (readMat (U 0 (0,y))) (readMat (U 1 (0,y))) (readMat (U 2 (0,y)))
    (readMat (dLap Vr (0,y))) (readMat (dLap Lrad (0,y))) (cScal (0,y))
    hU₀ hU₁ hZeros.1 hZeros.2 hU₂

run_cmd recordBoundary "ORIGINAL_IDENTITY_DENSITY_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualNormalJetGivesTheIdentityHeatDensity
