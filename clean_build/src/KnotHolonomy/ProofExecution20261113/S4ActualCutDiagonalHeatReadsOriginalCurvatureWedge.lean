import KnotHolonomy.ProofExecution20261113.S4OriginalBivectorCurvatureInTheSameNormalHeatPatch
import KnotHolonomy.ProofExecution20261113.S4ActualNormalJetGivesTheIdentityHeatDensity
import KnotHolonomy.ProofExecution20261113.S4SameCutDiagonalHeatInItsPhysicalFrame

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
-- The registered judgment retains the unused potMatrix abbreviation.
set_option linter.unusedVariables false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualCutDiagonalHeatReadsOriginalCurvatureWedge

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B771:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0e9f5feb506b_B771_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

run_cmd recordBoundary "EXACT_ORIGINAL_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_cut_diagonal_heat_uses_the_original_curvature_wedge :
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
∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
∀ (r : ℝ) (Y : Set E4),
  0 < r → r < Real.pi / 2 → IsOpen Y →
let Z := E4 × E4;
let M₈ := F₈ →L[ℂ] F₈;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let M := S4AmbientClifford.M;
let Ω := Metric.ball (0 : E4) r ×ˢ Y;
  ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  (∀ z ∈ Ω, N z ∈ S4LocalTwistedCharts.plusBase E a b ∧
    N z ∈ S4LocalTwistedCharts.minusBase E a b) →
  ∀ (Fread : Z → E4), ContDiffOn ℝ ∞ Fread Ω →
    (∀ z ∈ Ω, S4StereographicMetric.sphereMap c (Fread z) = N z) →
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
    readMat (U 0 (0,y)) = (1 : W) →
    readMat (U 1 (0,y)) = (2 : ℝ) • (1 : W) - readMat (Vpot (0,y)) →
    readMat (U 2 (0,y)) =
      (1/2 : ℝ) • (readMat (Vpot (0,y)) * readMat (Vpot (0,y))) -
      (2 : ℝ) • readMat (Vpot (0,y)) - (1/6 : ℝ) • readMat (dLap Vr (0,y)) +
      (1/12 : ℝ) • (∑ i : Fin 4, ∑ j : Fin 4, readMat (ΩΓ i j (0,y)) * readMat (ΩΓ i j (0,y))) +
      cScal (0,y) • (1 : W) + (1/6 : ℝ) • readMat (dLap Lrad (0,y)) →
    ∀ (n : ℕ),
      let Ca := EuclideanSpace ℂ (Fin n);
      let Fa := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : ∀ p : S4StereographicMetric.S4, TwistedPlus E p →ₗᵢ[ℂ] Ca)
        (IM : ∀ p : S4StereographicMetric.S4, TwistedMinus E p →ₗᵢ[ℂ] Ca)
        (JP : ∀ p : S4StereographicMetric.S4, Ca →ₗ[ℂ] TwistedPlus E p)
        (JM : ∀ p : S4StereographicMetric.S4, Ca →ₗ[ℂ] TwistedMinus E p)
        (XiA : WithLp 2 (Ca × Ca) ≃ₗᵢ[ℂ] Fa)
        (Ga : Fa →L[ℂ] Fa),
        (∀ v w : Ca, Ga (XiA (WithLp.toLp 2 (v,w))) = XiA (WithLp.toLp 2 (v,-w))) →
      ∀ (Gp : Pair →L[ℂ] Fa) (Hp : Fa →L[ℂ] Pair),
        (∀ z w : C, Gp (WithLp.toLp 2 (z,w)) =
          XiA (WithLp.toLp 2 (IP p (unP p z), IM p (unM p w)))) →
        (∀ v w : Ca, Hp (XiA (WithLp.toLp 2 (v,w))) =
          WithLp.toLp 2
            ((WithLp.toLp 2 (fun i : B => inner ℂ (cp p i) (JP p v)) : C),
             (WithLp.toLp 2 (fun i : B => inner ℂ (cm p i) (JM p w)) : C))) →
        (∀ u : Pair, Hp (Gp u) = u) →
    ∀ (Uloc : ℕ → Fa →L[ℂ] Fa),
    let L := fun (Q : F₈ →L[ℂ] F₈) =>
      ((Gp.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hp);
    (∀ j : ℕ, Uloc j = L (U j (0,y))) →
    ∀ (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E b).baseSet),
      let tr := fun Q : Fa →L[ℂ] Fa => LinearMap.trace ℂ Fa (Ga.toLinearMap.comp Q.toLinearMap);
      let Kp := S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC b p hp;
      let curv := fun (v w : TangentSpace (𝓡 4) p) => Kp (exteriorPower.ιMulti ℝ 2 ![v,w]);
      ∃ bphys : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p),
        (∀ i, bphys i = tN i (0,y)) ∧
        bphys.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation p ∧
        (∀ i j, S4StereographicMetric.roundInner p (bphys i) (bphys j) = if i = j then 1 else 0) ∧
        tr (Uloc 0) = 0 ∧ tr (Uloc 1) = 0 ∧
        tr (Uloc 2) / ((4 * (Real.pi : ℂ))^2) =
          -((2 : ℂ) * Matrix.trace
            (curv (bphys 0) (bphys 1) * curv (bphys 2) (bphys 3) -
              curv (bphys 0) (bphys 2) * curv (bphys 1) (bphys 3) +
              curv (bphys 0) (bphys 3) * curv (bphys 1) (bphys 2))) / (8 * (Real.pi : ℂ)^2)
:= by
  run_tac do liftM (recordBoundary "ORIGINAL_PROOF_ENTER")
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
    A hA hC r Y hr hrHalf hY Z M₈ K M Ω hNSmooth hBase Fread hFread hReadback
    bN nD metricN gramN giN dR lcN tN γG dG FG Λmat Cmat pullGauge readP readMch curvP curvM
    potMatrix aN hγ hΛ haN haNNe hGi hLc
    Γ Rpar Vpot J Jinv hΓ hRpar hVpot hJ hJinv hJLeft hJRight hJy hFrameValue
    hRUnit hRZero hROde hFrame hPotValue d Ar Vr Lrad dLap hLrad
    qrad cScal ΩΓ U y hy Jy hJyValue p readMat hU₀ hU₁ hU₂
    n Ca Fa IP IM JP JM XiA Ga hGa Gp Hp hGp hHp hLeft Uloc L hUloc hp tr Kp curv
  have hz : ((0 : E4), y) ∈ Ω := ⟨Metric.mem_ball_self hr, hy⟩
  have hΩ : IsOpen Ω := Metric.isOpen_ball.prod hY
  run_tac do liftM (recordBoundary "EXACT_NORMAL_HEAT_ARGUMENTS_READY")
  have hDensity :=
    S4ActualNormalJetGivesTheIdentityHeatDensity.the_actual_normal_radial_jet_has_its_identity_heat_density.{u}
      E a b c N hN A r Y hr hrHalf hY hNSmooth hBase hγ hΛ haN haNNe hGi hLc
      Γ Rpar Vpot J Jinv hΓ hRpar hVpot hJ hJinv hJLeft hJRight hJy hFrameValue
      hRUnit hRZero hROde hFrame
      (by
        run_tac do
          Lean.Elab.Tactic.closeMainGoalUsing `useActualOriginalPotential fun expected _ => do
            liftM (recordBoundary "ACTUAL_B766_POTENTIAL_COMPARE_BEGIN")
            let proof := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hPotValue).fvarId
            let actual ← Lean.Meta.inferType proof
            let start ← liftM IO.getNumHeartbeats
            let compatible ← withTheReader Lean.Core.Context
              (fun ctx => { ctx with initHeartbeats := start, maxHeartbeats := 140000000 })
              (Lean.Meta.withReducible (Lean.Meta.isDefEq actual expected))
            unless compatible do
              throwError "B766 requires the identical original potential readout"
            liftM (recordBoundary "ACTUAL_B766_POTENTIAL_COMPARE_CHECKED")
            pure proof)
      hLrad U y hy Jy hJyValue hU₀ hU₁ hU₂
  run_tac do liftM (recordBoundary "ACTUAL_B766_OUTWARD_BASIS_AND_LOCAL_TRACES")
  obtain ⟨⟨bphys, hb, horient, horth⟩, hZero, hFirst, hSecond⟩ := hDensity

  have hJyColumns (v w : C) :
      Jy (Xi (WithLp.toLp 2 (v,w))) = rT (eP p (unP p v) + eM p (unM p w)) :=
    (DFunLike.congr_fun hJyValue (Xi (WithLp.toLp 2 (v,w)))).trans
      (hFrameValue (0,y) hz v w)
  have hCut (j : ℕ) : Uloc j = (1 : ℝ) • L (U j (0,y)) :=
    (hUloc j).trans (one_smul ℝ _).symm
  have hAmbient :=
    S4SameCutDiagonalHeatInItsPhysicalFrame.the_same_cut_diagonal_heat_coefficients_have_their_actual_traces.{u}
      E a b p (hBase (0,y) hz).1 (hBase (0,y) hz).2 Jy hJyColumns
      n IP IM JP JM XiA Ga hGa Gp Hp hGp hHp hLeft (1 : ℝ) (fun j => U j (0,y)) Uloc hCut
  let str (Q : W) : ℂ :=
    Matrix.trace (Matrix.kronecker (S4AmbientClifford.G (p : E5)) (1 : K) * Q)
  have hTrace (j : ℕ) : tr (Uloc j) = str (readMat (U j (0,y))) := by
    simpa only [Complex.ofReal_one, one_mul] using hAmbient j
  run_tac do liftM (recordBoundary "ACTUAL_B767_SAME_AMBIENT_CUT_TRACES")

  have hFundamental (z : Z) (hz' : z ∈ Ω) :
      N z ∈ (S4LocalTwistedCharts.fundamentalChart E b).baseSet :=
    (hBase z hz').1.2
  have hOriginal :=
    S4OriginalBivectorCurvatureInTheSameNormalHeatPatch.the_original_bivector_curvature_is_the_same_normal_heat_curvature.{u}
      E A hA hC b c Ω N Fread hΩ hFread hReadback hFundamental
  have hEntry (i j : Fin 4) : curv (bphys i) (bphys j) = FG i j (0,y) := by
    rw [hb i, hb j]
    exact hOriginal.2 (0,y) hz hp i j
  run_tac do liftM (recordBoundary "ACTUAL_B765_ORIGINAL_B210_CURVATURE_ENTRIES")
  refine ⟨bphys, hb, horient, horth, (hTrace 0).trans hZero, (hTrace 1).trans hFirst, ?_⟩
  rw [hTrace 2, hEntry 0 1, hEntry 2 3, hEntry 0 2, hEntry 1 3, hEntry 0 3, hEntry 1 2]
  exact hSecond

run_cmd recordBoundary "ORIGINAL_CUT_DIAGONAL_CURVATURE_WEDGE_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualCutDiagonalHeatReadsOriginalCurvatureWedge
