import KnotHolonomy.ProofExecution20261113.S4SameCutHeatCoefficientsInTheActualTwoPointFrames
import KnotHolonomy.ProofExecution20261113.S4SameRadialLeadingCoefficientInItsTwistedTrace

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
-- The exact registered type retains the deck and grade abbreviations.
set_option linter.unusedVariables false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SamePhysicalCutoffLeadingHeatHasZeroCyclicTrace

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B782:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2776ea32d0ca_B782_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "ORIGINAL_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_physical_cutoff_leading_heat_has_zero_cyclic_trace :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let Fund := ASDSectors.SU2Model;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  ∀ (d : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : ∀ p : S4, VP p ≃ₗᵢ[ℂ] VP (R p))
    (M : ∀ p : S4, VM p ≃ₗᵢ[ℂ] VM (R p)),
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    ∀ (n : ℕ),
      let Ca := EuclideanSpace ℂ (Fin n);
      let Fa := EuclideanSpace ℂ (Fin (n+n));
      ∀ (IP : ∀ p : S4, VP p →ₗᵢ[ℂ] Ca) (IM : ∀ p : S4, VM p →ₗᵢ[ℂ] Ca)
        (JP : ∀ p : S4, Ca →ₗ[ℂ] VP p) (JM : ∀ p : S4, Ca →ₗ[ℂ] VM p)
        (XiA : WithLp 2 (Ca × Ca) ≃ₗᵢ[ℂ] Fa),
        (∀ p z, JP p (IP p z) = z) →
        (∀ p z, JM p (IM p z) = z) →
        ∀ (T : S4 → Fa →L[ℂ] Fa) (Tpow : ℕ → S4 → Fa →L[ℂ] Fa),
          (∀ (p : S4) (v w : Ca),
            T (R p) (XiA (WithLp.toLp 2 (v,w))) =
              XiA (WithLp.toLp 2 (IP (R p) (P p (JP p v)), IM (R p) (M p (JM p w))))) →
          (∀ p : S4, Tpow 0 p = ContinuousLinearMap.id ℂ Fa) →
          (∀ (r : ℕ) (p : S4), Tpow (r + 1) p = (T p).comp (Tpow r (Rinv p))) →
          let deck := fun z : Bundle.TotalSpace Fund E.Fiber =>
            Bundle.TotalSpace.mk' Fund (R z.proj) (d z.proj z.snd);
          ∀ (r : ℕ), 0 < r →
            let ang := (r : ℝ) * θ;
            ∀ (a b x : S4),
  let y := RoundS4CyclicGeometry.sphereRotate ang x;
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
let Z := E4 × E4;
let M₈ := F₈ →L[ℂ] F₈;
let K := Matrix (Fin 2) (Fin 2) ℂ;
let b₀ := S4StereographicMetric.basis;
∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (c : Bool) (rad : ℝ) (Y : Set E4),
  0 < rad → rad < Real.pi / 2 → IsOpen Y →
  let Ω := Metric.ball (0 : E4) rad ×ˢ Y;
  let p := sphereMap c;
  let vN := fun z : Z => (conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1;
  ∀ (N : Z → S4),
    (∀ z : Z, (N z : E5) = Real.cos ‖z.1‖ • (p z.2 : E5) + Real.sinc ‖z.1‖ • vN z) →
    ContDiffOn ℝ ∞ (fun z : Z => (N z : E5)) Ω →
  let dN := fun (i : Fin 4) (z : Z) => fderiv ℝ (fun z : Z => (N z : E5)) z (b₀ i, (0 : E4));
  let tN := fun (i : Fin 4) (z : Z) => S4NativeProjectedConnection.tangentProjection (N z) (dN i z);
  let Γg := fun (i : Fin 4) (z : Z) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tN i z);
  let Λ := fun (i : Fin 4) (z : Z) =>
    Matrix.toEuclideanLin (Matrix.kronecker
      (S4GrassmannConnection.connectionForm (N z) (tN i z)) (1 : K) +
        Matrix.kronecker (1 : S4AmbientClifford.M) (Γg i z));
  (∀ i, ContDiffOn ℝ ∞ (Γg i) Ω) →
  ∀ (Γ : Fin 4 → Z → M₈) (Rpar : Z → M₈)
    (J : Z → F₈ →L[ℂ] H) (Jinv : Z → H →L[ℂ] F₈)
    (U₀ : Z → M₈),
    (∀ i, ContDiffOn ℝ ∞ (Γ i) Ω) →
    ContDiffOn ℝ ∞ Rpar Ω → ContDiffOn ℝ ∞ J Ω →
    (∀ z ∈ Ω, ∀ v : F₈, Jinv z (J z v) = v) →
    (∀ z ∈ Ω, ∀ w : H, J z (Jinv z w) = w) →
    (∀ z ∈ Ω, (Rpar z).adjoint * Rpar z = (1 : M₈) ∧ Rpar z * (Rpar z).adjoint = (1 : M₈)) →
    (∀ u ∈ Y, Rpar (0,u) = (1 : M₈)) →
    (∀ z ∈ Ω, fderiv ℝ Rpar z (z.1, (0 : E4)) =
      -((∑ i : Fin 4, z.1 i • Γ i z) * Rpar z)) →
    (∀ z ∈ Ω, ∀ (i : Fin 4) (v : F₈),
      (fderiv ℝ J z (b₀ i, (0 : E4))) v + Λ i z (J z v) = J z (Γ i z v)) →
    (∀ z ∈ Ω, ∀ v w : C, J z (Xi (WithLp.toLp 2 (v,w))) =
      rT (eP (N z) (unP (N z) v) + eM (N z) (unM (N z) w))) →
    (∀ z ∈ Ω, U₀ z = (Real.sqrt (Real.sinc ‖z.1‖ ^ 3))⁻¹ • Rpar z) →
  ∀ (u₀ : E4) (ζ : Z),
    u₀ ∈ Y → ζ ∈ Ω → ζ.2 = u₀ → N ζ = x → N (0,u₀) = y → p u₀ = y →
    x = RoundS4CyclicGeometry.sphereRotate (-ang) y →
  ∀ (Jx Jy : F₈ ≃L[ℂ] H),
    Jx.toContinuousLinearMap = J ζ → Jy.toContinuousLinearMap = J (0,u₀) →
    Jy.symm.toContinuousLinearMap = Jinv (0,u₀) →
  ∀ (center : S4) (Bcenter : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) center)),
    center ∈ RoundS4CyclicGeometry.axis →
    Bcenter.orientation = S4OutwardNativeOrientation.nativeOutwardOrientation center →
    S4OutwardNativeOrientation.ambientColumn center (Bcenter 2) = EuclideanSpace.single 3 (1 : ℝ) →
    S4OutwardNativeOrientation.ambientColumn center (Bcenter 3) = EuclideanSpace.single 4 (1 : ℝ) →
    (∀ i j, S4StereographicMetric.roundInner center (Bcenter i) (Bcenter j) = if i = j then 1 else 0) →
  ∀ (ρ φ : ℝ), 0 ≤ ρ → ρ < Real.pi / 4 →
    let direction := Real.cos φ • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
      Real.sin φ • (EuclideanSpace.single 4 (1 : ℝ) : E5);
    (y : E5) = Real.cos ρ • (center : E5) + Real.sin ρ • direction →
  ∀ (Ga : Fa →L[ℂ] Fa),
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
  ∀ (cutoff : ℝ) (W₀ : Fa →L[ℂ] Fa),
    let L := fun (Q : F₈ →L[ℂ] F₈) =>
      ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
    W₀ = cutoff • L (U₀ ζ) →
    LinearMap.trace ℂ Fa (Ga.toLinearMap.comp ((Tpow r y).toLinearMap.comp W₀.toLinearMap)) = 0
:= by
  run_tac do liftM (recordBoundary "ORIGINAL_PROOF_ENTER")
  intro S4 E θ
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro R Rinv Fund VP VM d P M hP hM n Ca Fa IP IM JP JM XiA hJP hJM T Tpow hT
    hZero hRec deck r hr ang a b x y hxP hxM hyP hyM
    B I C Pair F₈ H idx Xi e V tBasis hBasis rT eP eM cp cm unP unM grade Z M₈ K b₀
    A c rad Y hrad hradπ hY Ω p vN N hN hNS dN tN Γg Λ hΓg Γ Rpar J Jinv U₀
    hΓ hR hJ hJLeft hJRight hUnit hR₀ hRDer hConn hJValues hU₀
    u₀ ζ hu hζ hζ₂ hNx hNy hpy hRotate Jx Jy hJx hJy hJyInv center Bcenter
    hAxis hOrient he₂ he₃ hOrtho ρ φ hρ hρHigh direction hPolar Ga hGa Gx Gy Hy
    hGx hGy hHyValue hHy cutoff W₀ L hW₀

  have hOrigin : ((0 : E4), u₀) ∈ Ω := ⟨Metric.mem_ball_self hrad, hu⟩
  let columns (q : S4) (v w : C) : H :=
    rT (eP q (unP q v) + eM q (unM q w))
  have hFrameX (v w : C) : Jx (Xi (WithLp.toLp 2 (v,w))) = columns x v w :=
    (DFunLike.congr_fun hJx (Xi (WithLp.toLp 2 (v,w)))).trans
      ((hJValues ζ hζ v w).trans (congrArg (fun q => columns q v w) hNx))
  have hFrameY (v w : C) : Jy (Xi (WithLp.toLp 2 (v,w))) = columns y v w :=
    (DFunLike.congr_fun hJy (Xi (WithLp.toLp 2 (v,w)))).trans
      ((hJValues (0,u₀) hOrigin v w).trans (congrArg (fun q => columns q v w) hNy))
  run_tac do liftM (recordBoundary "EXACT_TWO_POINT_NATIVE_FRAME_VALUES")
  obtain ⟨_,_,dr,_,hTwoPoint⟩ :=
    S4SameCutHeatCoefficientsInTheActualTwoPointFrames.the_same_cut_radial_heat_coefficients_have_their_actual_two_point_traces.{u}
      E θ d P M hP hM n IP IM JP JM XiA hJP hJM T Tpow hT hZero hRec r hr
      a b x hxP hxM hyP hyM Jx Jy hFrameX hFrameY

  let gaugeMap := (e.continuousLinearMapAt ℂ y).toLinearMap.comp
    (dr.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap)
  let gauge : K := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis gaugeMap
  let matrixRead (Q : H →L[ℂ] H) := LinearMap.toMatrixAlgEquiv hBasis Q.toLinearMap
  let X := Jx.toContinuousLinearMap.comp ((cutoff • U₀ ζ).comp Jy.symm.toContinuousLinearMap)
  let Q := (J ζ).comp ((cutoff • U₀ ζ).comp (Jinv (0,ζ.2)))
  have hTrace :
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp ((Tpow r y).toLinearMap.comp W₀.toLinearMap)) =
        Matrix.trace (grade y * Matrix.kronecker (S4AmbientClifford.U ang) gauge * matrixRead X) :=
    (hTwoPoint Ga hGa Gx Gy Hy hGx hGy hHyValue hHy cutoff (fun _ => U₀ ζ)
      (fun _ => W₀) (fun _ => hW₀)).2 0
  have hInverse : Jy.symm.toContinuousLinearMap = Jinv (0,ζ.2) :=
    hJyInv.trans (congrArg (fun u : E4 => Jinv (0,u)) hζ₂.symm)
  have hBlock : X = Q := by
    change Jx.toContinuousLinearMap.comp ((cutoff • U₀ ζ).comp Jy.symm.toContinuousLinearMap) =
      (J ζ).comp ((cutoff • U₀ ζ).comp (Jinv (0,ζ.2)))
    rw [hJx, hInverse]
  run_tac do liftM (recordBoundary "ACTUAL_B762_ORIGINAL_CUT_BLOCK_AND_GAUGE")

  obtain ⟨_,_,_,_,_,_,_,_,_,hVanishing⟩ :=
    S4SameRadialLeadingCoefficientInItsTwistedTrace.the_same_cutoff_leading_coefficient_has_zero_twisted_trace.{u}
      E A b c rad Y hrad hradπ hY N hN hNS hΓg Γ Rpar J Jinv hΓ hR hJ hJLeft hJRight
      hUnit hR₀ hRDer hConn U₀ (fun _ => cutoff) hU₀
  have hBase : p ζ.2 = y := (congrArg p hζ₂).trans hpy
  have hPolarAtBase : (p ζ.2 : E5) = Real.cos ρ • (center : E5) + Real.sin ρ • direction := by
    rw [hBase]
    exact hPolar
  have hRotAtBase : N ζ = RoundS4CyclicGeometry.sphereRotate (-ang) (p ζ.2) := by
    rw [hNx,hBase]
    exact hRotate
  have hNative :
      Matrix.trace (grade (p ζ.2) * Matrix.kronecker (S4AmbientClifford.U ang) gauge * matrixRead Q) = 0 :=
    hVanishing center Bcenter hAxis hOrient he₂ he₃ hOrtho ρ φ ang hρ hρHigh
      ζ hζ hPolarAtBase hRotAtBase gauge
  run_tac do liftM (recordBoundary "ACTUAL_B748_SAME_PHYSICAL_RADIAL_TRACE_ZERO")
  rw [hTrace,hBlock,← hBase]
  exact hNative

run_cmd recordBoundary "ORIGINAL_CUT_LEADING_CYCLIC_TRACE_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SamePhysicalCutoffLeadingHeatHasZeroCyclicTrace
