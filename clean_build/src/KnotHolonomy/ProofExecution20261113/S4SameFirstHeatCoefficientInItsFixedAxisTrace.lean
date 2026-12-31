import KnotHolonomy.ProofExecution20261113.S4FixedSurfaceSpinHeatCoefficients
import KnotHolonomy.ProofExecution20261113.S4ActualNormalChartsMatchTheFixedAxisTube
import KnotHolonomy.ProofExecution20261113.S4SameChiralPotentialHasItsActualCentreMatrix

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3700000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameFirstHeatCoefficientInItsFixedAxisTrace

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B750:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4c801d798ed9_B750_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B750" then
    IO.FS.withFile "B750_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private def nativeBetaZetaShape (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let z ← Lean.Core.betaReduce (← Lean.Meta.zetaReduce e)
  Lean.Core.transform z (pre := fun q => do
    match q with
    | .mdata _ body => return .visit body
    | .const name levels => return .done (.const name (levels.map Lean.Level.normalize))
    | .sort level => return .done (.sort level.normalize)
    | _ => return .continue)

-- Compose the actual parent premise with the local proof after checking their
-- shapes by β/ζ and universe normalization. Lean's kernel checks the application.
private def bindSamePotential : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.getLCtx
    let some source := ctx.findFromUserName? (Lean.Name.mkSimple "hVpot")
      | throwError "missing original chiral potential premise"
    let some producer := ctx.findFromUserName? (Lean.Name.mkSimple "centreFrame")
      | throwError "missing original B746 centre theorem after frame arguments"
    let parentType ← Lean.Meta.whnf producer.type
    let .forallE _ input output _ := parentType.consumeMData
      | throwError "expected the original potential argument of B746"
    let supplied ← nativeBetaZetaShape source.type
    let expected ← nativeBetaZetaShape input
    unless supplied.eqv expected do
      throwError "original B746 and B750 potential premises differ after β/ζ normalization"
    let proof := Lean.mkFVar source.fvarId
    let value := Lean.mkApp (Lean.mkFVar producer.fvarId) proof
    let goal ← Lean.Elab.Tactic.getMainGoal
    let (_, newGoal) ← goal.note (Lean.Name.mkSimple "centrePotential") value (some (output.instantiate1 proof))
    Lean.Elab.Tactic.replaceMainGoal [newGoal]

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_same_first_heat_coefficient_has_its_exact_fixed_axis_trace :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b : S4StereographicMetric.S4) (c : Bool) (y : E4) (N : E4 × E4 → S4StereographicMetric.S4),
  (∀ z : E4 × E4, (N z : E5) =
    Real.cos ‖z.1‖ • ((S4StereographicMetric.sphereMap c z.2 : S4StereographicMetric.S4) : E5) +
      Real.sinc ‖z.1‖ • ((S4StereographicMetric.conformalFactor z.2)⁻¹ •
        S4StereographicMetric.ambientDerivative c z.2 z.1)) →
  S4StereographicMetric.sphereMap c y ∈ RoundS4CyclicGeometry.axis →
  let x := N (0,y);
  x ∈ S4LocalTwistedCharts.plusBase E a b →
  x ∈ S4LocalTwistedCharts.minusBase E a b →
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
∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  let nD := fun (i : Fin 4) (z : E4 × E4) => fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (S4StereographicMetric.basis i);
  let gram : E4 × E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j => inner ℝ (nD i z) (nD j z);
  let gi := fun (i j : Fin 4) (z : E4 × E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z)) i j;
  let tN := fun (i : Fin 4) (z : E4 × E4) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
  let dG := fun (i : Fin 4) (f : E4 × E4 → Matrix (Fin 2) (Fin 2) ℂ) (z : E4 × E4) => fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (S4StereographicMetric.basis i);
  let γG := fun (i : Fin 4) (z : E4 × E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tN i z);
  let F := fun (i j : Fin 4) =>
    dG i (γG j) (0,y) - dG j (γG i) (0,y) +
      γG i (0,y) * γG j (0,y) - γG j (0,y) * γG i (0,y);
  let Cmat := fun i : Fin 4 => S4NativeClifford.nativeClifford x (tN i (0,y));
    let readM := fun (J : F₈ ≃ₗ[ℂ] H) (L : F₈ →L[ℂ] F₈) =>
      LinearMap.toMatrixAlgEquiv hBasis (J.toLinearMap.comp (L.toLinearMap.comp J.symm.toLinearMap));
    let K := Matrix (Fin 2) (Fin 2) ℂ;
    let pullGauge := fun (T : K) =>
      (e.symmL ℂ x).toLinearMap.comp
        ((S4NativeSpinBundles.matrixActionComplex T).toLinearMap.comp
          (e.continuousLinearMapAt ℂ x).toLinearMap);
    let readP := fun (s : TwistedPlus E x) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cp x j) s) : C);
    let readMch := fun (s : TwistedMinus E x) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (cm x j) s) : C);
    let curvP := fun (i k j l : Fin 4) (u : C) =>
      readP (S4TwistedClifford.twistedCliffordMinus E x (tN i (0,y))
        (S4TwistedClifford.twistedCliffordPlus E x (tN j (0,y))
          (TensorProduct.map LinearMap.id (pullGauge (F k l)) (unP x u))));
    let curvM := fun (i k j l : Fin 4) (u : C) =>
      readMch (S4TwistedClifford.twistedCliffordPlus E x (tN i (0,y))
        (S4TwistedClifford.twistedCliffordMinus E x (tN j (0,y))
          (TensorProduct.map LinearMap.id (pullGauge (F k l)) (unM x u))));
    let potMatrix := (3 : ℂ) • (1 : W) + (1 / 2 : ℂ) •
      ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
        (gi i k (0,y) * gi j l (0,y)) • Matrix.kronecker (Cmat i * Cmat j) (F k l);
    let ordered := ∑ i : Fin 4, ∑ j : Fin 4,
      if i < j then Matrix.kronecker (Cmat i * Cmat j) (F i j) else (0 : W);
    ∀ (J : F₈ ≃ₗ[ℂ] H) (Vpot U₁ : F₈ →L[ℂ] F₈),
      (∀ z w : C, J (Xi (WithLp.toLp 2 (z,w))) = rT (eP x (unP x z) + eM x (unM x w))) →
      (∀ u : Pair,
        let v := WithLp.ofLp u;
        Vpot (Xi u) = Xi (WithLp.toLp 2
          ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
            (gi i k (0,y) * gi j l (0,y)) • curvP i k j l v.1,
           (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
            (gi i k (0,y) * gi j l (0,y)) • curvM i k j l v.2))) →
      U₁ = (2 : ℝ) • (1 : F₈ →L[ℂ] F₈) - Vpot →
      readM J Vpot = potMatrix ∧ potMatrix = (3 : ℂ) • (1 : W) + ordered ∧
      readM J U₁ = -(1 : W) - ordered ∧
      ∀ (θ : ℝ) (d : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x),
        let D := LinearMap.toMatrixAlgEquiv
          (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
          ((e.continuousLinearMapAt ℂ x).toLinearMap.comp
            (d.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap));
        Matrix.trace
            (Matrix.kronecker (S4AmbientClifford.G (x : E5)) (1 : K) *
              Matrix.kronecker (S4AmbientClifford.U θ) D * readM J U₁) =
          4 * (Real.sin (θ / 2) : ℂ) * Matrix.trace (D * F 0 1) := by
  intro E
  run_tac do liftM (recordBoundary "BOUND_ORIGINAL_BUNDLE")
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  run_tac do liftM (recordBoundary "SAME_CHIRAL_DICTIONARIES")
  intro a b c y N hN hAxis x hxP hxM B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm unP unM
    A nD gram gi tN dG γG F Cmat readM K pullGauge readP readMch curvP curvM
    potMatrix ordered J Vpot U₁ hJ hVpot hU₁
  run_tac do liftM (recordBoundary "LITERAL_OPERATOR_INPUTS_BOUND")
  have centreAt :=
    S4SameChiralPotentialHasItsActualCentreMatrix.the_original_chiral_potential_reads_the_same_cartan_matrix_at_the_centre.{u}
      E a b c y N hN hxP hxM
  run_tac do liftM (recordBoundary "B746_NATIVE_CHART_ARGUMENTS")
  have centreOperators := centreAt A J Vpot U₁
  run_tac do liftM (recordBoundary "B746_NATIVE_OPERATOR_ARGUMENTS")
  have centreFrame := centreOperators hJ
  run_tac do liftM (recordBoundary "B746_SAME_FRAME_VALUE")
  run_tac bindSamePotential
  run_tac do liftM (recordBoundary "B746_SAME_CHIRAL_POTENTIAL_VALUE")
  have centreResult := centrePotential hU₁
  have hV : readM J Vpot = potMatrix := centreResult.1
  have hOrdered : potMatrix = (3 : ℂ) • (1 : W) + ordered := centreResult.2.1
  have hFirst : readM J U₁ = -(1 : W) - ordered := centreResult.2.2
  run_tac do liftM (recordBoundary "SAME_B746_POTENTIAL_AND_FIRST_MATRIX")
  refine ⟨hV, hOrdered, hFirst, ?_⟩
  have axisData :=
    S4ActualNormalChartsMatchTheFixedAxisTube.the_same_actual_local_normal_chart_matches_the_fixed_axis_tube
      E A b c y N hN hAxis
  obtain ⟨hxAxis, frame, hFrame, hOrientation, hRound, hNormals⟩ := axisData.2.2.2
  have hColumn (i : Fin 4) : frame i = tN i (0,y) := hFrame i
  have hNormal₂ : S4OutwardNativeOrientation.ambientColumn x (tN 2 (0,y)) =
      EuclideanSpace.single 3 (1 : ℝ) :=
    (congrArg (S4OutwardNativeOrientation.ambientColumn x) (hColumn 2).symm).trans hNormals.2.1
  have hNormal₃ : S4OutwardNativeOrientation.ambientColumn x (tN 3 (0,y)) =
      EuclideanSpace.single 4 (1 : ℝ) :=
    (congrArg (S4OutwardNativeOrientation.ambientColumn x) (hColumn 3).symm).trans hNormals.2.2.1
  have hRoundT (i j : Fin 4) :
      S4StereographicMetric.roundInner x (tN i (0,y)) (tN j (0,y)) =
        if i = j then 1 else 0 := by
    rw [← hColumn i, ← hColumn j]
    exact hRound i j
  have hGrade : -(Cmat 0 * Cmat 1 * Cmat 2 * Cmat 3) = S4AmbientClifford.G (x : E5) := by
    have hv := S4NativeClifford.OutwardVolume.native_outward_volume x frame hOrientation hRound
    simpa only [hColumn] using hv
  run_tac do liftM (recordBoundary "SAME_FIXED_AXIS_AND_ORDERED_OUTWARD_NORMALS")
  intro θ d D
  have hSpin :=
    (S4FixedSurfaceSpinHeatCoefficients.fixed_surface_u1_same_actual_curvature_supertrace
      x (fun i => tN i (0,y)) hxAxis hNormal₂ hNormal₃ hRoundT θ D F).2.2
  change Matrix.trace
      (Matrix.kronecker (-(Cmat 0 * Cmat 1 * Cmat 2 * Cmat 3)) (1 : K) *
        Matrix.kronecker (S4AmbientClifford.U θ) D * (-(1 : W) - ordered)) =
    4 * (Real.sin (θ / 2) : ℂ) * Matrix.trace (D * F 0 1) at hSpin
  rw [hGrade, ← hFirst] at hSpin
  exact hSpin

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameFirstHeatCoefficientInItsFixedAxisTrace
