import KnotHolonomy.ProofExecution20261113.S4SameFirstHeatCoefficientInItsFixedAxisTrace

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix ComplexConjugate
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

namespace KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisHeatTraceUsesItsSpectralLine

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B770:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_02b34a6ec432_B770_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev GaugeMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def firstCoordinateProjection : GaugeMatrix := Matrix.diagonal ![1,0]

private theorem diagonal_spectral_projection (a b : ℂ) (hab : a ≠ b) :
    (a-b)⁻¹ • (Matrix.diagonal ![a,b] - b • (1 : GaugeMatrix)) =
      firstCoordinateProjection := by
  have h : a - b ≠ 0 := sub_ne_zero.mpr hab
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [firstCoordinateProjection, Matrix.diagonal, h]

private theorem first_projection_idempotent :
    firstCoordinateProjection * firstCoordinateProjection = firstCoordinateProjection := by
  unfold firstCoordinateProjection
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem diagonal_spectral_power (a b : ℂ) (r : ℕ) :
    (Matrix.diagonal ![a,b]) ^ r =
      a ^ r • firstCoordinateProjection + b ^ r • (1 - firstCoordinateProjection) := by
  rw [Matrix.diagonal_pow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [firstCoordinateProjection, Matrix.diagonal]

private theorem diagonal_line_trace (F : GaugeMatrix) :
    Matrix.trace (firstCoordinateProjection * F) = F 0 0 := by
  simp [firstCoordinateProjection, Matrix.trace, Fin.sum_univ_two, Matrix.diagonal_mul]

private theorem chart_basis_read {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (q : V ≃ₗ[ℂ] W) (b : Basis (Fin 2) ℂ W)
    (T : V →ₗ[ℂ] V) :
    LinearMap.toMatrixAlgEquiv b (q.toLinearMap.comp (T.comp q.symm.toLinearMap)) =
      LinearMap.toMatrixAlgEquiv (b.map q.symm) T := by
  ext i j
  simp only [LinearMap.toMatrixAlgEquiv_apply,
    LinearMap.comp_apply, Basis.map_apply]
  rfl

private theorem spectral_decomposition {V : Type*} [AddCommGroup V] [Module ℂ V]
    (be bc : Basis (Fin 2) ℂ V) (T : V →ₗ[ℂ] V) (a b : ℂ) (hab : a ≠ b)
    (ha : T (be 0) = a • be 0) (hb : T (be 1) = b • be 1) :
    let D := LinearMap.toMatrixAlgEquiv bc T
    let P := (a-b)⁻¹ • (D - b • (1 : GaugeMatrix))
    P * P = P ∧ ∀ r : ℕ, D ^ r = a ^ r • P + b ^ r • (1-P) := by
  intro D P
  let readEig := LinearMap.toMatrixAlgEquiv be
  let readChart := LinearMap.toMatrixAlgEquiv bc
  let convert := readEig.symm.trans readChart
  have hEig (j : Fin 2) : T (be j) = (![a,b] : Fin 2 → ℂ) j • be j := by
    fin_cases j
    · simpa using ha
    · simpa using hb
  have hDiag : readEig T = Matrix.diagonal ![a,b] := by
    ext i j
    change (LinearMap.toMatrixAlgEquiv be T) i j = _
    by_cases he : i = j
    · subst j
      simp [LinearMap.toMatrixAlgEquiv_apply, hEig]
    · simp [LinearMap.toMatrixAlgEquiv_apply, hEig, Matrix.diagonal, he]
  have hChart : D = convert (Matrix.diagonal ![a,b]) := by
    rw [← hDiag]
    change readChart T = readChart (readEig.symm (readEig T))
    rw [AlgEquiv.symm_apply_apply]
  have hProjection : P = convert firstCoordinateProjection := by
    rw [← diagonal_spectral_projection a b hab]
    simp only [P, hChart, map_smul, map_one, map_sub]
  refine ⟨?_, ?_⟩
  · rw [hProjection, ← map_mul, first_projection_idempotent]
  · intro r
    calc
      D ^ r = convert ((Matrix.diagonal ![a,b]) ^ r) := by rw [hChart, map_pow]
      _ = convert (a ^ r • firstCoordinateProjection + b ^ r • (1-firstCoordinateProjection)) :=
        congrArg convert (diagonal_spectral_power a b r)
      _ = a ^ r • P + b ^ r • (1-P) := by
        simp only [map_add, map_smul, map_sub, map_one, hProjection]

private theorem trace_of_power_split (D P F : GaugeMatrix) (a b : ℂ) (r : ℕ)
    (hpow : D ^ r = a ^ r • P + b ^ r • (1-P)) (hF : Matrix.trace F = 0) :
    Matrix.trace (D ^ r * F) = (a ^ r - b ^ r) * Matrix.trace (P * F) := by
  simp only [hpow, add_mul, smul_mul_assoc, sub_mul, one_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_sub, hF, zero_sub, smul_eq_mul]
  ring

run_cmd recordBoundary "SPECTRAL_PROJECTION_AND_ALL_POWERS_CHECKED"

end KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisHeatTraceUsesItsSpectralLine

/- The fixed contract retains its matrix-space alias W. -/
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisHeatTraceUsesItsSpectralLine

universe u

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_fixed_axis_heat_trace_uses_its_original_spectral_line :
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
      Matrix.trace (F 0 1) = 0 →
      ∀ (eigFirst eigOther : ℂ), eigFirst ≠ eigOther →
      ∀ (d : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x)
        (eigBasis : Basis (Fin 2) ℂ (E.Fiber x)),
        d (eigBasis 0) = eigFirst • eigBasis 0 →
        d (eigBasis 1) = eigOther • eigBasis 1 →
      let Mcoord := fun (g : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x) =>
        LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
          ((e.continuousLinearMapAt ℂ x).toLinearMap.comp
            (g.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap));
      let D := Mcoord d;
      let proj := (eigFirst - eigOther)⁻¹ • (D - eigOther • (1 : K));
      let line := Matrix.trace (proj * F 0 1);
      proj * proj = proj ∧
      (D = Matrix.diagonal ![eigFirst,eigOther] → line = F 0 1 0 0) ∧
      ∀ (r : ℕ) (θ : ℝ) (dr : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x),
        (∀ s, dr s = (d^[r]) s) →
        Mcoord dr = D ^ r ∧
        Matrix.trace (Mcoord dr * F 0 1) = (eigFirst ^ r - eigOther ^ r) * line ∧
        Matrix.trace
            (Matrix.kronecker (S4AmbientClifford.G (x : E5)) (1 : K) *
              Matrix.kronecker (S4AmbientClifford.U θ) (Mcoord dr) * readM J U₁) =
          (4 * (Real.sin (θ / 2) : ℂ)) * (eigFirst ^ r - eigOther ^ r) * line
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
  intro a b c y N hN hAxis x hxP hxM B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm unP unM
    A nD gram gi tN dG γG F readM K pullGauge readP readMch curvP curvM J Vpot U₁ hJ hPot hU₁ hTraceF
  run_tac do liftM (recordBoundary "ACTUAL_B750_ARGUMENTS_READY")
  have hFixedHeat :=
    S4SameFirstHeatCoefficientInItsFixedAxisTrace.the_same_first_heat_coefficient_has_its_exact_fixed_axis_trace
      E a b c y N hN hAxis hxP hxM A J Vpot U₁ hJ
      (by
        run_tac do
          Lean.Elab.Tactic.closeMainGoalUsing `useOriginalPotential fun expected _ => do
            liftM (recordBoundary "ACTUAL_B750_POTENTIAL_COMPARISON_BEGIN")
            let witness := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hPot).fvarId
            let original ← Lean.Meta.inferType witness
            let started ← liftM IO.getNumHeartbeats
            let linked ← withTheReader Lean.Core.Context
              (fun ctx => {ctx with initHeartbeats := started, maxHeartbeats := 100000000}) do
              Lean.Meta.withReducible do
                let a ← Lean.Meta.whnf original
                let e ← Lean.Meta.whnf expected
                if a == e then pure true else Lean.Meta.isDefEq a e
            unless linked do throwError "B750's potential differs from the original fixed-axis input"
            liftM (recordBoundary "ACTUAL_B750_POTENTIAL_COMPARISON_CHECKED")
            pure witness)
      hU₁
  run_tac do liftM (recordBoundary "ACTUAL_B750_SAME_FIRST_COEFFICIENT_LINKED")
  intro eigFirst eigOther hDifferent d eigBasis hFirst hOther Mcoord D proj line
  have hxGauge : x ∈ e.baseSet := hxP.2
  let chart := e.linearEquivAt ℂ x hxGauge
  let bstd := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let bc := bstd.map chart.symm
  let reading := LinearMap.toMatrixAlgEquiv bc
  let T : Module.End ℂ (E.Fiber x) := d.toLinearEquiv.toLinearMap
  have hForward : (e.continuousLinearMapAt ℂ x).toLinearMap = chart.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hxGauge v
  have hBack : (e.symmL ℂ x).toLinearMap = chart.symm.toLinearMap := by
    apply LinearMap.ext
    intro v
    exact Bundle.Trivialization.symmL_apply e hxGauge v
  have hMcoord (g : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x) :
      Mcoord g = reading g.toLinearEquiv.toLinearMap := by
    dsimp only [Mcoord]
    rw [hForward, hBack]
    exact chart_basis_read chart bstd g.toLinearEquiv.toLinearMap
  have hDChart : D = reading T := hMcoord d
  have hSpectral : proj * proj = proj ∧
      ∀ r : ℕ, D ^ r = eigFirst ^ r • proj + eigOther ^ r • (1-proj) := by
    dsimp only [proj]
    rw [hDChart]
    exact spectral_decomposition eigBasis bc T eigFirst eigOther hDifferent hFirst hOther
  run_tac do liftM (recordBoundary "ACTUAL_CHART_EIGENLINE_AND_POWER_SPLIT")
  refine ⟨hSpectral.1, ?_, ?_⟩
  · intro hDiag
    have hProj : proj = firstCoordinateProjection := by
      dsimp only [proj]
      rw [hDiag]
      exact diagonal_spectral_projection eigFirst eigOther hDifferent
    simpa only [line, hProj] using diagonal_line_trace (F 0 1)
  · intro r θ dr hIter
    have hDr : dr.toLinearEquiv.toLinearMap = T ^ r := by
      ext s
      change dr s = (T ^ r) s
      rw [Module.End.pow_apply]
      exact hIter s
    have hPow : Mcoord dr = D ^ r := by
      rw [hMcoord dr, hDr, map_pow, ← hDChart]
    have hTrace : Matrix.trace (Mcoord dr * F 0 1) = (eigFirst ^ r - eigOther ^ r) * line :=
      (congrArg (fun Q : K => Matrix.trace (Q * F 0 1)) hPow).trans
        (trace_of_power_split D proj (F 0 1) eigFirst eigOther r (hSpectral.2 r) hTraceF)
    refine ⟨hPow, hTrace, ?_⟩
    have hActualHeat : Matrix.trace
        (Matrix.kronecker (S4AmbientClifford.G (x : E5)) (1 : K) *
          Matrix.kronecker (S4AmbientClifford.U θ) (Mcoord dr) * readM J U₁) =
        4 * (Real.sin (θ / 2) : ℂ) * Matrix.trace (Mcoord dr * F 0 1) :=
      hFixedHeat.2.2.2 θ dr
    simpa only [hTrace, mul_assoc] using hActualHeat

run_cmd recordBoundary "ACTUAL_SPECTRAL_LINE_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisHeatTraceUsesItsSpectralLine
