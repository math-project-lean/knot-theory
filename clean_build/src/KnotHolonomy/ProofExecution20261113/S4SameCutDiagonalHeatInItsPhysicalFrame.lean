import KnotHolonomy.ProofExecution20261113.S4SameSpectralTraceInActualLocalTensorFrames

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

namespace KnotHolonomy.ProofExecution20261113.S4SameCutDiagonalHeatInItsPhysicalFrame

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B767:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1b5e0009398d_B767_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B767" then
    IO.FS.withFile "B767_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem framesEqualOnPairs
    {C F H : Type*}
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (f g : F ≃L[ℂ] H)
    (h : ∀ z w : C, f (Xi (WithLp.toLp 2 (z,w))) = g (Xi (WithLp.toLp 2 (z,w)))) :
    f = g := by
  apply ContinuousLinearEquiv.ext
  funext v
  obtain ⟨q, rfl⟩ := Xi.surjective v
  simpa only [Prod.eta, WithLp.toLp_ofLp] using h (WithLp.ofLp q).1 (WithLp.ofLp q).2

private theorem matrixInMappedBasis
    {ι F H : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup H] [Module ℂ H]
    (basis : Basis ι ℂ H) (J : F ≃ₗ[ℂ] H) (Q : F →ₗ[ℂ] F) :
    LinearMap.toMatrixAlgEquiv (basis.map J.symm) Q =
      LinearMap.toMatrixAlgEquiv basis (J.toLinearMap.comp (Q.comp J.symm.toLinearMap)) := by
  ext i j
  simp only [LinearMap.toMatrixAlgEquiv_apply, Basis.map_apply]
  rfl

run_cmd recordBoundary "SURJECTIVE_COORDINATES_AND_PULLED_BACK_MATRIX"



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_cut_diagonal_heat_coefficients_have_their_actual_traces :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  ∀ (a b p : S4),
  p ∈ S4LocalTwistedCharts.plusBase E a b →
  p ∈ S4LocalTwistedCharts.minusBase E a b →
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
∀ (Jp : F₈ ≃L[ℂ] H),
  (∀ z w : C, Jp (Xi (WithLp.toLp 2 (z,w))) = rT (eP p (unP p z) + eM p (unM p w))) →
∀ (n : ℕ),
  let Ca := EuclideanSpace ℂ (Fin n);
  let Fa := EuclideanSpace ℂ (Fin (n+n));
  ∀ (IP : ∀ p : S4, TwistedPlus E p →ₗᵢ[ℂ] Ca)
    (IM : ∀ p : S4, TwistedMinus E p →ₗᵢ[ℂ] Ca)
    (JP : ∀ p : S4, Ca →ₗ[ℂ] TwistedPlus E p)
    (JM : ∀ p : S4, Ca →ₗ[ℂ] TwistedMinus E p)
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
  ∀ (χ : ℝ) (U : ℕ → F₈ →L[ℂ] F₈) (Uloc : ℕ → Fa →L[ℂ] Fa),
    let L := fun (Q : F₈ →L[ℂ] F₈) =>
      ((Gp.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hp);
    (∀ j : ℕ, Uloc j = χ • L (U j)) →
    let readMat := fun (Q : F₈ →L[ℂ] F₈) => LinearMap.toMatrixAlgEquiv
      (hBasis.map Jp.symm.toLinearEquiv) Q.toLinearMap;
    ∀ j : ℕ,
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp (Uloc j).toLinearMap) =
        (χ : ℂ) * Matrix.trace (grade p * readMat (U j)) := by
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hpP hpM B I C Pair F₈ H idx Xi e V tBasis hBasis rT eP eM cp cm unP unM
    grade Jp hJp n Ca Fa IP IM JP JM XiA Ga hGa Gp Hp hGp hHp hLeft χ U Uloc L hCut readMat
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  obtain ⟨J, hJ, hTrace⟩ :=
    S4SameSpectralTraceInActualLocalTensorFrames.the_actual_spectral_trace_reads_the_same_local_tensor_kernel
      E a b p p hpP hpM hpP hpM
  have hp : p ∈ ({p,p} : Set S4) := Set.mem_insert p _
  have hFrame : Jp = (J p).toContinuousLinearEquiv := by
    apply framesEqualOnPairs Xi
    intro z w
    exact (hJp z w).trans ((hJ p hp z w).symm)
  have hReadMat (Q : F₈ →L[ℂ] F₈) :
      readMat Q = LinearMap.toMatrixAlgEquiv hBasis
        ((J p).toLinearMap.comp (Q.toLinearMap.comp (J p).symm.toLinearMap)) := by
    dsimp only [readMat]
    rw [hFrame]
    exact matrixInMappedBasis hBasis (J p) Q.toLinearMap
  run_tac do liftM (recordBoundary "SAME_B725_FRAME_AND_PHYSICAL_BASIS")
  have hDiag := (hTrace n IP IM JP JM XiA Ga hGa Gp Gp Hp hGp hGp hHp hLeft).2.2 rfl
  have hUncut (Q : F₈ →L[ℂ] F₈) :
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp (L Q).toLinearMap) =
        Matrix.trace (grade p * readMat Q) := by
    rw [hReadMat Q]
    exact hDiag Q
  run_tac do liftM (recordBoundary "SAME_ACTUAL_UNCUT_DIAGONAL_TRACE")
  intro j
  have hScaled :
      Ga.toLinearMap.comp (Uloc j).toLinearMap =
        (χ : ℂ) • (Ga.toLinearMap.comp (L (U j)).toLinearMap) := by
    rw [hCut j]
    apply LinearMap.ext
    intro z
    change Ga (χ • L (U j) z) = (χ : ℂ) • Ga (L (U j) z)
    calc
      Ga (χ • L (U j) z) = χ • Ga (L (U j) z) :=
        ContinuousLinearMap.map_smul_of_tower Ga χ _
      _ = (χ : ℂ) • Ga (L (U j) z) :=
        RCLike.real_smul_eq_coe_smul (K := ℂ) χ _
  rw [hScaled, map_smul, smul_eq_mul, hUncut]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameCutDiagonalHeatInItsPhysicalFrame
