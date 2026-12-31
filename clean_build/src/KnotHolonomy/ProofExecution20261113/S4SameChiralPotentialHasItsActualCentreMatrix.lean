import KnotHolonomy.ProofExecution20261113.S4SameSpectralTraceInActualLocalTensorFrames
import KnotHolonomy.ProofExecution20261113.S4SameNormalCenterIdentityHeatTrace

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameChiralPotentialHasItsActualCentreMatrix

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B746:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2b57431a00b9_B746_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B746" then
    IO.FS.withFile "B746_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem columns_span
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (c : ι → V) (hRec : ∀ z : V, (∑ j, inner ℂ (c j) z • c j) = z) :
    ⊤ ≤ Submodule.span ℂ (Set.range c) := by
  intro z _
  rw [← hRec z]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

private def columnEquiv
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (c : ι → V) (hOrtho : Orthonormal ℂ c)
    (hRec : ∀ z : V, (∑ j, inner ℂ (c j) z • c j) = z) :
    EuclideanSpace ℂ ι ≃ₗ[ℂ] V :=
  (EuclideanSpace.basisFun ι ℂ).toBasis.equiv
    (OrthonormalBasis.mk hOrtho (columns_span c hRec)).toBasis (Equiv.refl ι)

private theorem columnEquiv_value
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (c : ι → V) (hOrtho : Orthonormal ℂ c)
    (hRec : ∀ z : V, (∑ j, inner ℂ (c j) z • c j) = z) (z : EuclideanSpace ℂ ι) :
    columnEquiv c hOrtho hRec z = ∑ j, z j • c j := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  let e := columnEquiv c hOrtho hRec
  have hb : (∑ j, z j • b j) = z := b.sum_repr z
  have he (i : ι) : e (b i) = c i := by
    change b.equiv (OrthonormalBasis.mk hOrtho (columns_span c hRec)).toBasis (Equiv.refl ι) (b i) = _
    rw [Basis.equiv_apply]
    exact congrFun (OrthonormalBasis.coe_mk hOrtho (columns_span c hRec)) i
  calc
    e z = e (∑ j, z j • b j) := congrArg e hb.symm
    _ = _ := by simp only [map_sum, map_smul, he]

private theorem readPotential_blocks
    {η ι : Type*} [Fintype η] [Fintype ι] [DecidableEq ι]
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    (P M : X →ₗ[ℂ] EuclideanSpace ℂ ι)
    (weight : η → η → η → η → ℝ) (Q : η → η → η → η → Matrix ι ι ℂ)
    (cP cM : η → η → η → η → X → X)
    (hP : ∀ i k j l x, P (cP i k j l x) = Matrix.toEuclideanLin (Q i k j l) (P x))
    (hM : ∀ i k j l x, M (cM i k j l x) = Matrix.toEuclideanLin (Q i k j l) (M x))
    (x y : X) :
    P ((3 : ℂ) • x + (1 / 2 : ℂ) • ∑ i, ∑ k, ∑ j, ∑ l, weight i k j l • cP i k j l x) +
      M ((3 : ℂ) • y + (1 / 2 : ℂ) • ∑ i, ∑ k, ∑ j, ∑ l, weight i k j l • cM i k j l y) =
      Matrix.toEuclideanLin
        ((3 : ℂ) • (1 : Matrix ι ι ℂ) + (1 / 2 : ℂ) •
          ∑ i, ∑ k, ∑ j, ∑ l, weight i k j l • Q i k j l) (P x + M y) := by
  let T := (Matrix.toEuclideanLin : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)
  change _ = T _ _
  have hOne : T (1 : Matrix ι ι ℂ) = LinearMap.id := Matrix.toLpLin_one 2
  have hReal (r : ℝ) (A : Matrix ι ι ℂ) : T (r • A) = r • T A :=
    T.toLinearMap.map_smul_of_tower r A
  have applySum (F : η → EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (a : EuclideanSpace ℂ ι) :
      (∑ i, F i) a = ∑ i, F i a := by
    exact LinearMap.sum_apply _ _ _
  simp only [map_add, map_smul, map_sum, LinearMap.map_smul_of_tower, hP, hM, hOne, hReal,
    LinearMap.add_apply, LinearMap.smul_apply, applySum, LinearMap.id_apply]
  abel

private theorem read_conjugated_potential {ι Y : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (J : Y ≃ₗ[ℂ] EuclideanSpace ℂ ι) (L : Y →L[ℂ] Y) (V : Matrix ι ι ℂ)
    (h : ∀ y, J (L y) = Matrix.toEuclideanLin V (J y)) :
    LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis
      (J.toLinearMap.comp (L.toLinearMap.comp J.symm.toLinearMap)) = V := by
  have hL : J.toLinearMap.comp (L.toLinearMap.comp J.symm.toLinearMap) =
      Matrix.toEuclideanLin V := by
    ext z : 1
    change J (L (J.symm z)) = Matrix.toEuclideanLin V z
    rw [h, J.apply_symm_apply]
  rw [hL]
  change LinearMap.toMatrix (EuclideanSpace.basisFun ι ℂ).toBasis
    (EuclideanSpace.basisFun ι ℂ).toBasis (Matrix.toEuclideanLin V) = V
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

private theorem read_sub_potential {ι Y : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    (J : Y ≃ₗ[ℂ] EuclideanSpace ℂ ι) (L : Y →L[ℂ] Y) :
    let read := fun (T : Y →L[ℂ] Y) =>
      LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis
        (J.toLinearMap.comp (T.toLinearMap.comp J.symm.toLinearMap))
    read ((2 : ℝ) • (1 : Y →L[ℂ] Y) - L) = (2 : ℂ) • (1 : Matrix ι ι ℂ) - read L := by
  intro read
  let conjugatedAction := fun (T : Y →L[ℂ] Y) => J.toLinearMap.comp (T.toLinearMap.comp J.symm.toLinearMap)
  let Tmat := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun ι ℂ).toBasis
  change Tmat (conjugatedAction ((2 : ℝ) • (1 : Y →L[ℂ] Y) - L)) =
      (2 : ℂ) • (1 : Matrix ι ι ℂ) - Tmat (conjugatedAction L)
  have hConj : conjugatedAction ((2 : ℝ) • (1 : Y →L[ℂ] Y) - L) =
      (2 : ℂ) • (1 : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) - conjugatedAction L := by
    ext z : 1
    change J ((2 : ℝ) • J.symm z - L (J.symm z)) =
      (2 : ℂ) • z - J (L (J.symm z))
    simp only [two_smul, map_sub, map_add, J.apply_symm_apply]
  rw [hConj, map_sub, map_smul, map_one]

private theorem two_sub_three {X : Type*} [AddCommGroup X] [Module ℂ X] (z w : X) :
    (2 : ℂ) • z - ((3 : ℂ) • z + w) = -z - w := by
  rw [show (3 : ℂ) = 2 + 1 by norm_num, add_smul, one_smul]
  abel

run_cmd recordBoundary "FINITE_UNITARY_BLOCK_AND_MATRIX_READBACK_ALGEBRA"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem the_original_chiral_potential_reads_the_same_cartan_matrix_at_the_centre :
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
      readM J U₁ = -(1 : W) - ordered := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c y N hN x hxP hxM B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm unP unM
    A nD gram gi tN dG γG F Cmat readM K pullGauge readP readMch curvP curvM
    potMatrix ordered J Vpot U₁ hJ hVpot hU₁
  obtain ⟨hOrthoP, hColsP⟩ := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 x hxP
  obtain ⟨hOrthoM, hColsM⟩ := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 x hxM
  have hRecP (s : TwistedPlus E x) : (∑ j : B, inner ℂ (cp x j) s • cp x j) = s := (hColsP s).1
  have hRecM (s : TwistedMinus E x) : (∑ j : B, inner ℂ (cm x j) s • cm x j) = s := (hColsM s).1
  have hReadP (s : TwistedPlus E x) : unP x (readP s) = s := hRecP s
  have hReadM (s : TwistedMinus E x) : unM x (readMch s) = s := hRecM s
  let up : C ≃ₗ[ℂ] TwistedPlus E x := columnEquiv (cp x) hOrthoP hRecP
  let um : C ≃ₗ[ℂ] TwistedMinus E x := columnEquiv (cm x) hOrthoM hRecM
  let repP : C →ₗ[ℂ] H := rT.toLinearMap.comp ((eP x).comp up.toLinearMap)
  let repM : C →ₗ[ℂ] H := rT.toLinearMap.comp ((eM x).comp um.toLinearMap)
  have hRepP (z : C) : repP z = rT (eP x (unP x z)) :=
    congrArg (fun s => rT (eP x s)) (columnEquiv_value (cp x) hOrthoP hRecP z)
  have hRepM (w : C) : repM w = rT (eM x (unM x w)) :=
    congrArg (fun s => rT (eM x s)) (columnEquiv_value (cm x) hOrthoM hRecM w)
  have hJPair (z w : C) : J (Xi (WithLp.toLp 2 (z,w))) = repP z + repM w := by
    rw [hJ, hRepP, hRepM, map_add]
  obtain ⟨_, _, hKroneckerRaw, _, _⟩ :=
    S4SameUnitaryHeatColumnsInAmbientTensorBasis.the_same_chiral_heat_columns_use_the_original_ambient_tensor_matrix
      E a b x hxP hxM
  have hKronecker (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (M : K) (v : V) :
      rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin M) v) =
        Matrix.toEuclideanLin (Matrix.kronecker S M) (rT v) :=
    hKroneckerRaw S M v
  run_tac do liftM (recordBoundary "SAME_CHIRAL_COLUMN_RECOVERY_AND_AMBIENT_TENSOR_MAP")

  let Q (i k j l : Fin 4) : W := Matrix.kronecker (Cmat i * Cmat j) (F k l)
  let weight (i k j l : Fin 4) : ℝ := gi i k (0,y) * gi j l (0,y)
  let actP (i k j l : Fin 4) (s : TwistedPlus E x) :=
    S4TwistedClifford.twistedCliffordMinus E x (tN i (0,y))
      (S4TwistedClifford.twistedCliffordPlus E x (tN j (0,y))
        (TensorProduct.map LinearMap.id (pullGauge (F k l)) s))
  let actM (i k j l : Fin 4) (s : TwistedMinus E x) :=
    S4TwistedClifford.twistedCliffordPlus E x (tN i (0,y))
      (S4TwistedClifford.twistedCliffordMinus E x (tN j (0,y))
        (TensorProduct.map LinearMap.id (pullGauge (F k l)) s))
  let ambientAction (i k j l : Fin 4) : V →ₗ[ℂ] V :=
    TensorProduct.map (Matrix.toEuclideanLin (Cmat i * Cmat j)) (Matrix.toEuclideanLin (F k l))
  have hPlus (i k j l : Fin 4) (s : TwistedPlus E x) :
      eP x (actP i k j l s) = ambientAction i k j l (eP x s) :=
    (S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_plus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
      E a b x hxP (tN i (0,y)) (tN j (0,y)) (F k l)).2.1 s
  have hMinus (i k j l : Fin 4) (s : TwistedMinus E x) :
      eM x (actM i k j l s) = ambientAction i k j l (eM x s) :=
    (S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_minus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
      E a b x hxM (tN i (0,y)) (tN j (0,y)) (F k l)).2.1 s
  have hCurvP (i k j l : Fin 4) (z : C) :
      repP (curvP i k j l z) = Matrix.toEuclideanLin (Q i k j l) (repP z) := by
    rw [hRepP (curvP i k j l z), hRepP z]
    change rT (eP x (unP x (readP (actP i k j l (unP x z))))) =
      Matrix.toEuclideanLin (Q i k j l) (rT (eP x (unP x z)))
    rw [hReadP, hPlus]
    exact hKronecker (Cmat i * Cmat j) (F k l) (eP x (unP x z))
  have hCurvM (i k j l : Fin 4) (w : C) :
      repM (curvM i k j l w) = Matrix.toEuclideanLin (Q i k j l) (repM w) := by
    rw [hRepM (curvM i k j l w), hRepM w]
    change rT (eM x (unM x (readMch (actM i k j l (unM x w))))) =
      Matrix.toEuclideanLin (Q i k j l) (rT (eM x (unM x w)))
    rw [hReadM, hMinus]
    exact hKronecker (Cmat i * Cmat j) (F k l) (eM x (unM x w))
  run_tac do liftM (recordBoundary "SAME_TWO_CLIFFORD_AND_GAUGE_MATRIX_ACTIONS")

  have hPotPair (z w : C) :
      J (Vpot (Xi (WithLp.toLp 2 (z,w)))) =
        Matrix.toEuclideanLin potMatrix (J (Xi (WithLp.toLp 2 (z,w)))) := by
    have hReadV : Vpot (Xi (WithLp.toLp 2 (z,w))) = Xi (WithLp.toLp 2
        ((3 : ℂ) • z + (1 / 2 : ℂ) • ∑ i, ∑ k, ∑ j, ∑ l, weight i k j l • curvP i k j l z,
         (3 : ℂ) • w + (1 / 2 : ℂ) • ∑ i, ∑ k, ∑ j, ∑ l, weight i k j l • curvM i k j l w)) :=
      hVpot (WithLp.toLp 2 (z,w))
    rw [hReadV, hJPair, hJPair z w]
    exact readPotential_blocks repP repM weight Q curvP curvM hCurvP hCurvM z w
  have hPot (v : F₈) : J (Vpot v) = Matrix.toEuclideanLin potMatrix (J v) := by
    obtain ⟨u, rfl⟩ := Xi.surjective v
    exact hPotPair (WithLp.ofLp u).1 (WithLp.ofLp u).2
  have hRead : readM J Vpot = potMatrix := read_conjugated_potential J Vpot potMatrix hPot
  have hCenter := S4SameNormalCenterIdentityHeatTrace.same_normal_center_has_its_original_identity_heat_trace
    E A b c y N hN
  have hOrdered : potMatrix = (3 : ℂ) • (1 : W) + ordered := hCenter.2.2.2.2.2.1
  run_tac do liftM (recordBoundary "EXACT_B732_NORMAL_CENTRE_AND_ORDERED_CARTAN_CONTRACTION")
  refine ⟨hRead, hOrdered, ?_⟩
  rw [hU₁]
  calc
    _ = (2 : ℂ) • (1 : W) - readM J Vpot := read_sub_potential J Vpot
    _ = -(1 : W) - ordered := by
      rw [hRead, hOrdered]
      exact two_sub_three (1 : W) ordered

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameChiralPotentialHasItsActualCentreMatrix
