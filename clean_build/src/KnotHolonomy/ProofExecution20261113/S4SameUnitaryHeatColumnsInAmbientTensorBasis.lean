import KnotHolonomy.ProofExecution20261113.S4ActualChiralGaugeCliffordPotentialInUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameUnitaryHeatColumnsInAmbientTensorBasis

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B719:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_17da356c7f83_B719_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B719" then
    IO.FS.withFile "B719_RESIDENT_BOUNDARIES.log" .append fun out => do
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

section SplitTensor

variable {A B X E Y : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E] [AddCommGroup Y] [Module ℂ Y]

private def splitTensor
    (iP : A →ₗ[ℂ] X) (iM : B →ₗ[ℂ] X) (pP : X →ₗ[ℂ] A) (pM : X →ₗ[ℂ] B)
    (φ : E →ₗ[ℂ] Y) (ψ : Y →ₗ[ℂ] E)
    (hPP : pP.comp iP = LinearMap.id) (hPM : pP.comp iM = 0)
    (hMP : pM.comp iP = 0) (hMM : pM.comp iM = LinearMap.id)
    (hSum : ∀ x, iP (pP x) + iM (pM x) = x)
    (hLeft : ψ.comp φ = LinearMap.id) (hRight : φ.comp ψ = LinearMap.id) :
    ((A ⊗[ℂ] E) × (B ⊗[ℂ] E)) ≃ₗ[ℂ] (X ⊗[ℂ] Y) := by
  let bP := TensorProduct.map iP φ
  let bM := TensorProduct.map iM φ
  let K := (TensorProduct.map pP ψ).prod (TensorProduct.map pM ψ)
  let D := bP.coprod bM
  refine { toLinearMap := D, invFun := K, left_inv := ?_, right_inv := ?_ }
  · intro z
    apply Prod.ext
    · change TensorProduct.map pP ψ (bP z.1 + bM z.2) = z.1
      simp only [bP, bM, map_add, TensorProduct.map_map, hPP, hPM, hLeft, TensorProduct.map_id,
        TensorProduct.map_zero_left, LinearMap.id_apply, LinearMap.zero_apply, add_zero]
    · change TensorProduct.map pM ψ (bP z.1 + bM z.2) = z.2
      simp only [bP, bM, map_add, TensorProduct.map_map, hMP, hMM, hLeft, TensorProduct.map_id,
        TensorProduct.map_zero_left, LinearMap.id_apply, LinearMap.zero_apply, zero_add]
  · have hDK : D.comp K = LinearMap.id := by
      apply TensorProduct.ext'
      intro x y
      change bP (TensorProduct.map pP ψ (x ⊗ₜ[ℂ] y)) +
        bM (TensorProduct.map pM ψ (x ⊗ₜ[ℂ] y)) = x ⊗ₜ[ℂ] y
      simp only [bP, bM, TensorProduct.map_tmul]
      have h := congrArg (fun T : Y →ₗ[ℂ] Y => T y) hRight
      change φ (ψ y) = y at h
      rw [h, ← TensorProduct.add_tmul, hSum]
    intro z
    exact congrArg (fun T : (X ⊗[ℂ] Y) →ₗ[ℂ] (X ⊗[ℂ] Y) => T z) hDK

end SplitTensor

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

private theorem matrix_in_transported_euclidean_basis
    {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℂ W]
    (j : W ≃ₗ[ℂ] EuclideanSpace ℂ ι) (L : W →ₗ[ℂ] W) (M : Matrix ι ι ℂ)
    (h : ∀ x, j (L x) = Matrix.toEuclideanLin M (j x)) :
    LinearMap.toMatrixAlgEquiv ((EuclideanSpace.basisFun ι ℂ).toBasis.map j.symm) L = M := by
  let b := (EuclideanSpace.basisFun ι ℂ).toBasis
  apply Matrix.ext
  intro i k
  rw [LinearMap.toMatrixAlgEquiv_apply]
  change b.repr (j (L (j.symm (b k)))) i = M i k
  rw [h, j.apply_symm_apply]
  exact matrix_entry_in_euclidean_basis M i k

run_cmd recordBoundary "TENSOR_SPLITTING_AND_STANDARD_KRONECKER_LEMMAS"

set_option linter.style.haveILetI false in
theorem the_same_chiral_heat_columns_use_the_original_ambient_tensor_matrix :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b p : S4StereographicMetric.S4),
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
let phi := (e.continuousLinearMapAt ℂ p).toLinearMap;
let V := H4 ⊗[ℂ] ASDSectors.SU2Model;
let tBasis : Basis I ℂ V := (EuclideanSpace.basisFun (Fin 2 ⊕ Fin 2) ℂ).toBasis.tensorProduct
  (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis;
let hBasis := (EuclideanSpace.basisFun I ℂ).toBasis;
let rT : V ≃ₗ[ℂ] H := tBasis.equiv hBasis (Equiv.refl I);
let eP : TwistedPlus E p →ₗ[ℂ] V :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype phi;
let eM : TwistedMinus E p →ₗ[ℂ] V :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype phi;
let cp := fun j : B =>
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let cm := fun j : B =>
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let rdP := fun z : TwistedPlus E p => (WithLp.toLp 2 (fun j : B => inner ℂ (cp j) z) : C);
let rdM := fun z : TwistedMinus E p => (WithLp.toLp 2 (fun j : B => inner ℂ (cm j) z) : C);
let unP := fun z : C => ∑ j : B, z j • cp j;
let unM := fun z : C => ∑ j : B, z j • cm j;
∃ J : F₈ ≃ₗ[ℂ] H,
  (∀ z w : C, J (Xi (WithLp.toLp 2 (z,w))) = rT (eP (unP z) + eM (unM w))) ∧
  (∀ (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    (F : Matrix (Fin 2) (Fin 2) ℂ) (x : V),
    rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin F) x) =
      Matrix.toEuclideanLin (Matrix.kronecker S F) (rT x)) ∧
  (∀ z w : C, Matrix.toEuclideanLin (Matrix.kronecker (S4AmbientClifford.G (p : E5))
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) (J (Xi (WithLp.toLp 2 (z,w)))) =
    J (Xi (WithLp.toLp 2 (z,-w)))) ∧
  let bJ := hBasis.map J.symm;
  ∀ (v w : TangentSpace (𝓡 4) p) (F : Matrix (Fin 2) (Fin 2) ℂ),
  let cg := (e.symmL ℂ p).toLinearMap.comp ((S4NativeSpinBundles.matrixActionComplex F).toLinearMap.comp phi);
  let ap := fun z : TwistedPlus E p =>
    S4TwistedClifford.twistedCliffordMinus E p v
      (S4TwistedClifford.twistedCliffordPlus E p w (TensorProduct.map LinearMap.id cg z));
  let am := fun z : TwistedMinus E p =>
    S4TwistedClifford.twistedCliffordPlus E p v
      (S4TwistedClifford.twistedCliffordMinus E p w (TensorProduct.map LinearMap.id cg z));
  ∀ L : F₈ →L[ℂ] F₈,
    (∀ x y : C, L (Xi (WithLp.toLp 2 (x,y))) =
      Xi (WithLp.toLp 2 (rdP (ap (unP x)),rdM (am (unM y))))) →
    LinearMap.toMatrixAlgEquiv bJ L.toLinearMap =
      Matrix.kronecker (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w) F := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hpP hpM B I C Pair F₈ H idx Xi e phi V tBasis hBasis rT eP eM cp cm rdP rdM unP unM
  obtain ⟨hOrthoP, hColsP⟩ := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 p hpP
  obtain ⟨hOrthoM, hColsM⟩ := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 p hpM
  have hRecP (z : TwistedPlus E p) : (∑ j : B, inner ℂ (cp j) z • cp j) = z := (hColsP z).1
  have hRecM (z : TwistedMinus E p) : (∑ j : B, inner ℂ (cm j) z • cm j) = z := (hColsM z).1
  have hReadP (z : TwistedPlus E p) : unP (rdP z) = z := hRecP z
  have hReadM (z : TwistedMinus E p) : unM (rdM z) = z := hRecM z
  let up : C ≃ₗ[ℂ] TwistedPlus E p := columnEquiv cp hOrthoP hRecP
  let um : C ≃ₗ[ℂ] TwistedMinus E p := columnEquiv cm hOrthoM hRecM
  have hup (z : C) : up z = unP z := columnEquiv_value cp hOrthoP hRecP z
  have hum (z : C) : um z = unM z := columnEquiv_value cm hOrthoM hRecM z
  run_tac do liftM (recordBoundary "ACTUAL_B227_CHIRAL_UNITARY_RECONSTRUCTION")

  let P₀ := S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)
  let M₀ := S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)
  let Spin := Fin 2 ⊕ Fin 2
  let sAct := (Matrix.toEuclideanLin : Matrix Spin Spin ℂ ≃ₗ[ℂ] H4 →ₗ[ℂ] H4)
  let aP := sAct (S4AmbientClifford.Pplus p)
  let aM := sAct (S4AmbientClifford.Pminus p)
  have hActApply (S : Matrix Spin Spin ℂ) (x : H4) :
      sAct S x = S4NativeSpinBundles.act S x := by
    simp only [sAct, Matrix.toLpLin_apply, S4NativeSpinBundles.act, S4ProjectorFrames.pact]
  have hFixP (x : P₀) : aP x = (x : H4) :=
    (hActApply _ _).trans x.property
  have hFixM (x : M₀) : aM x = (x : H4) :=
    (hActApply _ _).trans x.property
  have hMul (A B : Matrix Spin Spin ℂ) : (sAct A).comp (sAct B) = sAct (A * B) :=
    (Matrix.toLpLin_mul_same 2 A B).symm
  obtain ⟨hPP, hMM, _, _, hAdd, hPM, hMP, _, _⟩ := S4AmbientClifford.chirality_projectors p
  have hAP : aP.comp aP = aP := (hMul _ _).trans (congrArg sAct hPP)
  have hAM : aM.comp aM = aM := (hMul _ _).trans (congrArg sAct hMM)
  have hCrossPM : aP.comp aM = 0 := by
    calc
      aP.comp aM = sAct (S4AmbientClifford.Pplus p * S4AmbientClifford.Pminus p) :=
        hMul _ _
      _ = 0 := by rw [hPM, map_zero]
  have hCrossMP : aM.comp aP = 0 := by
    calc
      aM.comp aP = sAct (S4AmbientClifford.Pminus p * S4AmbientClifford.Pplus p) :=
        hMul _ _
      _ = 0 := by rw [hMP, map_zero]
  have hZeroP (x : M₀) : aP x = 0 := by
    have h := DFunLike.congr_fun hCrossPM (x : H4)
    change aP (aM (x : H4)) = 0 at h
    rwa [hFixM x] at h
  have hZeroM (x : P₀) : aM x = 0 := by
    have h := DFunLike.congr_fun hCrossMP (x : H4)
    change aM (aP (x : H4)) = 0 at h
    rwa [hFixP x] at h
  have hSum (x : H4) : aP x + aM x = x := by
    change (sAct (S4AmbientClifford.Pplus p) + sAct (S4AmbientClifford.Pminus p)) x = _
    rw [← map_add, hAdd]
    exact DFunLike.congr_fun (Matrix.toLpLin_one (R := ℂ) (n := Spin) 2) x
  let pP : H4 →ₗ[ℂ] P₀ := aP.codRestrict P₀ (fun x => by
    change S4NativeSpinBundles.act (S4AmbientClifford.Pplus p) (aP x) = aP x
    rw [← hActApply]
    exact DFunLike.congr_fun hAP x)
  let pM : H4 →ₗ[ℂ] M₀ := aM.codRestrict M₀ (fun x => by
    change S4NativeSpinBundles.act (S4AmbientClifford.Pminus p) (aM x) = aM x
    rw [← hActApply]
    exact DFunLike.congr_fun hAM x)
  have hpPP : pP.comp P₀.subtype = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hFixP x)
  have hpPM : pP.comp M₀.subtype = 0 :=
    LinearMap.ext fun x => Subtype.ext (hZeroP x)
  have hpMP : pM.comp P₀.subtype = 0 :=
    LinearMap.ext fun x => Subtype.ext (hZeroM x)
  have hpMM : pM.comp M₀.subtype = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (hFixM x)
  let psi := (e.symmL ℂ p).toLinearMap
  have hPhiLeft : psi.comp phi = LinearMap.id :=
    LinearMap.ext fun z => e.symmL_continuousLinearMapAt hpP.2 z
  have hPhiRight : phi.comp psi = LinearMap.id :=
    LinearMap.ext fun z => e.continuousLinearMapAt_symmL hpP.2 z
  let join : (TwistedPlus E p × TwistedMinus E p) ≃ₗ[ℂ] V :=
    splitTensor P₀.subtype M₀.subtype pP pM phi psi hpPP hpPM hpMP hpMM hSum hPhiLeft hPhiRight
  let J : F₈ ≃ₗ[ℂ] H := Xi.toLinearEquiv.symm.trans
    ((WithLp.linearEquiv 2 ℂ (C × C)).trans ((up.prodCongr um).trans (join.trans rT)))
  have hJ (z w : C) : J (Xi (WithLp.toLp 2 (z,w))) = rT (eP (unP z) + eM (unM w)) := by
    simp only [J, LinearEquiv.trans_apply]
    rw [show Xi.toLinearEquiv.symm (Xi (WithLp.toLp 2 (z,w))) = WithLp.toLp 2 (z,w)
      from Xi.symm_apply_apply _]
    change rT (eP (up z) + eM (um w)) = _
    rw [hup, hum]
  run_tac do liftM (recordBoundary "SAME_XI_PROJECTIONS_AND_FUNDAMENTAL_TENSOR_COORDINATES")

  have hKronecker (S : Matrix Spin Spin ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (z : V) :
      rT (TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin M) z) =
        Matrix.toEuclideanLin (Matrix.kronecker S M) (rT z) :=
    tensor_basis_kronecker S M z
  let grade := sAct (S4AmbientClifford.G (p : E5))
  have hGrade : grade = aP - aM := by
    have h : S4AmbientClifford.Pplus p - S4AmbientClifford.Pminus p = S4AmbientClifford.G (p : E5) := by
      (unfold S4AmbientClifford.Pplus S4AmbientClifford.Pminus; module)
    change sAct _ = sAct _ - sAct _
    rw [← map_sub, h]
  have hPlus (x : P₀) : grade x = (x : H4) := by
    rw [hGrade, LinearMap.sub_apply, hFixP x, hZeroM x, sub_zero]
  have hMinus (x : M₀) : grade x = -(x : H4) := by
    rw [hGrade, LinearMap.sub_apply, hZeroP x, hFixM x, zero_sub]
  let gradeT : V →ₗ[ℂ] V := TensorProduct.map grade LinearMap.id
  have hGradeT (z : H4) (w : ASDSectors.SU2Model) :
      gradeT (z ⊗ₜ[ℂ] w) = grade z ⊗ₜ[ℂ] w :=
    TensorProduct.map_tmul grade
      (LinearMap.id : ASDSectors.SU2Model →ₗ[ℂ] ASDSectors.SU2Model) z w
  have hGradeP : gradeT.comp eP = eP := by
    apply TensorProduct.ext'
    intro x y
    change gradeT (TensorProduct.map P₀.subtype phi (x ⊗ₜ[ℂ] y)) =
      TensorProduct.map P₀.subtype phi (x ⊗ₜ[ℂ] y)
    have hp := TensorProduct.map_tmul P₀.subtype phi x y
    calc
      _ = gradeT (P₀.subtype x ⊗ₜ[ℂ] phi y) := congrArg gradeT hp
      _ = grade (P₀.subtype x) ⊗ₜ[ℂ] phi y := hGradeT (P₀.subtype x) (phi y)
      _ = P₀.subtype x ⊗ₜ[ℂ] phi y := congrArg (fun z : H4 => z ⊗ₜ[ℂ] phi y) (hPlus x)
      _ = _ := hp.symm
  have hGradeM : gradeT.comp eM = -eM := by
    apply TensorProduct.ext'
    intro x y
    change gradeT (TensorProduct.map M₀.subtype phi (x ⊗ₜ[ℂ] y)) =
      -(TensorProduct.map M₀.subtype phi (x ⊗ₜ[ℂ] y))
    have hm := TensorProduct.map_tmul M₀.subtype phi x y
    calc
      _ = gradeT (M₀.subtype x ⊗ₜ[ℂ] phi y) := congrArg gradeT hm
      _ = grade (M₀.subtype x) ⊗ₜ[ℂ] phi y := hGradeT (M₀.subtype x) (phi y)
      _ = (-M₀.subtype x) ⊗ₜ[ℂ] phi y := congrArg (fun z : H4 => z ⊗ₜ[ℂ] phi y) (hMinus x)
      _ = -(M₀.subtype x ⊗ₜ[ℂ] phi y) := TensorProduct.neg_tmul _ _
      _ = _ := congrArg Neg.neg hm.symm
  have hGradePair (z w : C) :
      Matrix.toEuclideanLin (Matrix.kronecker (S4AmbientClifford.G (p : E5))
        (1 : Matrix (Fin 2) (Fin 2) ℂ)) (J (Xi (WithLp.toLp 2 (z,w)))) =
      J (Xi (WithLp.toLp 2 (z,-w))) := by
    rw [hJ z w, hJ z (-w), ← hKronecker]
    have hOne : Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (LinearMap.id : ASDSectors.SU2Model →ₗ[ℂ] ASDSectors.SU2Model) := Matrix.toLpLin_one 2
    rw [hOne]
    change rT (gradeT (eP (unP z) + eM (unM w))) = _
    have hP := DFunLike.congr_fun hGradeP (unP z)
    have hM := DFunLike.congr_fun hGradeM (unM w)
    change gradeT (eP (unP z)) = eP (unP z) at hP
    change gradeT (eM (unM w)) = -eM (unM w) at hM
    have hw : unM (-w) = -unM w :=
      (hum (-w)).symm.trans ((map_neg um w).trans (congrArg Neg.neg (hum w)))
    rw [map_add, hP, hM, hw, map_neg]
  refine ⟨J, hJ, hKronecker, hGradePair, ?_⟩
  intro bJ v w F cg ap am L hL
  have hActP := (S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_plus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
    E a b p hpP v w F).2.1
  have hActM := (S4ActualChiralGaugeCliffordPotentialInUnitaryColumns.the_same_minus_gauge_clifford_action_is_read_in_its_actual_unitary_columns
    E a b p hpM v w F).2.1
  let S := S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w
  let action : V →ₗ[ℂ] V := TensorProduct.map (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin F)
  have hActP' (z : TwistedPlus E p) : eP (ap z) = action (eP z) := hActP z
  have hActM' (z : TwistedMinus E p) : eM (am z) = action (eM z) := hActM z
  have hInterPair (x y : C) :
      J (L (Xi (WithLp.toLp 2 (x,y)))) =
        Matrix.toEuclideanLin (Matrix.kronecker S F) (J (Xi (WithLp.toLp 2 (x,y)))) := by
    rw [hL, hJ, hReadP, hReadM, hActP', hActM', ← map_add, hJ]
    exact hKronecker S F _
  have hInter (x : F₈) : J (L x) = Matrix.toEuclideanLin (Matrix.kronecker S F) (J x) := by
    obtain ⟨t, rfl⟩ := Xi.surjective x
    exact hInterPair (WithLp.ofLp t).1 (WithLp.ofLp t).2
  run_tac do liftM (recordBoundary "ACTUAL_B710_DOUBLE_CLIFFORD_GAUGE_INTERTWINING")
  exact matrix_in_transported_euclidean_basis J L.toLinearMap (Matrix.kronecker S F) hInter

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameUnitaryHeatColumnsInAmbientTensorBasis
