import KnotHolonomy.ProofExecution20261113.S4SameUnitaryHeatColumnsInAmbientTensorBasis
import Mathlib.LinearAlgebra.Trace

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

namespace KnotHolonomy.ProofExecution20261113.S4SameSpectralTraceInActualLocalTensorFrames

universe u

set_option maxHeartbeats 2200000

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B725:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_b26d05271782_B725_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem trace_in_two_frames
    {P F A H ι : Type*} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup H] [Module ℂ H] [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℂ H) (g : H →ₗ[ℂ] H)
    (Xi : P ≃ₗ[ℂ] F) (Jx Jy : F ≃ₗ[ℂ] H)
    (Gx : P →ₗ[ℂ] A) (Hy : A →ₗ[ℂ] P)
    (Ga T : A →ₗ[ℂ] A) (Q : F →ₗ[ℂ] F)
    (hGrade : ∀ v : A, Hy (Ga v) = (Xi.trans Jy).symm (g ((Xi.trans Jy) (Hy v)))) :
    let L := ((Gx.comp Xi.symm.toLinearMap).comp Q).comp (Xi.toLinearMap.comp Hy)
    let twisted := (Xi.trans Jy).toLinearMap.comp
      (Hy.comp (T.comp (Gx.comp (Xi.trans Jx).symm.toLinearMap)))
    let matrixQ := Jx.toLinearMap.comp (Q.comp Jy.symm.toLinearMap)
    LinearMap.trace ℂ A (Ga.comp (T.comp L)) =
      Matrix.trace ((LinearMap.toMatrixAlgEquiv basis g) *
        (LinearMap.toMatrixAlgEquiv basis twisted) * (LinearMap.toMatrixAlgEquiv basis matrixQ)) := by
  intro L twisted matrixQ
  let AfromP := Ga.comp (T.comp (((Gx.comp Xi.symm.toLinearMap).comp Q).comp Xi.toLinearMap))
  have hFromP : Ga.comp (T.comp L) = AfromP.comp Hy := by
    ext z
    rfl
  have hConj : (Xi.trans Jy).conj (Hy.comp AfromP) =
      (g.comp twisted).comp matrixQ := by
    ext z
    simp only [LinearEquiv.conj_apply_apply, AfromP, twisted, matrixQ, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
      Xi.apply_symm_apply, Jx.symm_apply_apply]
    rw [hGrade]
    exact (Xi.trans Jy).apply_symm_apply _
  rw [hFromP, LinearMap.trace_comp_comm' Hy AfromP,
    ← LinearMap.trace_conj' (Hy.comp AfromP) (Xi.trans Jy), hConj,
    LinearMap.trace_eq_matrix_trace ℂ basis]
  change Matrix.trace (LinearMap.toMatrixAlgEquiv basis ((g * twisted) * matrixQ)) = _
  rw [map_mul, map_mul]

run_cmd recordBoundary "TRACE_CYCLE_CONJUGATION_AND_MATRIX_PRODUCT"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_actual_spectral_trace_reads_the_same_local_tensor_kernel :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b x y : S4StereographicMetric.S4),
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
  let j := fun (p : S4StereographicMetric.S4) =>
    Xi.toContinuousLinearEquiv.trans (J p).toContinuousLinearEquiv;
  let readW := fun (L : H →ₗ[ℂ] H) => LinearMap.toMatrixAlgEquiv hBasis L;
    (∀ u : Pair, Hy (Ga (Gy u)) = (j y).symm (Matrix.toEuclideanLin (grade y) (j y u))) ∧
    (∀ (Q : F₈ →L[ℂ] F₈) (T : Fa →L[ℂ] Fa),
      let L := ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
      let twisted := readW
        ((j y).toLinearEquiv.toLinearMap.comp
          (Hy.toLinearMap.comp (T.toLinearMap.comp
            (Gx.toLinearMap.comp (j x).symm.toLinearEquiv.toLinearMap))));
      let matrixQ := readW
        ((J x).toLinearMap.comp (Q.toLinearMap.comp (J y).symm.toLinearMap));
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp (T.toLinearMap.comp L.toLinearMap)) =
        Matrix.trace (grade y * twisted * matrixQ)) ∧
    (x = y → ∀ Q : F₈ →L[ℂ] F₈,
      let L := ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp L.toLinearMap) =
        Matrix.trace (grade y *
          readW ((J y).toLinearMap.comp (Q.toLinearMap.comp (J y).symm.toLinearMap)))) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b x y hxP hxM hyP hyM B I C Pair F₈ H W idx Xi e V tBasis hBasis rT eP eM cp cm unP unM grade
  obtain ⟨Jx, hJx, _, _, _⟩ :=
    S4SameUnitaryHeatColumnsInAmbientTensorBasis.the_same_chiral_heat_columns_use_the_original_ambient_tensor_matrix
      E a b x hxP hxM
  obtain ⟨Jy, hJy, _, hJyGrade, _⟩ :=
    S4SameUnitaryHeatColumnsInAmbientTensorBasis.the_same_chiral_heat_columns_use_the_original_ambient_tensor_matrix
      E a b y hyP hyM
  let J : S4StereographicMetric.S4 → F₈ ≃ₗ[ℂ] H := fun p =>
    @ite _ (p = y) (Classical.propDecidable _) Jy Jx
  have hJY : J y = Jy := by simp [J]
  refine ⟨J, ?_, ?_⟩
  · intro p hp z w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hpx | hpy
    · subst p
      by_cases hxy : x = y
      · subst x
        rw [hJY]
        exact hJy z w
      · rw [show J x = Jx by simp [J, hxy]]
        exact hJx z w
    · subst p
      rw [hJY]
      exact hJy z w
  intro n Ca Fa IP IM JP JM XiA Ga hGa Gx Gy Hy hGx hGy hRead hHy j readW
  have hJGrade (z w : C) :
      Matrix.toEuclideanLin (grade y) (j y (WithLp.toLp 2 (z,w))) =
        j y (WithLp.toLp 2 (z,-w)) := by
    change Matrix.toEuclideanLin (grade y) (J y (Xi (WithLp.toLp 2 (z,w)))) =
      J y (Xi (WithLp.toLp 2 (z,-w)))
    rw [hJY]
    exact hJyGrade z w
  let readP (v : Ca) : C := WithLp.toLp 2 (fun i : B => inner ℂ (cp y i) (JP y v))
  let readM (w : Ca) : C := WithLp.toLp 2 (fun i : B => inner ℂ (cm y i) (JM y w))
  have hRead' (v w : Ca) :
      Hy (XiA (WithLp.toLp 2 (v,w))) = WithLp.toLp 2 (readP v, readM w) :=
    hRead v w
  have hReadMNeg (w : Ca) : readM (-w) = -readM w := by
    apply WithLp.ofLp_injective 2
    funext i
    change inner ℂ (cm y i) (JM y (-w)) = -inner ℂ (cm y i) (JM y w)
    rw [map_neg]
    exact _root_.inner_neg_right (𝕜 := ℂ) (cm y i) (JM y w)
  have hAll (v : Fa) :
      Hy (Ga v) = (j y).symm (Matrix.toEuclideanLin (grade y) (j y (Hy v))) := by
    obtain ⟨s, rfl⟩ := XiA.surjective v
    let w := WithLp.ofLp s
    change Hy (Ga (XiA (WithLp.toLp 2 (w.1,w.2)))) =
      (j y).symm (Matrix.toEuclideanLin (grade y) (j y (Hy (XiA (WithLp.toLp 2 (w.1,w.2)))) ))
    rw [hGa w.1 w.2, hRead' w.1 (-w.2), hRead' w.1 w.2, hReadMNeg]
    apply (j y).injective
    rw [(j y).apply_symm_apply]
    exact (hJGrade (readP w.1) (readM w.2)).symm
  run_tac do liftM (recordBoundary "ACTUAL_B719_FRAME_AND_FULL_B712_CHIRAL_READ")
  let liftQ (Q : F₈ →L[ℂ] F₈) : Fa →L[ℂ] Fa :=
    ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
      (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy)
  let twist (T : Fa →L[ℂ] Fa) : H →ₗ[ℂ] H :=
    (j y).toLinearEquiv.toLinearMap.comp
      (Hy.toLinearMap.comp (T.toLinearMap.comp (Gx.toLinearMap.comp (j x).symm.toLinearEquiv.toLinearMap)))
  let readQ (Q : F₈ →L[ℂ] F₈) : H →ₗ[ℂ] H :=
    (J x).toLinearMap.comp (Q.toLinearMap.comp (J y).symm.toLinearMap)
  have hGradeRead : readW (Matrix.toEuclideanLin (grade y)) = grade y := by
    change LinearMap.toMatrix hBasis hBasis (Matrix.toEuclideanLin (grade y)) = grade y
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hTrace (Q : F₈ →L[ℂ] F₈) (T : Fa →L[ℂ] Fa) :
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp (T.toLinearMap.comp (liftQ Q).toLinearMap)) =
        Matrix.trace (grade y * readW (twist T) * readW (readQ Q)) := by
    have h := trace_in_two_frames hBasis (Matrix.toEuclideanLin (grade y)) Xi.toLinearEquiv
      (J x) (J y) Gx.toLinearMap Hy.toLinearMap Ga.toLinearMap T.toLinearMap Q.toLinearMap hAll
    change LinearMap.trace ℂ Fa
      (Ga.toLinearMap.comp (T.toLinearMap.comp (liftQ Q).toLinearMap)) =
        Matrix.trace (readW (Matrix.toEuclideanLin (grade y)) * readW (twist T) * readW (readQ Q)) at h
    rwa [hGradeRead] at h
  refine ⟨?_, hTrace, ?_⟩
  · intro u
    exact (hAll (Gy u)).trans
      (congrArg (fun v : Pair => (j y).symm (Matrix.toEuclideanLin (grade y) (j y v))) (hHy u))
  intro hxy Q L
  have hG : Gx = Gy := by
    apply ContinuousLinearMap.ext
    intro u
    let c := WithLp.ofLp u
    change Gx (WithLp.toLp 2 (c.1,c.2)) = Gy (WithLp.toLp 2 (c.1,c.2))
    rw [hGx, hGy, hxy]
  have hId : (ContinuousLinearMap.id ℂ Fa).toLinearMap = LinearMap.id := rfl
  have hTwistId : twist (ContinuousLinearMap.id ℂ Fa) = (1 : H →ₗ[ℂ] H) := by
    dsimp only [twist]
    rw [hId, LinearMap.id_comp, hG, hxy]
    apply LinearMap.ext
    intro v
    change (j y) (Hy (Gy ((j y).symm v))) = v
    rw [hHy, (j y).apply_symm_apply]
  have hReadId : readW (twist (ContinuousLinearMap.id ℂ Fa)) = (1 : W) := by
    rw [hTwistId]
    exact map_one (LinearMap.toMatrixAlgEquiv hBasis)
  have h := hTrace Q (ContinuousLinearMap.id ℂ Fa)
  rw [hId, LinearMap.id_comp, hReadId, mul_one] at h
  simpa only [readQ, hxy] using h

run_cmd recordBoundary "ORIGINAL_GRADED_TWISTED_AND_DIAGONAL_TRACES"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameSpectralTraceInActualLocalTensorFrames
