import KnotHolonomy.ProofExecution20261113.S4SameCyclicHeatTraceInActualPowerFrames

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

namespace KnotHolonomy.ProofExecution20261113.S4SameCutHeatCoefficientsInTheActualTwoPointFrames

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B762:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_441b6701c47b_B762_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B762" then
    IO.FS.withFile "B762_RESIDENT_BOUNDARIES.log" .append fun out => do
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

private theorem inverseRotationPower (θ : ℝ) (r : ℕ) (x : S4StereographicMetric.S4) :
    (RoundS4CyclicGeometry.sphereRotate (-θ))^[r]
      (RoundS4CyclicGeometry.sphereRotate ((r : ℝ) * θ) x) = x := by
  rw [RoundS4CyclicGeometry.sphereRotate_iterate, RoundS4CyclicGeometry.sphereRotate_add,
    mul_neg, neg_add_cancel, RoundS4CyclicGeometry.sphereRotate_zero]

run_cmd recordBoundary "FRAME_EXT_AND_ORIGINAL_INVERSE_ROTATION"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_cut_radial_heat_coefficients_have_their_actual_two_point_traces :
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
∀ (Jx Jy : F₈ ≃L[ℂ] H),
  (∀ z w : C, Jx (Xi (WithLp.toLp 2 (z,w))) = rT (eP x (unP x z) + eM x (unM x w))) →
  (∀ z w : C, Jy (Xi (WithLp.toLp 2 (z,w))) = rT (eP y (unP y z) + eM y (unM y w))) →
  (R^[r]) x = y ∧ (Rinv^[r]) y = x ∧
  ∃ (dr : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y),
    (∀ s : E.Fiber x, (deck^[r]) (Bundle.TotalSpace.mk' Fund x s) =
      Bundle.TotalSpace.mk' Fund y (dr s)) ∧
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
    ∀ (cutoff : ℝ) (U : ℕ → F₈ →L[ℂ] F₈) (Uloc : ℕ → Fa →L[ℂ] Fa),
      let L := fun (Q : F₈ →L[ℂ] F₈) =>
        ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
          (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
      (∀ j : ℕ, Uloc j = cutoff • L (U j)) →
      let gaugeMap := (e.continuousLinearMapAt ℂ y).toLinearMap.comp
        (dr.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap);
      let gauge := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis gaugeMap;
      let matrixBlock := fun j : ℕ => LinearMap.toMatrixAlgEquiv hBasis
        ((Jx.toContinuousLinearMap.comp ((cutoff • U j).comp Jy.symm.toContinuousLinearMap)).toLinearMap);
      (∀ v : ASDSectors.SU2Model,
        Matrix.toEuclideanLin gauge v = e.continuousLinearMapAt ℂ y (dr (e.symmL ℂ x v))) ∧
      ∀ j : ℕ,
        LinearMap.trace ℂ Fa (Ga.toLinearMap.comp ((Tpow r y).toLinearMap.comp (Uloc j).toLinearMap)) =
          Matrix.trace (grade y * Matrix.kronecker (S4AmbientClifford.U ang) gauge * matrixBlock j) := by
  intro S4 E θ
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro R Rinv Fund VP VM d P M hP hM n Ca Fa IP IM JP JM XiA hJP hJM
    T Tpow hT hZero hRec deck r hr ang a b x y hxP hxM hyP hyM
    B I C Pair F₈ H idx Xi e V tBasis hBasis rT eP eM cp cm unP unM grade Jx Jy hX hY
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  have hParent :=
    S4SameCyclicHeatTraceInActualPowerFrames.the_same_cyclic_heat_power_has_the_actual_two_point_trace
      E θ d P M hP hM n IP IM JP JM XiA hJP hJM T Tpow hT hZero hRec r hr
      a b x hxP hxM hyP hyM
  obtain ⟨hOrbit, dr, hDeck, J, hJ, hRead⟩ := hParent
  have hxFrame : Jx = (J x).toContinuousLinearEquiv := by
    apply framesEqualOnPairs Xi
    intro z w
    exact (hX z w).trans ((hJ x (by simp) z w).symm)
  have hyFrame : Jy = (J y).toContinuousLinearEquiv := by
    apply framesEqualOnPairs Xi
    intro z w
    exact (hY z w).trans ((hJ y (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))) z w).symm)
  run_tac do liftM (recordBoundary "SAME_NATIVE_POWER_AND_TWO_ACTUAL_FRAMES")
  refine ⟨hOrbit, inverseRotationPower θ r x, dr, hDeck, ?_⟩
  intro Ga hGa Gx Gy Hy hGx hGy hHyValue hHy cutoff U Uloc L hLoc gaugeMap gauge matrixBlock
  have hValues := hRead Ga hGa Gx Gy Hy hGx hGy hHyValue hHy
  refine ⟨hValues.1, ?_⟩
  have hCut (Q : F₈ →L[ℂ] F₈) : L (cutoff • Q) = cutoff • L Q := by
    apply ContinuousLinearMap.ext
    intro q
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.map_smul_of_tower]
  have hBlock (j : ℕ) : matrixBlock j = LinearMap.toMatrixAlgEquiv hBasis
      ((J x).toLinearMap.comp ((cutoff • U j).toLinearMap.comp (J y).symm.toLinearMap)) := by
    dsimp only [matrixBlock]
    rw [hxFrame, hyFrame]
    rfl
  run_tac do liftM (recordBoundary "ORIGINAL_CUTOFF_BLOCK_AND_INVERSE_FRAME")
  intro j
  rw [hLoc j, ← hCut (U j), hBlock j]
  exact hValues.2.2 (cutoff • U j)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameCutHeatCoefficientsInTheActualTwoPointFrames
