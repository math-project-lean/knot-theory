import KnotHolonomy.ProofExecution20261113.S4SameCyclicHeatPowersReadTheActualSpinAndGauge
import KnotHolonomy.ProofExecution20261113.S4ActualTwistedSpinGaugeActionReadInItsHeatFrame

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

namespace KnotHolonomy.ProofExecution20261113.S4SameCyclicHeatTraceInActualPowerFrames

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B756:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B752_AND_B749_IMPORTS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_cyclic_heat_power_has_the_actual_two_point_trace :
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
(R^[r]) x = y ∧
∃ (dr : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y),
  (∀ s : E.Fiber x, (deck^[r]) (Bundle.TotalSpace.mk' Fund x s) =
    Bundle.TotalSpace.mk' Fund y (dr s)) ∧
∃ J : S4StereographicMetric.S4 → F₈ ≃ₗ[ℂ] H,
  (∀ p ∈ ({x,y} : Set S4StereographicMetric.S4), ∀ z w : C,
    J p (Xi (WithLp.toLp 2 (z,w))) =
      rT (eP p (unP p z) + eM p (unM p w))) ∧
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
    let j := fun (p : S4StereographicMetric.S4) =>
      Xi.toContinuousLinearEquiv.trans (J p).toContinuousLinearEquiv;
    let readW := fun (L : H →ₗ[ℂ] H) => LinearMap.toMatrixAlgEquiv hBasis L;
    let gaugeMap := (e.continuousLinearMapAt ℂ y).toLinearMap.comp
      (dr.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap);
    let gauge := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis gaugeMap;
    let twisted := readW ((j y).toLinearEquiv.toLinearMap.comp
      (Hy.toLinearMap.comp ((Tpow r y).toLinearMap.comp
        (Gx.toLinearMap.comp (j x).symm.toLinearEquiv.toLinearMap))));
    (∀ v : ASDSectors.SU2Model,
      Matrix.toEuclideanLin gauge v =
        e.continuousLinearMapAt ℂ y (dr (e.symmL ℂ x v))) ∧
    twisted = Matrix.kronecker (S4AmbientClifford.U ang) gauge ∧
    ∀ (Q : F₈ →L[ℂ] F₈),
      let L := ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
      let matrixQ := readW ((J x).toLinearMap.comp (Q.toLinearMap.comp (J y).symm.toLinearMap));
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp ((Tpow r y).toLinearMap.comp L.toLinearMap)) =
        Matrix.trace (grade y * Matrix.kronecker (S4AmbientClifford.U ang) gauge * matrixQ) := by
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
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  obtain ⟨hBase, dr, Pr, Mr, hDeck, _, _, hPureP, hPureM, _, hPositive⟩ :=
    S4SameCyclicHeatPowersReadTheActualSpinAndGauge.the_same_original_cyclic_heat_action_has_its_actual_fibre_powers
      E θ d P M hP hM n IP IM JP JM XiA hJP hJM T Tpow hT hZero hRec r
  have hRead (v w : Ca) :
      Tpow r y (XiA (WithLp.toLp 2 (v,w))) =
        XiA (WithLp.toLp 2 (IP y (Pr x (JP x v)), IM y (Mr x (JM x w)))) :=
    hPositive hr x v w
  refine ⟨hBase x, dr x, hDeck x, ?_⟩
  run_tac do liftM (recordBoundary "ACTUAL_POSITIVE_POWER_AND_GAUGE_ITERATE")
  obtain ⟨J, hJ, hTrace⟩ :=
    S4ActualTwistedSpinGaugeActionReadInItsHeatFrame.the_same_actual_fibre_lift_is_the_twisted_heat_matrix
      E a b x ang hxP hxM hyP hyM
  refine ⟨J, hJ, ?_⟩
  intro Ga hGa Gx Gy Hy hGx hGy hHyValue hHy
  exact hTrace n IP IM JP JM XiA Ga hGa Gx Gy Hy hGx hGy hHyValue hHy
    (dr x) (Pr x) (Mr x) (hPureP x) (hPureM x) (hJP x) (hJM x) (Tpow r y) hRead

run_cmd recordBoundary "SAME_CHART_FRAME_GAUGE_AND_ORDERED_TRACE"

end KnotHolonomy.ProofExecution20261113.S4SameCyclicHeatTraceInActualPowerFrames
