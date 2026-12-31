import KnotHolonomy.ProofExecution20261113.S4SameCutHeatCoefficientsInTheActualTwoPointFrames
import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisHeatTraceUsesItsSpectralLine

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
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

namespace KnotHolonomy.ProofExecution20261113.S4SamePhysicalCutoffFirstHeatReadsItsCyclicLineTrace

universe u

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B783:{label}:NOT_PASS {← IO.monoMsNow}"
  let err ← IO.getStderr
  err.putStrLn message
  err.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8ccaf6348966_B783_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

/-- Move the target of a deck map from a fixed base point back to that point's fibre. -/
private def fixedFiberEnd (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4) {x y : S4StereographicMetric.S4}
    (h : y = x) (g : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y) : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x :=
  Eq.mp (congrArg (fun p : S4StereographicMetric.S4 => E.Fiber x ≃ₗᵢ[ℂ] E.Fiber p) h) g

private theorem fixedFiberEnd_total
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4) {x y : S4StereographicMetric.S4}
    (h : y = x) (g : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y) (s : E.Fiber x) :
    Bundle.TotalSpace.mk' ASDSectors.SU2Model y (g s) =
      Bundle.TotalSpace.mk' ASDSectors.SU2Model x (fixedFiberEnd E h g s) := by
  subst y
  rfl

private theorem fixed_deck_iteration (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (R : S4StereographicMetric.S4 → S4StereographicMetric.S4) (d : ∀ p : S4StereographicMetric.S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (x : S4StereographicMetric.S4) (h : R x = x) (r : ℕ) (s : E.Fiber x) :
    let deck := fun z : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber =>
      Bundle.TotalSpace.mk' ASDSectors.SU2Model (R z.proj) (d z.proj z.snd);
    (deck^[r]) (Bundle.TotalSpace.mk' ASDSectors.SU2Model x s) =
      Bundle.TotalSpace.mk' ASDSectors.SU2Model x (((fixedFiberEnd E h (d x))^[r]) s) := by
  intro deck
  have hStep (v : E.Fiber x) : deck (Bundle.TotalSpace.mk' ASDSectors.SU2Model x v) =
      Bundle.TotalSpace.mk' ASDSectors.SU2Model x (fixedFiberEnd E h (d x) v) :=
    fixedFiberEnd_total E h (d x) v
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hStep]

private theorem chart_map_at_fixed_end (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (b : S4StereographicMetric.S4) {x y : S4StereographicMetric.S4} (h : y = x) (g : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber y) :
    let e := S4LocalTwistedCharts.fundamentalChart E b;
    (e.continuousLinearMapAt ℂ y).toLinearMap.comp
        (g.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap) =
      (e.continuousLinearMapAt ℂ x).toLinearMap.comp
        ((fixedFiberEnd E h g).toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap) := by
  subst y
  rfl

run_cmd recordBoundary "DEPENDENT_FIBRE_ITERATION"

-- Specialize the actual B770 law at a separately named centre; only the base equality is eliminated.
set_option linter.style.haveILetI false in
private theorem fixed_axis_heat_at_centre :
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
  ∀ (x : S4StereographicMetric.S4), N (0,y) = x →
  x ∈ S4LocalTwistedCharts.plusBase E a b →
  x ∈ S4LocalTwistedCharts.minusBase E a b →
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
          (4 * (Real.sin (θ / 2) : ℂ)) * (eigFirst ^ r - eigOther ^ r) * line := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c y N hN hAxis x hx
  subst x
  exact S4ActualFixedAxisHeatTraceUsesItsSpectralLine.the_actual_fixed_axis_heat_trace_uses_its_original_spectral_line E a b c y N hN hAxis

run_cmd recordBoundary "EXACT_B770_AT_NAMED_CENTRE"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
theorem the_same_physical_cutoff_first_heat_reads_its_cyclic_line_trace :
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
            ∀ (a b x : S4) (hAxis : x ∈ RoundS4CyclicGeometry.axis),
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
∀ (c : Bool) (u₀ : E4) (N : E4 × E4 → S4),
  (∀ z : E4 × E4, (N z : E5) =
    Real.cos ‖z.1‖ • (sphereMap c z.2 : E5) +
      Real.sinc ‖z.1‖ • ((conformalFactor z.2)⁻¹ • ambientDerivative c z.2 z.1)) →
  sphereMap c u₀ = x →
∀ (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  let nD := fun (i : Fin 4) (z : E4 × E4) => fderiv ℝ (fun x : E4 => (N (x,z.2) : E5)) z.1 (S4StereographicMetric.basis i);
  let gram : E4 × E4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j => inner ℝ (nD i z) (nD j z);
  let gi := fun (i j : Fin 4) (z : E4 × E4) => (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z)) i j;
  let tN := fun (i : Fin 4) (z : E4 × E4) => S4NativeProjectedConnection.tangentProjection (N z) (nD i z);
  let dG := fun (i : Fin 4) (f : E4 × E4 → Matrix (Fin 2) (Fin 2) ℂ) (z : E4 × E4) => fderiv ℝ (fun x : E4 => f (x,z.2)) z.1 (S4StereographicMetric.basis i);
  let γG := fun (i : Fin 4) (z : E4 × E4) =>
    S4FundamentalConnectionCoordinates.fundamentalGamma E A b (N z) (tN i z);
  let F := fun (i j : Fin 4) =>
    dG i (γG j) (0,u₀) - dG j (γG i) (0,u₀) +
      γG i (0,u₀) * γG j (0,u₀) - γG j (0,u₀) * γG i (0,u₀);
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
      readP (S4TwistedClifford.twistedCliffordMinus E x (tN i (0,u₀))
        (S4TwistedClifford.twistedCliffordPlus E x (tN j (0,u₀))
          (TensorProduct.map LinearMap.id (pullGauge (F k l)) (unP x u))));
    let curvM := fun (i k j l : Fin 4) (u : C) =>
      readMch (S4TwistedClifford.twistedCliffordPlus E x (tN i (0,u₀))
        (S4TwistedClifford.twistedCliffordMinus E x (tN j (0,u₀))
          (TensorProduct.map LinearMap.id (pullGauge (F k l)) (unM x u))));
    ∀ (Jc : F₈ ≃L[ℂ] H) (Vpot U₁ : F₈ →L[ℂ] F₈),
      (∀ z w : C, Jc (Xi (WithLp.toLp 2 (z,w))) = rT (eP x (unP x z) + eM x (unM x w))) →
      (∀ u : Pair,
        let v := WithLp.ofLp u;
        Vpot (Xi u) = Xi (WithLp.toLp 2
          ((3 : ℂ) • v.1 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
            (gi i k (0,u₀) * gi j l (0,u₀)) • curvP i k j l v.1,
           (3 : ℂ) • v.2 + (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4,
            (gi i k (0,u₀) * gi j l (0,u₀)) • curvM i k j l v.2))) →
      U₁ = (2 : ℝ) • (1 : F₈ →L[ℂ] F₈) - Vpot →
      Matrix.trace (F 0 1) = 0 →
  ∀ (ell : ℕ),
    let eigFirst := Complex.exp (-Complex.I * (ell : ℂ) * (θ : ℂ));
    let eigOther := Complex.exp (Complex.I * (ell : ℂ) * (θ : ℂ));
    let hFix : R x = x := RoundS4CyclicGeometry.axis_fixed θ x hAxis;
    let dx : E.Fiber x ≃ₗᵢ[ℂ] E.Fiber x :=
      Eq.mp (congrArg (fun z : S4 => E.Fiber x ≃ₗᵢ[ℂ] E.Fiber z) hFix) (d x);
    let readGen := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
      ((e.continuousLinearMapAt ℂ x).toLinearMap.comp
        (dx.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap));
    let projector := (eigFirst - eigOther)⁻¹ •
      (readGen - eigOther • (1 : Matrix (Fin 2) (Fin 2) ℂ));
    let lineCurvature := Matrix.trace (projector * F 0 1);
    eigFirst ≠ eigOther →
  ∀ (eigBasis : Basis (Fin 2) ℂ (E.Fiber x)),
    dx (eigBasis 0) = eigFirst • eigBasis 0 →
    dx (eigBasis 1) = eigOther • eigBasis 1 →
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
  ∀ (W₁ : Fa →L[ℂ] Fa),
    let L := fun (Q : F₈ →L[ℂ] F₈) =>
      ((Gx.comp Xi.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp Q).comp
        (Xi.toContinuousLinearEquiv.toContinuousLinearMap.comp Hy);
    W₁ = L U₁ →
    LinearMap.trace ℂ Fa (Ga.toLinearMap.comp ((Tpow r y).toLinearMap.comp W₁.toLinearMap)) =
      (4 * (Real.sin (ang / 2) : ℂ)) * (eigFirst ^ r - eigOther ^ r) * lineCurvature := by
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
    T Tpow hT hZero hRec deck r hr ang a b x hAxis y hxP hxM hyP hyM
    B I C Pair F₈ H idx Xi e V tBasis hBasis rT eP eM cp cm unP unM grade
    c u₀ N hN hPhysicalCentre A nD gram gi tN dG γG F readM K pullGauge readP readMch
    curvP curvM Jc Vpot U₁ hJc hPot hU₁ hTraceF ell eigFirst eigOther hFix dx readGen
    projector lineCurvature hDistinct eigBasis hFirst hOther Ga hGa Gx Gy Hy hGx hGy hHyValue
    hHy W₁ L hW₁
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  have hy : y = x := RoundS4CyclicGeometry.axis_fixed ang x hAxis
  have hJcy (z w : C) :
      Jc (Xi (WithLp.toLp 2 (z,w))) = rT (eP y (unP y z) + eM y (unM y w)) := by
    rw [hy]
    exact hJc z w
  have hTwoPoint :=
    S4SameCutHeatCoefficientsInTheActualTwoPointFrames.the_same_cut_radial_heat_coefficients_have_their_actual_two_point_traces
      E θ d P M hP hM n IP IM JP JM XiA hJP hJM T Tpow hT hZero hRec r hr
      a b x hxP hxM hyP hyM Jc Jc hJc hJcy
  obtain ⟨_, _, dr, hDeck, hRead⟩ := hTwoPoint
  run_tac do liftM (recordBoundary "SAME_B762_TWO_PHYSICAL_FRAMES")
  let drx := fixedFiberEnd E hy dr
  have hIter (s : E.Fiber x) : drx s = (dx^[r]) s := by
    apply Bundle.TotalSpace.mk_injective (F := Fund) x
    calc
      Bundle.TotalSpace.mk' Fund x (drx s) =
          Bundle.TotalSpace.mk' Fund y (dr s) := (fixedFiberEnd_total E hy dr s).symm
      _ = (deck^[r]) (Bundle.TotalSpace.mk' Fund x s) := (hDeck s).symm
      _ = _ := fixed_deck_iteration E R d x hFix r s
  let gauge := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ((e.continuousLinearMapAt ℂ y).toLinearMap.comp
      (dr.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap))
  let gaugeX := LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ((e.continuousLinearMapAt ℂ x).toLinearMap.comp
      (drx.toLinearEquiv.toLinearMap.comp (e.symmL ℂ x).toLinearMap))
  have hGauge : gauge = gaugeX :=
    congrArg (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis)
      (chart_map_at_fixed_end E b hy dr)
  have hLoc (j : ℕ) : (fun _ : ℕ => W₁) j = (1 : ℝ) • L ((fun _ : ℕ => U₁) j) := by
    simpa only [one_smul] using hW₁
  let block := LinearMap.toMatrixAlgEquiv hBasis
    ((Jc.toContinuousLinearMap.comp (((1 : ℝ) • U₁).comp Jc.symm.toContinuousLinearMap)).toLinearMap)
  have hReadB762 :
      LinearMap.trace ℂ Fa (Ga.toLinearMap.comp ((Tpow r y).toLinearMap.comp W₁.toLinearMap)) =
        Matrix.trace (grade y * Matrix.kronecker (S4AmbientClifford.U ang) gauge * block) :=
    (hRead Ga hGa Gx Gy Hy hGx hGy hHyValue hHy 1 (fun _ => U₁) (fun _ => W₁) hLoc).2 0
  have hBlock : block = readM Jc.toLinearEquiv U₁ := by
    dsimp only [block]
    rw [one_smul] <;> rfl
  run_tac do liftM (recordBoundary "EXACT_B762_CUT_ONE_AND_SAME_ORIGINAL_DECK_POWER")
  have hCentre : N (0,u₀) = x := by
    apply Subtype.ext
    calc
      (N (0,u₀) : E5) = (sphereMap c u₀ : E5) := by rw [hN]; simp
      _ = (x : E5) := congrArg Subtype.val hPhysicalCentre
  have hAxisCentre : sphereMap c u₀ ∈ RoundS4CyclicGeometry.axis := by
    rw [hPhysicalCentre]
    exact hAxis
  run_tac do liftM (recordBoundary "ORIGINAL_NORMAL_CENTRE_EQUALS_FIXED_AXIS_POINT")
  have hFrameAtCentre :=
    fixed_axis_heat_at_centre E a b c u₀ N hN hAxisCentre x hCentre hxP hxM A Jc Vpot U₁ hJc
  run_tac do liftM (recordBoundary "B770_EXACT_FRAME_AT_SAME_CENTRE")
  have hHeat := hFrameAtCentre
    (by
      run_tac do
        Lean.Elab.Tactic.closeMainGoalUsing `useNativePotential fun expected _ => do
          liftM (recordBoundary "B770_COMPARE_ORIGINAL_NATIVE_POTENTIAL")
          let witness := Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName `hPot).fvarId
          let original ← Lean.Meta.inferType witness
          let linked ← Lean.Meta.withReducible do
            let original ← Lean.Meta.whnf original
            let expected ← Lean.Meta.whnf expected
            if original == expected then pure true else Lean.Meta.isDefEq original expected
          unless linked do throwError "B770 potential input differs from the original native action"
          liftM (recordBoundary "B770_ORIGINAL_NATIVE_POTENTIAL_MATCHED")
          pure witness)
    hU₁ hTraceF eigFirst eigOther hDistinct dx eigBasis hFirst hOther
  run_tac do liftM (recordBoundary "SAME_B770_CURVATURE_AND_FIRST_HEAT_COEFFICIENT")
  calc
    _ = Matrix.trace (grade y * Matrix.kronecker (S4AmbientClifford.U ang) gauge * block) :=
      hReadB762
    _ = Matrix.trace
        (grade x * Matrix.kronecker (S4AmbientClifford.U ang) gaugeX * readM Jc.toLinearEquiv U₁) := by
      rw [congrArg grade hy, hGauge, hBlock]
    _ = _ := (hHeat.2.2 r ang drx hIter).2.2

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SamePhysicalCutoffFirstHeatReadsItsCyclicLineTrace
