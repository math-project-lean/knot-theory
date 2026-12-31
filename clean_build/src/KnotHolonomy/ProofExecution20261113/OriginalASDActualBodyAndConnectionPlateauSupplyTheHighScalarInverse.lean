import KnotHolonomy.ProofExecution20261113.OriginalASDCanonicalEndReturnsGiveTheActualHigherInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyHighNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise MatrixOrder
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAndConnectionPlateauSupplyTheHighScalarInverse
universe u

theorem the_same_actual_body_and_connection_plateaus_supply_the_higher_scalar_inverse :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  S.GeometryConditions → S.BoundaryIsFlat → ∀ (hOrder : 4 ≤ S.order),
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let P := ASDGeometry.Complement S.completion;
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : MeasurableSpace P := borel P;
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let W := fun (degree k : ℕ) => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint degree k;
  let Tensor := fun k : ℕ => ASDAdjoint.CovariantTensor S.bundle k;
  let Phys := fun (k j : ℕ) (φ : P → ℝ) (x : W k j) (c : Tensor k) =>
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint k j φ x c;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e (z : cyl) => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    (∀ e, Measurable (r e)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
    ∀ (A : S.Solution) (aRef aNorm : Tensor 1) (aH : W 1 S.order),
      CovariantSobolev.SmoothTensor ad aNorm →
      Phys 1 S.order (fun _ => 1) aH aNorm →
      aRef = (fun q : P => S.weight q • aNorm q) →
      Phys 1 (S.order-1) (fun _ => 1) A.val aRef →
      Phys 1 S.order S.weight aH aRef →
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let Ac := ASDAdjoint.addToConnection S.bundle Aref aRef;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection S.bundle), Aactual.val.val = Ac →
    ∀ (DA : ASDAdjoint.NativeAdjointConnection S.bundle S.adjoint Ac) (model : ASDAdjoint.ModelIdentification),
    let Jet0 := ASDDomains.JetSpace S.measure 0 0;
    let Native0 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 0;
    let Jet2 := ASDDomains.JetSpace S.measure 0 2;
    let Native2 := ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
      g S.measure Aref Dref 0 2;
    ∀ (Xs : (j : ℕ) → Submodule ℝ (ASDDomains.JetSpace S.measure 0 j)) [CompleteSpace (Xs 2)],
      let X := Xs 2;
      let Y := Xs 0;
      ∀ (hXs : ∀ j, (Xs j : Set (ASDDomains.JetSpace S.measure 0 j)) =
        ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 j),
    ∀ (encX : X ≃ₜ W 0 2) (encY : Y ≃ₜ W 0 0)
      (readX : X → Tensor 0) (readY : Y → Tensor 0),
      (∀ y : Y, (encY y).val = y.val) →
      (∀ x, Phys 0 2 S.weight (encX x) (readX x)) →
      (∀ y, Phys 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
      let Δref := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Aref Dref;
      let ΔA := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric Ac DA;
      let Core2 := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2;
      let liftCore := fun (a : Core2) =>
        encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g S.measure Aref Dref 0 2 a);
      let physicalCore := fun (a : Core2) (p : P) => S.weight p • a.val.val p;
      (∀ a : Core2, readX (liftCore a) = physicalCore a ∧
        CovariantSobolev.SmoothTensor ad (physicalCore a)) →
      ∀ (Nref : X →L[ℝ] Y) (Qref : Y →L[ℝ] X),
        (∀ a : Core2, ∀ᵐ p ∂S.measure,
          readY (Nref (liftCore a)) p 0 = Δref (physicalCore a) p 0) →
        IsCompactOperator (ContinuousLinearMap.id ℝ X - Qref.comp Nref : X →L[ℝ] X) →
        IsCompactOperator (ContinuousLinearMap.id ℝ Y - Nref.comp Qref : Y →L[ℝ] Y) →
      ∀ (ζ : ASDAdjoint.CovariantTensor S.bundle 0),
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q (fun _ => v) = 0) →
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
      let μ := S.measure;
      let b := ASDDomains.coefficientBasis;
      let D := WithLp 2 (X × ℝ);
      (∀ q ∈ region false,
        OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient S.bundle false q
          (ζ q 0) = AdjointModelIdentification.modelIdentification.val.symm FixedCone.referenceColor) →
    ∀ (hν : 0 < (ν : ℝ)) (z₀ : Bool → Circle),
      let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
      let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
      let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
      let EndR := fun e : Bool => Lp SU2HilbertTrace.HilbertSU2 2 (μb e);
      let EndH := fun e : Bool => FixedCone.H (Kb e) (ν : ℝ);
      let H := fun e : Bool => FixedCone.minimalHessian (Kb e) hν (z₀ e) (S.boundary e).val
        (S.boundary e).property.1 (S.boundary e).property.2;
      let V := lp (fun _ : ℕ => ℂ) 2;
      ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ)
        (readScalar : ∀ e, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e))
        (ι : ∀ e, EndR e →ₗᵢ[ℝ] EndH e) (TB : Bool → V →ₗ.[ℂ] V),
        (∀ e x, let xy := WithLp.ofLp (readScalar e x);
          readScalar e ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
        (∀ e (f : EndR e), (fun y : B e => ι e f y) =ᵐ[μb e]
          fun y => FixedCone.zeroFormInclusion (f y)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔
          let xx := WithLp.ofLp (readScalar e x);
          let yy := WithLp.ofLp (readScalar e y);
          (∃ z : EndH e, (ι e xx.1,z) ∈ (H e).graph ∧ (z,ι e yy.1) ∈ (H e).graph) ∧
          (∃ z : EndH e, (ι e xx.2,z) ∈ (H e).graph ∧ (z,ι e yy.2) ∈ (H e).graph)) →
        (∀ e x y, (x,y) ∈ (TB e).graph ↔ ∀ j : ℕ,
          b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
        ∀ γ : ℝ, 0 < γ → 0 < S.delta false → S.delta false < γ →
          freq false 0 = 0 →
          (∀ e j, γ ≤ freq e j ∨ e = false ∧ j = 0 ∧ freq e j = 0) →
        let color := FixedCone.referenceColor;
        ∀ hc : MemLp (fun _ : B false => color) 2 (μb false),
          let fR := hc.toLp (fun _ : B false => color);
          0 < ‖fR‖⁻¹ →
          readScalar false (b 0) = WithLp.toLp 2 (‖fR‖⁻¹ • fR,0) →
        let step : Bool → ℝ → P → ℝ := by
          classical
          exact fun e a q =>
            if q ∈ region e then Real.smoothTransition (r e q-a) else 0;
        let cR : Tensor 0 := fun q => step false 2 q • ζ q;
        ∀ (L₀ : X →L[ℝ] Y) (gR gRef : ℝ →L[ℝ] Y) (Rlow : D ≃L[ℝ] Y),
          CovariantSobolev.SmoothTensor ad aRef →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gRef c) p 0 = Δref (c • cR) p 0) →
          (∀ a : Core2, ∀ᵐ p ∂μ, readY (L₀ (liftCore a)) p 0 = ΔA (physicalCore a) p 0) →
          (∀ c : ℝ, ∀ᵐ p ∂μ, readY (gR c) p 0 = ΔA (c • cR) p 0) →
          (∀ x : D, Rlow x = L₀ (WithLp.ofLp x).1 + gR (WithLp.ofLp x).2) →
          (∀ x : X, (encX x).val = x.val) →
          let k := S.order + 1;
          let h := S.order - 1;
          let Jet := fun j : ℕ => ASDDomains.JetSpace μ 0 j;
          let Native := fun j : ℕ => ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 0 j;
          let M := Completion.Ambient disk;
          let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
          (∀ e q, r e q = actualCompletedHeight disk q.val) →
          (∀ e, Continuous (r e)) →
          (∀ e, ∃ z : cyl, off e z) →
          ∀ (q₀ : P) (XA : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order)),
            (XA : Set (ASDDomains.JetSpace μ 1 S.order)) =
              ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas g μ Aref Dref 1 S.order →
          ∀ (loX : Xs k →L[ℝ] X) (loY : Xs h →L[ℝ] Y),
            (∀ (x : Xs k) (i : Fin 3), (loX x).val.ofLp i =
                x.val.ofLp (Fin.castLE (Nat.succ_le_succ (Nat.succ_le_succ (le_trans (by decide : 1 ≤ 4) hOrder))) i)) →
            (∀ y : Xs h, (loY y).val.ofLp 0 = y.val.ofLp 0) →
          let Core := fun p j : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g μ Aref Dref p j;
          let jet := fun (p j : ℕ) (a : Core p j) =>
            ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ Aref Dref p j a;
          let phys := fun (p j : ℕ) (a : W p j) (u : Tensor p) => Phys p j S.weight a u;
          let scalar := fun (u : Tensor 0) (q : P) => S.weight q • u q;
          let invScale := fun (u : Tensor 0) (q : P) => (S.weight q)⁻¹ • u q;
          let coeff := fun (u : Tensor 0) (j : ℕ) =>
            CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) u j;
          let s := S.order;
          (∀ (u : Core 0 2) (x : X), x.val = jet 0 2 u →
            ∃ v : Core 0 0, v.val.val = invScale (Δref (scalar u.val.val)) ∧
              (Nref x).val = jet 0 0 v) →
                  let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
                  let Bm := fun e m => em e '' {z : cyl | z.2.val ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                  let strip := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
                  let small := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
                  let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
                  let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
                  let b := fun (m : ℕ) (t : ℝ) => Real.smoothTransition (2 * ((t-m)-3/2)) -
                    Real.smoothTransition (2 * ((t-(m+1 : ℕ))-3/2));
                  let cut := fun t : ℝ => Real.sin ((Real.pi/2) * Real.smoothTransition (t-2));
                  let base := fun (j : Fin 3) (t : ℝ) => (cut (t+j.val))^2 * b 0 t;
                  let SmoothLift := fun (χ : M → ℝ) =>
                    ∀ s : Completion.Surface disk,
                      let C := S.atlas.charts s;
                      let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
                      let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
                      ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
                        ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
                  let CutoffData := fun (γ₀ : Bool → Fin 3 → M → ℝ) =>
                    ∀ e j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ₀ e j) ∧ HasCompactSupport (γ₀ e j) ∧
                      tsupport (γ₀ e j) ⊆ Am e 0 ∧ SmoothLift (γ₀ e j) ∧
                      (∀ q : M, 0 ≤ γ₀ e j q ∧ γ₀ e j q ≤ 1) ∧
                      ∀ z : cyl, γ₀ e j (em e z) = base j z.2.val;
                  let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
                    ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                      (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                      (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                        g.tensor q v w = g.tensor (f e m q)
                          (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                      (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                        let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                        f e m (ASDGeometry.endPoint S.completion e z hz) =
                          ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                            (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
                      let push : P → P := by classical exact (region e).piecewise (f e m) id;
                      MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
                  ∀ (N : ℕ) (Wpatch : Bool → Fin N → Set M),
                    (∀ e i, IsOpen (Wpatch e i)) → (∀ e, Am e 0 ⊆ ⋃ i, Wpatch e i) →
                      (∀ (f : Bool → ℕ → OpenPartialHomeomorph P P) (γ₀ : Bool → Fin 3 → M → ℝ),
                        ShiftData f → CutoffData γ₀ →
                        ∀ (ρ : Bool → Fin N → M → ℝ),
                          (∀ e i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ e i) ∧ HasCompactSupport (ρ e i) ∧
                            tsupport (ρ e i) ⊆ Wpatch e i ∧ (∀ q : M, 0 ≤ ρ e i q ∧ ρ e i q ≤ 1) ∧ SmoothLift (ρ e i)) →
                          (∀ e q, q ∈ Am e 0 → ∑ i, ρ e i q = 1) →
                          let γbase := fun e (j : Fin 3) i (q : M) => γ₀ e j q * ρ e i q;
                          ∀ (γ : Bool → ℕ → Fin N → P → ℝ),
                            (∀ e m i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ e m i) ∧
                              tsupport (γ e m i) ⊆ strip e m ∧
                              (∀ q ∈ region e, γ e m i (f e m q) = γbase e (mode m) i q.val)) →
                          ∃ Dpatch > (0 : ℝ),
                            ∀ (x : X) (yCorrected : Xs h), (L₀ x).val.ofLp 0 = yCorrected.val.ofLp 0 →
                              ∀ e m i, ∃ patch : Xs k,
                                ((fun q : P => patch.val.ofLp 0 q) =ᵐ[μ]
                                  fun q => γ e m i q • x.val.ofLp 0 q) ∧
                                (∀ (j : Fin (k+1)), ∀ᵐ q ∂μ,
                                  q ∉ strip e m → patch.val.ofLp j q = 0) ∧
                                ‖patch‖^2 ≤ Dpatch *
                                  ((∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
                                   (∑ j : Fin (h+1), ∫ q in small e m, ‖yCorrected.val.ofLp j q‖^2 ∂μ))) →
                        ∃ (Ghigh : WithLp 2 (Xs k × ℝ) →L[ℝ] Xs h)
                          (Rhigh : WithLp 2 (Xs k × ℝ) ≃L[ℝ] Xs h) (C : ℝ),
                          Rhigh.toContinuousLinearMap = Ghigh ∧ 0 < C ∧
                          (∀ d, loY (Ghigh d) =
                            Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2))) ∧
                          (∀ (u : Core 0 k) (x : Xs k), x.val = jet 0 k u →
                            ∀ c : ℝ,
                              (fun q : P => (Ghigh (WithLp.toLp 2 (x,c))).val.ofLp 0 q) =ᵐ[μ]
                                coeff (invScale (ΔA (scalar u.val.val) + ΔA (c • cR))) 0) ∧
                          ∀ y : Xs h,
                            let low := WithLp.ofLp (Rlow.symm (loY y));
                            let high := WithLp.ofLp (Rhigh.symm y);
                            loX high.1 = low.1 ∧ high.2 = low.2 ∧
                            ‖Rhigh.symm y‖ ≤ C * ‖y‖ ∧
                            high.1.val.ofLp 0 = low.1.val.ofLp 0 ∧
                            ∀ T : Tensor 0,
                              phys 0 2 ⟨low.1.val,by
                                exact (Set.ext_iff.mp (hXs 2) low.1.val).1 low.1.property⟩ T →
                              phys 0 k ⟨high.1.val,by
                                exact (Set.ext_iff.mp (hXs k) high.1.val).1 high.1.property⟩ T := by
  classical
  intro K disk ν omega S hGeom hFlat hOrder hRegular P
  let G := S.completion
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    W Tensor Phys cyl off g ad region time hOpen hDisj hRegion hTime hTimeMeas
    hw hwPos aSol aRef aNorm aH haNorm hNormReal haRefEq
  subst haRefEq
  let aRef : Tensor 1 := fun q : P => S.weight q • aNorm q
  intro hAReal hAWeighted Aref Dref Ac Aactual hAc DA model
    Jet0 Native0 Jet2 Native2 Xs _ X Y hXs encX encY readX readY
    hEncY hPhysX hPhysY hLinearX hLinearY Δref ΔA Core2 liftCore physicalCore
    hCore Nref Qref hNref hQx hQy ζ hζ hPar hUnit μ coefficientBasis D hζValue
    hν z₀ Kb B μb EndR EndH H spectral b freq readScalar ι TB
    hRot hι hNativeGraph hDiag γ hγ hδ hGap hFreqZero hFreqGap color hc fR hfInv hb
    step cR L₀ gR gRef Rlow hRefSmooth hReferenceColumn hL₀ hGR hRlow hEncX
    k h Jet Native M em hHeight hReadCont hNonempty q₀ XA hXA loX loY hLoX hLoY
    Core jet phys scalar invScale coeff s hNrefCore
    Am Bm strip small tail mode bump cut base SmoothLift CutoffData ShiftData
    N Wpatch hWpatch hWpatchCover hLocalWindows
  have hX : (X : Set Jet2) = Native2 := hXs 2
  have hY : (Y : Set Jet0) = Native0 := hXs 0
  have h2 : (2 : ℕ) ≤ k := by
    change 2 ≤ S.order + 1
    omega
  have hνNat : 0 < ν := Nat.cast_pos.mp hν
  have hShells :=
    OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.the_actual_original_reference_and_translated_end_slabs_have_compact_full_axis_plateaus
      S hGeom
  let aNative : XA := ⟨aH.val, by
    change aH.val ∈ (XA : Set _)
    exact (Set.ext_iff.mp hXA aH.val).2 aH.property⟩
  have hLiftValue (u : Core2) : (liftCore u).val = jet 0 2 u := by
    have hv := hEncX (liftCore u)
    change (encX (encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas g μ Aref Dref 0 2 u))).val =
      (liftCore u).val at hv
    rw [Homeomorph.apply_symm_apply] at hv
    exact hv.symm
  have hLcore (u : Core2) (x : X) (hx : x.val = jet 0 2 u) :
      ∀ᵐ p ∂μ, readY (L₀ x) p 0 = ΔA (physicalCore u) p 0 := by
    have eq : x = liftCore u := Subtype.ext (hx.trans (hLiftValue u).symm)
    rw [eq]
    exact hL₀ u
  -- Construct the rank-one native connection plateaus and cutoff operators on all integer shifts from AGY77.
  have hPlateauAll :=
    OriginalASDActualEndPlateausLocalizeTheNativeConnection.the_actual_end_plateau_multiplies_the_same_rank_one_native_connection_with_local_energy.{u}
      S hGeom region hOpen hRegion hNonempty (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2)
  let ηM := Classical.choose hPlateauAll.2
  have hηMSpec := Classical.choose_spec hPlateauAll.2
  have hηMProp := hηMSpec.1
  have hCutExist := hηMSpec.2 s XA hXA
  let Dcut := Classical.choose hCutExist
  have hCutSpec1 := Classical.choose_spec hCutExist
  let Cut := Classical.choose hCutSpec1
  have hCutSpec := Classical.choose_spec hCutSpec1
  have hDcut : 0 < Dcut := hCutSpec.1
  have hCutProp := hCutSpec.2
  let η : Bool → ℕ → P → ℝ := fun e m q => ηM e m q.val
  have hηProp (e : Bool) (m : ℕ) :
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (η e m) ∧ ∀ q ∈ small e m, η e m q = 1 := by
    refine ⟨(hηMProp e m).1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)), ?_⟩
    intro q hq
    obtain ⟨z, hzOff, hz1, hEnd⟩ := (hRegion e q).1 hq.1
    have hqTime : time e q = z.2.val := by
      rw [← hEnd]
      exact hTime e z hzOff hz1
    have hInT : q.val ∈ em e '' {z : cyl | z.2.val ∈ Ioo ((23 / 16 : ℝ) + m) (49 / 16 + m)} :=
      ⟨z, by show z.2.val ∈ Ioo ((23 / 16 : ℝ) + m) (49 / 16 + m); rw [← hqTime]; exact hq.2,
        congrArg Subtype.val hEnd⟩
    exact (hηMProp e m).2.2.2.2.2.1 q.val hInT
  have hStripEq (e : Bool) (m : ℕ) :
      {q : P | q.val ∈ em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m)}} =
        strip e m := by
    ext q
    constructor
    · rintro ⟨z, hzIoo, hzem⟩
      have hzOff : off e z := by
        change em e z ∉ Set.range (Completion.surfaceMap disk)
        rw [hzem]
        exact q.property
      have hz1 : (1 : ℝ) < z.2.val := by
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hzIoo.1]
      have hEnd : ASDGeometry.endPoint G e z hzOff = q := Subtype.ext hzem
      have hqReg : q ∈ region e := (hRegion e q).2 ⟨z, hzOff, hz1, hEnd⟩
      have hqTime : time e q = z.2.val := by
        rw [← hEnd]
        exact hTime e z hzOff hz1
      exact ⟨hqReg, hqTime.symm ▸ hzIoo⟩
    · rintro ⟨hqReg, hqIoo⟩
      obtain ⟨z, hzOff, hz1, hEnd⟩ := (hRegion e q).1 hqReg
      have hqTime : time e q = z.2.val := by
        rw [← hEnd]
        exact hTime e z hzOff hz1
      exact ⟨z, by show z.2.val ∈ Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m); rw [← hqTime]; exact hqIoo,
        congrArg Subtype.val hEnd⟩
  have hCutZero (e : Bool) (m : ℕ) :
      (fun q : P => (Cut e m aNative).val.ofLp 0 q) =ᵐ[μ]
        fun q => η e m q • aNative.val.ofLp 0 q :=
    ((hCutProp e m).2 aNative).1
  have hCutEnergy (e : Bool) (m : ℕ) :
      ‖Cut e m aNative‖ ^ 2 ≤ Dcut ^ 2 *
        (∑ j : Fin (s + 1), ∫ q in strip e m, ‖aNative.val.ofLp j q‖ ^ 2 ∂μ) := by
    rw [← hStripEq e m]
    exact ((hCutProp e m).2 aNative).2.2.2.1
  -- Supply the compact body higher native return from B1530 and B1526.
  have axisWindows :=
    KnotHolonomy.ProofExecution20261113.OriginalASDArbitraryCenterAxisBodyHasItsActualHigherWindows.the_original_low_inverse_has_its_same_higher_native_windows_at_every_physical_axis_center.{u}
      S hGeom hFlat hOrder hRegular hFrames region time hOpen hDisj hRegion hTime hTimeMeas
      aSol aRef aH hAReal hAWeighted Aactual hAc DA model X Y hX hY encX encY readX readY
      hEncY hPhysX hPhysY hLinearX hLinearY hCore Nref Qref hNref hQx hQy
      ζ hζ hPar hUnit hζValue hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
      γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
      L₀ gR gRef Rlow hRefSmooth hReferenceColumn hL₀ hGR hRlow hEncX XA hXA (Xs h) (hXs h) loY hLoY
  have hBodyCallback :
      ∀ bodyWeight : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ bodyWeight →
        HasCompactSupport bodyWeight →
        (∀ e (z : cyl), bodyWeight (em e z) =
          Real.cos ((Real.pi / 2) * Real.smoothTransition (z.2.val - 2))) →
        (∀ q ∉ Set.range (em false) ∪ Set.range (em true), bodyWeight q = 1) →
        ∃ Dbody > (0 : ℝ), ∀ y : Xs h,
          let low := WithLp.ofLp (Rlow.symm (loY y));
          ∃ body : Xs k, ‖body‖ ≤ Dbody * ‖y‖ ∧
            ((fun q : P => body.val.ofLp 0 q) =ᵐ[μ]
              fun q => (bodyWeight q.val) ^ 2 • low.1.val.ofLp 0 q) := by
    intro bodyWeight hBodySmooth hBodyCompact hBodyEnd hBodyMiddle
    exact
      KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyHighNativeReturn.the_same_literal_compact_body_has_its_high_native_piece_for_the_original_low_inverse.{u}
        S hGeom hFlat hOrder hRegular hFrames region time hOpen hDisj hRegion hTime hTimeMeas
        aSol aRef aH hAReal hAWeighted Aactual hAc DA model X Y hX hY encX encY readX readY
        hEncY hPhysX hPhysY hLinearX hLinearY hCore Nref Qref hNref hQx hQy
        ζ hζ hPar hUnit hζValue hν z₀ b freq readScalar ι TB hRot hι hNativeGraph hDiag
        γ hγ hδ hGap hFreqZero hFreqGap hc hfInv hb
        L₀ gR Rlow hL₀ hGR hRlow hEncX bodyWeight hBodySmooth hBodyCompact hBodyEnd hBodyMiddle
        XA hXA (Xs k) (Xs h) (hXs k) (hXs h) loY hLoY axisWindows
  -- Assemble the higher scalar inverse via B1560.
  exact
    KnotHolonomy.ProofExecution20261113.OriginalASDCanonicalEndReturnsGiveTheActualHigherInverse.the_same_original_canonical_end_windows_and_corrected_forcing_give_the_higher_inverse.{u}
      S (fun a => (hFrames a).1) (fun a => (hFrames a).2.2.2) hFrames hνNat hGeom hRegular
      region time hOpen hDisj hRegion hTime hHeight hReadCont hNonempty hShells.1
      ζ hζ (fun q hq => ⟨hUnit q hq, hPar q hq⟩) h2 q₀ model XA hXA hOrder hw hwPos
      aNative aNorm haNorm hNormReal hAWeighted hRefSmooth DA
      Xs hXs loX loY hLoX hLoY encY readY hEncY hPhysY hLinearY
      Nref L₀ gRef gR Rlow hNrefCore hLcore hReferenceColumn hGR hRlow
      η Cut Dcut hDcut hηProp hCutZero hCutEnergy
      N Wpatch hWpatch hWpatchCover hBodyCallback hLocalWindows

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAndConnectionPlateauSupplyTheHighScalarInverse
