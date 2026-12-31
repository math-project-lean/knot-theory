import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundariesGiveTheClosedNativeWeightedScalarInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedInverseHasTheReferenceWeakEquationWithItsExactConnectionForcing
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

namespace KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator

universe u

open KnotHolonomy.Dots.Development.GaugeGeometry

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1505:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7d713f95e832_B1505_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS"

private theorem eq_of_dense_agreement {U V : Type*}
    [TopologicalSpace U] [TopologicalSpace V] [T2Space V]
    {A : Set U} (hA : Dense A)
    (f g : U → V) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ A, f x = g x) : ∀ x, f x = g x := by
  intro x
  exact closure_minimal h (isClosed_eq hf hg) (hA x)

private theorem continuous_diagonal {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (M : U →L[ℝ] U →L[ℝ] V) : Continuous (fun a => M a a) :=
  M.continuous.clm_apply continuous_id

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option maxHeartbeats 15500000 in
theorem the_original_higher_extended_action_has_the_same_low_operator_and_physical_core_value :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    (∀ e q, readTime e q = actualCompletedHeight disk q.val) →
    (∀ e, Continuous (readTime e)) →
    (∀ e, ∃ z : cyl, off e z) →
    (∀ (e : Bool) (m : ℕ),
      let Am := em e '' {z : cyl | z.2.val ∈ Icc ((3 / 2 : ℝ)+m) (3+m)};
      let Bm := em e '' {z : cyl | z.2.val ∈ Ioo ((5 / 4 : ℝ)+m) (13/4+m)};
      IsCompact Am ∧ IsOpen Bm ∧ Am ⊆ Bm) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let b := ASDDomains.coefficientBasis;
      let Tensor := ASDAdjoint.CovariantTensor E;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Sob := fun p k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let jet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      let phys := fun (p k : ℕ) (a : Sob p k) (u : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a u;
      let scalar := fun (u : Tensor 0) (q : P) => S.weight q • u q;
      let invScale := fun (u : Tensor 0) (q : P) => (S.weight q)⁻¹ • u q;
      let coeff := fun (u : Tensor 0) (j : ℕ) =>
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) u j;
      let s := S.order;
      let k := s+1;
      let h := s-1;
      ∀ (h2 : 2 ≤ k) (q₀ : P) (model : ASDAdjoint.ModelIdentification)
        (XA : Submodule ℝ (Jet 1 s)) (hXA : (XA : Set (Jet 1 s)) = Native 1 s),
        ∀ (aH : XA) (aRef : Tensor 1),
          phys 1 s ⟨aH.val,by
            change aH.val ∈ Native 1 s
            rw [← hXA]
            exact aH.property⟩ aRef →
          CovariantSobolev.SmoothTensor ad aRef →
          let Ac := ASDAdjoint.addToConnection E Aref aRef;
          ∀ DA : ASDAdjoint.NativeAdjointConnection E J Ac,
          let ΔA := scalarNativeDeltaCore E J g Ac DA;
          ∀ (X : (j : ℕ) → Submodule ℝ (Jet 0 j)),
            (∀ j, (X j : Set (Jet 0 j)) = Native 0 j) →
            ∀ (loX : X k →L[ℝ] X 2) (loY : X h →L[ℝ] X 0),
              (∀ x (i : Fin 3), (loX x).val.ofLp i =
                x.val.ofLp (Fin.castLE (Nat.succ_le_succ h2) i)) →
              (∀ y, (loY y).val.ofLp 0 = y.val.ofLp 0) →
              ∀ (encY : X 0 ≃ₜ Sob 0 0) (readY : X 0 → Tensor 0),
                (∀ y, (encY y).val = y.val) → (∀ y, phys 0 0 (encY y) (readY y)) →
                (∀ y z (c : ℝ), readY (y+c•z) = readY y+c•readY z) →
                ∀ (Nref L₀ : X 2 →L[ℝ] X 0)
                  (gRef gR : ℝ →L[ℝ] X 0) (Rlow : WithLp 2 (X 2 × ℝ) ≃L[ℝ] X 0),
                  (∀ (u : Core 0 2) (x : X 2), x.val = jet 0 2 u →
                    ∃ out : Core 0 0, out.val.val = invScale (Δref (scalar u.val.val)) ∧ (Nref x).val = jet 0 0 out) →
                  (∀ (u : Core 0 2) (x : X 2), x.val = jet 0 2 u →
                    ∀ᵐ q ∂μ, readY (L₀ x) q 0 = ΔA (scalar u.val.val) q 0) →
                  (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                  (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                  (∀ d : WithLp 2 (X 2 × ℝ), Rlow d = L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                  ∃ Ghigh : WithLp 2 (X k × ℝ) →L[ℝ] X h,
                    (∀ d, loY (Ghigh d) =
                      Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2))) ∧
                    ∀ (u : Core 0 k) (x : X k), x.val = jet 0 k u →
                      ∀ c : ℝ,
                        (fun q : P => (Ghigh (WithLp.toLp 2 (x,c))).val.ofLp 0 q) =ᵐ[μ]
                          coeff (invScale (ΔA (scalar u.val.val) + ΔA (c • cR))) 0 := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E g Dref ad Adj Tan AdjMap TanMap hAdj hTan hGeom hRegular cyl em off
    region readTime hOpen hDisj hRegion hTime hHeight hReadCont hNonempty hShells
    ζ hζ hζPar χ cR Δref J μ Aref b Tensor Jet Native Sob Core jet phys scalar invScale coeff
    s k h h2 q₀ model XA hXA aH aRef hPhysARef haRef Ac DA ΔA X hX
    loX loY hLoX hLoY encY readY hEnc hPhysY hReadLinear Nref L₀ gRef gR Rlow
    hNrefCore hLCore hGRef hGR hRlow
  have hs : 4 ≤ s := hGeom.order_admissible
  have hs₁ : 1 ≤ s := by omega
  let invW (q : P) := (S.weight q)⁻¹
  have hProp : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E S.atlas (fun e : Bool => e = false) S.delta S.weight := hRegular
  have hRes : KnotHolonomy.FullContracts20261013.ASDDomains.EndRescalingCondition
      (G := G) (fun e : Bool => e = false) S.delta S.weight := hProp.1
  have hw : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hRes.1
  have hwPos (q : P) : 0 < S.weight q := (hRes.2.1 q).1
  have hwi : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ invW :=
    hw.inv₀ (fun q => (hwPos q).ne')
  let α (a : Tensor 1) : Tensor 1 := fun q => S.weight q • a q
  let aNorm : Tensor 1 := fun q => invW q • aRef q
  have haNorm : CovariantSobolev.SmoothTensor ad aNorm :=
    original_smooth_scalar_mul_tensor E J invW hwi 1 aRef haRef
  have hαNorm : α aNorm = aRef := by
    funext q
    change S.weight q • ((S.weight q)⁻¹ • aRef q) = aRef q
    calc
      _ = (S.weight q * (S.weight q)⁻¹) • aRef q := smul_smul _ _ _
      _ = _ := by rw [mul_inv_cancel₀ (hwPos q).ne', one_smul]
  have hConnNorm : ASDAdjoint.addToConnection E Aref (α aNorm) = Ac :=
    congrArg (ASDAdjoint.addToConnection E Aref) hαNorm
  let DNorm : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref (α aNorm)) := hConnNorm.symm ▸ DA
  have hRetarget (A A' : E.NativeConnection) (e : A = A')
      (D : ASDAdjoint.NativeAdjointConnection E J A') (f : Tensor 0) :
      scalarNativeDeltaCore E J g A (e.symm ▸ D) f = scalarNativeDeltaCore E J g A' D f := by
    cases e
    rfl
  have hΔNorm (f : Tensor 0) :
      scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (α aNorm)) DNorm f =
        ΔA f :=
    hRetarget _ Ac hConnNorm DA f
  run_tac liftM (recordBoundary "SAME_NORMALIZED_PHYSICAL_CONNECTION_AND_NATIVE_DERIVATIVE")
  let coeffP (p : ℕ) (T : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  let zRead (p : ℕ) (q : P) :=
    CFCMetricReadout.originalTensorReadout (p := p) (V := Adj) ad g q b
  have hTensorCoeff (p : ℕ) (T : Tensor p) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = zRead p q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [CovariantWeakSobolev.weightedTensor,zRead,CFCMetricReadout.originalTensorReadout_full_value]
  have hZeroCoeff (p : ℕ) (T : Tensor p) (q : P) : coeffP p T 0 q = zRead p q (T q) := by
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
      (CovariantSobolev.jetAt ad g Dref.val T 0 q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
      CovariantSobolev.metricFiberCoefficient ad b q (T q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change T q (fun l => FiberBundle.extend (Model 4) (CovariantSobolev.metricFrame g q (i.1 l)) q) =
      T q (fun l => CovariantSobolev.metricFrame g q (i.1 l))
    exact congrArg (T q) (funext fun l => FiberBundle.extend_apply_self _ _)
  have normalized_phys (p n : ℕ) (x : Sob p n) (T : Tensor p) (hx : phys p n x T) :
      (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] coeffP p (fun q => invW q • T q) 0 := by
    change (fun q => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q) =ᵐ[μ]
      (fun q => S.weight q • (x.val.ofLp 0) q) at hx
    filter_upwards [hx] with q hq
    rw [hTensorCoeff] at hq
    rw [hZeroCoeff]
    change (x.val.ofLp 0) q = zRead p q (invW q • T q)
    rw [map_smul,hq]
    symm
    calc
      _ = (invW q * S.weight q) • (x.val.ofLp 0) q := smul_smul _ _ _
      _ = _ := by
        change ((S.weight q)⁻¹ * S.weight q) • (x.val.ofLp 0) q = _
        rw [inv_mul_cancel₀ (hwPos q).ne',one_smul]
  let ax : Sob 1 s := ⟨aH.val, by
    change aH.val ∈ Native 1 s
    rw [← hXA]
    exact aH.property⟩
  have hA0 : (fun q : P => aH.val.ofLp 0 q) =ᵐ[μ] coeffP 1 aNorm 0 :=
    normalized_phys 1 s ax aRef hPhysARef
  have hA01 :
      ∀ i : Fin 2, let slot : Fin (s+1) := ⟨i.val,by omega⟩;
        (fun q : P => aH.val.ofLp slot q) =ᵐ[μ] coeffP 1 aNorm i.val :=
    OriginalASDSmoothPhysicalRepresentativeIdentifiesItsActualFirstNativeJet.the_same_smooth_representative_identifies_the_original_first_covariant_jet_in_the_completion
      S hGeom 1 s hs₁ XA hXA aH aNorm haNorm hA0
  have core_read {p n : ℕ} (a : Core p n) (i : Fin (n+1)) :
      (fun q : P => (jet p n a).ofLp i q) =ᵐ[μ] coeffP p a.val.val i.val :=
    (a.val.property.2 i).coeFn_toLp
  have low_phys_read (y : X 0) (T : Tensor 0) (hT : ∀ᵐ q ∂μ, readY y q 0 = T q 0) :
      (fun q : P => y.val.ofLp 0 q) =ᵐ[μ] coeff (invScale T) 0 := by
    have hy := normalized_phys 0 0 (encY y) (readY y) (hPhysY y)
    rw [hEnc y] at hy
    filter_upwards [hy,hT] with q hyq hq
    rw [hyq]
    change coeffP 0 (invScale (readY y)) 0 q = coeffP 0 (invScale T) 0 q
    rw [hZeroCoeff 0 (invScale (readY y)) q, hZeroCoeff 0 (invScale T) q]
    apply congrArg (zRead 0 q)
    change invW q • readY y q = invW q • T q
    apply congrArg (fun C => invW q • C)
    apply ContinuousMultilinearMap.ext
    intro i
    exact (congrArg (readY y q) (Subsingleton.elim i 0)).trans
      (hq.trans (congrArg (T q) (Subsingleton.elim 0 i)))
  have inv_scale_sub (F U : Tensor 0) :
      (fun q : P => invW q • (F q - U q)) = invScale (F-U) := by
    funext q
    change invW q • (F q - U q) = invW q • ((F-U) q)
    have hsub : (F-U) q = F q - U q := rfl
    exact congrArg (fun x => invW q • x) hsub.symm
  have sub_low_read (y z : X 0) (T U : Tensor 0)
      (hy : (fun q : P => y.val.ofLp 0 q) =ᵐ[μ] coeff (invScale T) 0)
      (hz : (fun q : P => z.val.ofLp 0 q) =ᵐ[μ] coeff (invScale U) 0) :
      (fun q : P => (y-z).val.ofLp 0 q) =ᵐ[μ] coeff (invScale (T-U)) 0 := by
    have hSub : (y-z).val.ofLp 0 = y.val.ofLp 0 - z.val.ofLp 0 := rfl
    rw [hSub]
    filter_upwards [Lp.coeFn_sub (y.val.ofLp 0) (z.val.ofLp 0),hy,hz] with q hq hyq hzq
    rw [hq]
    change (y.val.ofLp 0) q - (z.val.ofLp 0) q = _
    rw [hyq,hzq]
    change coeffP 0 (invScale T) 0 q - coeffP 0 (invScale U) 0 q = coeffP 0 (invScale (T-U)) 0 q
    rw [hZeroCoeff,hZeroCoeff,hZeroCoeff]
    change zRead 0 q (invW q • T q) - zRead 0 q (invW q • U q) =
      zRead 0 q (invW q • (T q - U q))
    simp only [map_smul,map_sub]
    exact (smul_sub (invW q) (zRead 0 q (T q)) (zRead 0 q (U q))).symm
  run_tac liftM (recordBoundary "ORIGINAL_TWO_ACTUAL_CONNECTION_SLOTS_AND_LOW_PHYSICAL_READ")

  let red : Bool → Prop := fun e => e = false
  have hRestr := OriginalASDScalarHigherJetRestrictsToTheSameLowerPhysicalDomain.the_same_original_completed_scalar_jet_has_a_bounded_faithful_order_restriction
    S hGeom X hX
  obtain ⟨restrict, hRestrSlot, hRestrInj, _, _, _, hRestrCore, _⟩ := hRestr
  have same_zero_output (y z : X 0) (hz : y.val.ofLp 0 = z.val.ofLp 0) : y = z := by
    apply hRestrInj 0 0 (le_refl 0)
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact (hRestrSlot 0 0 (le_refl 0) y 0).trans
      (hz.trans (hRestrSlot 0 0 (le_refl 0) z 0).symm)
  have same_loX (x : X k) : loX x = restrict 2 k h2 x := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    exact (hLoX x i).trans (hRestrSlot 2 k h2 x i).symm
  have downCore (u : Core 0 k) (x : X k) (hx : x.val = jet 0 k u) :
      ∃ v : Core 0 2, v.val.val = u.val.val ∧ (loX x).val = jet 0 2 v := by
    obtain ⟨v,hVal,hJet⟩ := hRestrCore 2 k h2 u x hx
    exact ⟨v,hVal,(congrArg Subtype.val (same_loX x)).trans hJet⟩
  have refParent :=
    OriginalASDWeightConjugatedReferenceLaplacianHasItsActualHigherClosedAction.the_same_original_weight_conjugated_reference_laplacian_extends_to_every_higher_native_domain
      S hGeom hTan red hRegular region hOpen hRegion X hX Nref hNrefCore
  obtain ⟨_D,N,_,_,hNDown⟩ := refParent
  have hkh : k = h+2 := by dsimp [k,h]; omega
  have refBlock (n : ℕ) (hn : n = h+2) (hl : 2 ≤ n) (down : X n →L[ℝ] X 2)
      (hd : ∀ (x : X n) (i : Fin 3), (down x).val.ofLp i =
        x.val.ofLp (Fin.castLE (Nat.succ_le_succ hl) i)) :
      ∃ R : X n →L[ℝ] X h, loY.comp R = Nref.comp down := by
    subst n
    exact ⟨N h, hNDown h down loY hd hLoY⟩
  obtain ⟨Nhigh,hNhigh⟩ := refBlock k hkh h2 loX hLoX
  have cParent :=
    OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport.the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support
      S hGeom hRegular region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
  have hcSmooth : CovariantSobolev.SmoothTensor ad cR := cParent.1
  have hcOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR := cParent.2.1
  have crefParent :=
    OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain.the_original_reference_cartan_column_has_the_same_native_high_value_and_low_read
      S hAdj hTan hGeom hRegular region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      X hX encY readY gRef hEnc hPhysY hGRef
  obtain ⟨_A,_shell,Cref,hCartan,_,_,hCrefDown⟩ := crefParent
  let RefCol := Cref h
  have hRefCol : loY.comp RefCol = gRef := hCrefDown h loY hLoY
  run_tac liftM (recordBoundary "SAME_REFERENCE_BLOCK_CARTAN_AND_EXACT_LOWER_CORE")
  let Good : Set (X k) :=
    {x | ∃ (u : Core 0 k) (H : ℝ),
      x.val = jet 0 k u ∧
      (∀ q : P, q.val ∉ originalCompletionCompactBody disk H → u.val.val q = 0) ∧
      CovariantSobolev.SmoothTensor ad (scalar u.val.val) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (scalar u.val.val) ∧
      ∀ j : ℕ, MemLp (coeff (scalar u.val.val) j) ∞ μ}
  have hGood : Dense Good :=
    OriginalASDAmbientCompactNativeScalarCoresAreDenseWithBoundedPhysicalJets.the_actual_scalar_domain_has_dense_ambient_compact_cores_with_every_physical_jet_bounded
      S hGeom hAdj hTan region readTime red hOpen hDisj hRegion hHeight hReadCont hNonempty
      hShells hRegular k (X k) (hX k)
  let incA (ac : Core 1 s) : XA := ⟨jet 1 s ac, by
    change jet 1 s ac ∈ (XA : Set (Jet 1 s))
    rw [hXA]
    exact subset_closure (mem_range_self ac)⟩
  have hDenseA : DenseRange incA := by
    intro a
    rw [Metric.mem_closure_iff]
    intro ε hε
    have ha : a.val ∈ closure (Set.range (jet 1 s)) := by
      change a.val ∈ Native 1 s
      rw [← hXA]
      exact a.property
    obtain ⟨z,⟨ac,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp ha ε hε
    exact ⟨incA ac,mem_range_self _,hz⟩
  let pertParent :=
    OriginalASDWeightConjugatedConnectionDifferenceHasItsSameHigherClosedAction.the_actual_weight_conjugated_native_connection_difference_has_the_same_closed_higher_action
      S hGeom hTan red hRegular region hOpen hRegion q₀ XA (X k) (X h) hXA (hX k) (hX h)
  obtain ⟨_CP,P₁,P₂,_,_,hPCore⟩ := pertParent
  let Pert := P₁ aH + P₂ aH aH
  have smooth_α (a : Tensor 1) (ha : CovariantSobolev.SmoothTensor ad a) :
      CovariantSobolev.SmoothTensor ad (α a) :=
    original_smooth_scalar_mul_tensor E J S.weight hw 1 a ha
  have same_core_tensor (a b : Core 0 h) (hVal : a.val.val = b.val.val) : a = b :=
    Subtype.ext (Subtype.ext hVal)
  run_tac liftM (recordBoundary "SAME_HIGH_CONJUGATED_PERTURBATION_AND_TWO_DENSE_CARRIERS")
  have pert_on_good (x : X k) (hx : x ∈ Good) :
      loY (Pert x) = L₀ (loX x) - Nref (loX x) := by
    obtain ⟨u,_H,hu,_,huSmooth,huOrb,huInf⟩ := hx
    let v : Tensor 0 := scalar u.val.val
    have fixedParent :=
      OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn.the_literal_bounded_cartan_argument_gives_the_higher_native_connection_difference_column
        S hGeom hTan red hRegular region hOpen hRegion hs
        v huSmooth huOrb huInf q₀ XA (X h) hXA (hX h)
    obtain ⟨_CQ,Q₁,Q₂,_,_,hQCore,hQZero⟩ := fixedParent
    let lhs (a : XA) := P₁ a x + P₂ a a x
    let rhs (a : XA) := Q₁ a + Q₂ a a
    have hLhs : Continuous lhs := by
      letI : SeminormedAddCommGroup (X k →L[ℝ] X h) :=
        ContinuousLinearMap.toSeminormedAddCommGroup
      letI : NormedSpace ℝ (X k →L[ℝ] X h) := ContinuousLinearMap.toNormedSpace
      exact (P₁.continuous.clm_apply continuous_const).add
        ((continuous_diagonal P₂).clm_apply continuous_const)
    have hRhs : Continuous rhs := Q₁.continuous.add (continuous_diagonal Q₂)
    have hAgree (ac : Core 1 s) : lhs (incA ac) = rhs (incA ac) := by
      have hActual :=
        OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
          S (α ac.val.val) (smooth_α ac.val.val ac.val.property.1)
      obtain ⟨_,_,⟨Dₐ⟩⟩ := hActual
      obtain ⟨f,hf,hfJet⟩ := hPCore ac u (incA ac) x rfl hu Dₐ
      obtain ⟨p,hp,hpJet⟩ := hQCore ac (incA ac) rfl Dₐ
      have hfp : f = p := same_core_tensor f p (hf.trans hp.symm)
      apply Subtype.ext
      exact hfJet.trans ((congrArg (jet 0 h) hfp).trans hpJet.symm)
    have hDenseEq : lhs aH = rhs aH :=
      eq_of_dense_agreement hDenseA lhs rhs hLhs hRhs (by
        rintro _ ⟨ac,rfl⟩
        exact hAgree ac) aH
    have hRough := hQZero model aH aNorm haNorm hA01 DNorm
    change (fun q : P => (rhs aH).val.ofLp 0 q) =ᵐ[μ]
      coeff (fun q : P => invW q •
        (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (α aNorm)) DNorm v q -
          Δref v q)) 0 at hRough
    have hHighRead : (fun q : P => (Pert x).val.ofLp 0 q) =ᵐ[μ]
        coeff (invScale (ΔA v - Δref v)) 0 := by
      change (fun q : P => (lhs aH).val.ofLp 0 q) =ᵐ[μ] _
      rw [hDenseEq]
      have hRough' : (fun q : P => (rhs aH).val.ofLp 0 q) =ᵐ[μ]
          coeff (fun q : P => invW q • (ΔA v q - Δref v q)) 0 := by
        simpa only [hΔNorm] using hRough
      rw [inv_scale_sub] at hRough'
      exact hRough'
    obtain ⟨u₂,hu₂,hu₂Jet⟩ := downCore u x hu
    have hu₂Phys : scalar u₂.val.val = v := congrArg scalar hu₂
    have hLA := hLCore u₂ (loX x) hu₂Jet
    rw [hu₂Phys] at hLA
    have hLoA := low_phys_read (L₀ (loX x)) (ΔA v) hLA
    obtain ⟨out,hVal,hJet⟩ := hNrefCore u₂ (loX x) hu₂Jet
    rw [hu₂Phys] at hVal
    have hLoRef : (fun q : P => (Nref (loX x)).val.ofLp 0 q) =ᵐ[μ] coeff (invScale (Δref v)) 0 := by
      rw [hJet]
      change (fun q : P => (jet 0 0 out).ofLp 0 q) =ᵐ[μ] coeffP 0 (invScale (Δref v)) 0
      rw [← hVal]
      exact core_read out 0
    have hLow := sub_low_read (L₀ (loX x)) (Nref (loX x)) (ΔA v) (Δref v) hLoA hLoRef
    apply same_zero_output
    rw [hLoY]
    exact Lp.ext (hHighRead.trans hLow.symm)
  have hPertDown (x : X k) : loY (Pert x) = L₀ (loX x) - Nref (loX x) :=
    eq_of_dense_agreement hGood _ _ (loY.continuous.comp Pert.continuous)
      ((L₀.continuous.comp loX.continuous).sub (Nref.continuous.comp loX.continuous))
      pert_on_good x
  run_tac liftM (recordBoundary "ACTUAL_HIGH_PERTURBATION_HAS_SAME_LOW_ORDINARY_ACTION")

  have cDiffParent :=
    OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn.the_literal_bounded_cartan_argument_gives_the_higher_native_connection_difference_column
      S hGeom hTan red hRegular region hOpen hRegion hs
      cR hcSmooth hcOrb (fun j => (hCartan j).2.1) q₀ XA (X h) hXA (hX h)
  obtain ⟨_D,Qc₁,Qc₂,_,_,_,hQcZero⟩ := cDiffParent
  let cDiff := Qc₁ aH + Qc₂ aH aH
  have hCartanDiffRead :
      (fun q : P => cDiff.val.ofLp 0 q) =ᵐ[μ] coeff (invScale (ΔA cR - Δref cR)) 0 := by
    have h0 := hQcZero model aH aNorm haNorm hA01 DNorm
    change (fun q : P => cDiff.val.ofLp 0 q) =ᵐ[μ]
      coeff (fun q : P => invW q •
        (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (α aNorm)) DNorm cR q -
          Δref cR q)) 0 at h0
    have h0' : (fun q : P => cDiff.val.ofLp 0 q) =ᵐ[μ]
        coeff (fun q : P => invW q • (ΔA cR q - Δref cR q)) 0 := by
      simpa only [hΔNorm] using h0
    rw [inv_scale_sub] at h0'
    exact h0'
  have hRefOne : ∀ᵐ q ∂μ, readY (gRef 1) q 0 = Δref cR q 0 := by
    simpa only [one_smul] using hGRef 1
  have hTrueOne : ∀ᵐ q ∂μ, readY (gR 1) q 0 = ΔA cR q 0 := by
    simpa only [one_smul] using hGR 1
  have hCartanDiffDown : loY cDiff = gR 1 - gRef 1 := by
    apply same_zero_output
    rw [hLoY]
    have hr := low_phys_read (gR 1) (ΔA cR) hTrueOne
    have hrf := low_phys_read (gRef 1) (Δref cR) hRefOne
    have hDiff := sub_low_read (gR 1) (gRef 1) (ΔA cR) (Δref cR) hr hrf
    exact Lp.ext (hCartanDiffRead.trans hDiff.symm)
  let Cdiff : ℝ →L[ℝ] X h := ContinuousLinearMap.toSpanSingleton ℝ cDiff
  let Ctotal : ℝ →L[ℝ] X h := RefCol + Cdiff
  have hCdiffMap : loY.comp Cdiff = gR - gRef := by
    apply ContinuousLinearMap.ext_ring
    simpa only [ContinuousLinearMap.comp_apply, sub_apply, Cdiff,
      ContinuousLinearMap.toSpanSingleton_apply_one] using hCartanDiffDown
  have hCtotal (c : ℝ) : loY (Ctotal c) = gR c := by
    have h1 : loY (RefCol c) = gRef c := DFunLike.congr_fun hRefCol c
    have h2 : loY (Cdiff c) = gR c - gRef c := DFunLike.congr_fun hCdiffMap c
    change loY (RefCol c + Cdiff c) = gR c
    rw [map_add,h1,h2]
    abel
  run_tac liftM (recordBoundary "SAME_CARTAN_COLUMN_AT_ONE_AND_EVERY_REAL_COEFFICIENT")
  let ordinary : X k →L[ℝ] X h := Nhigh + Pert
  have hOrdinary (x : X k) : loY (ordinary x) = L₀ (loX x) := by
    have hr : loY (Nhigh x) = Nref (loX x) := DFunLike.congr_fun hNhigh x
    change loY (Nhigh x + Pert x) = _
    rw [map_add,hr,hPertDown]
    abel
  let fromX := WithLp.fstL 2 ℝ (X k) ℝ
  let fromR := WithLp.sndL 2 ℝ (X k) ℝ
  let Ghigh : WithLp 2 (X k × ℝ) →L[ℝ] X h :=
    ordinary.comp fromX + Ctotal.comp fromR
  have downHigh (d : WithLp 2 (X k × ℝ)) :
      loY (Ghigh d) = Rlow (WithLp.toLp 2 (loX (WithLp.ofLp d).1,(WithLp.ofLp d).2)) := by
    change loY (ordinary ((WithLp.ofLp d).1) + Ctotal ((WithLp.ofLp d).2)) = _
    rw [map_add,hOrdinary,hCtotal,hRlow] <;> rfl
  refine ⟨Ghigh,downHigh,?_⟩
  intro u x hx c
  obtain ⟨u₂,hu₂,hu₂Jet⟩ := downCore u x hx
  let d : WithLp 2 (X k × ℝ) := WithLp.toLp 2 (x,c)
  have hLower : loY (Ghigh d) = L₀ (loX x) + gR c :=
    (downHigh d).trans (hRlow (WithLp.toLp 2 (loX x,c)))
  have hZ : (Ghigh d).val.ofLp 0 = (L₀ (loX x) + gR c).val.ofLp 0 :=
    (hLoY (Ghigh d)).symm.trans (congrArg (fun y : X 0 => y.val.ofLp 0) hLower)
  have hAdd : readY (L₀ (loX x) + gR c) = readY (L₀ (loX x)) + readY (gR c) := by
    simpa only [one_smul] using hReadLinear (L₀ (loX x)) (gR c) (1 : ℝ)
  have hLA := hLCore u₂ (loX x) hu₂Jet
  have hu₂Phys : scalar u₂.val.val = scalar u.val.val := congrArg scalar hu₂
  rw [hu₂Phys] at hLA
  have hLow : ∀ᵐ q ∂μ, readY (L₀ (loX x) + gR c) q 0 =
      (ΔA (scalar u.val.val) + ΔA (c • cR)) q 0 := by
    filter_upwards [hLA,hGR c] with q hq hr
    rw [hAdd]
    change readY (L₀ (loX x)) q 0 + readY (gR c) q 0 =
      ΔA (scalar u.val.val) q 0 + ΔA (c • cR) q 0
    rw [hq,hr]
  change (fun q : P => (Ghigh d).val.ofLp 0 q) =ᵐ[μ] _
  rw [hZ]
  exact low_phys_read _ _ hLow

run_cmd recordBoundary "SOURCE_EOF"

#print axioms the_original_higher_extended_action_has_the_same_low_operator_and_physical_core_value

end KnotHolonomy.ProofExecution20261113.OriginalASDHigherExtendedScalarActionHasTheSameLiteralLowOperator
