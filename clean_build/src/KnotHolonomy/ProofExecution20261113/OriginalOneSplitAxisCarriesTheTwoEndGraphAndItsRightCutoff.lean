import KnotHolonomy.ProofExecution20261113.OriginalTheVerySameSmoothAxisIsParallelAndOfConstantLengthEverywhere
import KnotHolonomy.ProofExecution20261113.OriginalCompatibleSplitHasItsActualReferenceDerivative
import KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
import KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradient
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
import KnotHolonomy.ProofExecution20261113.OriginalActualCartanCurlReadsTheClosedSecondRow
import KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDPhysicalSmallGaugeAndCoulombSlice OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open CovariantSobolev
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open private actual_two_end_graph_of_the_same_physical_rows from
  KnotHolonomy.ProofExecution20261113.OriginalBothHighGaugeActionsHaveTheirPhysicalArrows
open private profile_smoothOn_cover from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
open private axis_first_zero from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradient
open OriginalTheVerySameSmoothAxisIsParallelAndOfConstantLengthEverywhere
open OriginalASDRegularSourcePRO002RealizationFirstOrderBounds
open private axisSquare from
  KnotHolonomy.ProofExecution20261113.OriginalSplitCircleActsOnItsActualWeightedChart

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSplitAxisCarriesTheTwoEndGraphAndItsRightCutoff

universe u

private theorem same_axis :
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  ∀ (Line : ASDSectors.LineSector.{u} disk G (fun _ => -(0 : ℤ)))
    (e : ASDSectors.SplitBundleIso G Line.toFramedLine E),
  let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
    e.val q (((e.val q).symm w).1, 0);
  (∀ q : S.normalReduction.neighborhood, ∀ w : E.AmbientFiber q.val,
    pr q.val w = S.normalReduction.projection q w) →
  ∀ (β : Tensor 1) (j : Tensor 0) (hj : SmoothTensor ad j),
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (j q 0) w =
      Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    (∀ᵐ q ∂μ, ∀ v : Tan q, Dref.val (fun p => j p 0) q v = 0) →
    (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    ∀ (c₀ : Core 0 (S.order-1)), c₀.val.val = (fun q : P => S.weight q • j q) →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j ∧
    (∀ q : P, ‖j q 0‖ = 1) ∧ (∀ q, Module.finrank ℂ (E.Fiber q) = 2) ∧
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) ∧
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) ∧
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom Core Tensor First
    hReg Line e pr hN β j hj hAct hpar hu hβ c₀ hc₀
  obtain ⟨_,_,_,_,hrank,_⟩ :=
    OriginalCompatibleSplitHasItsActualReferenceDerivative.the_same_original_compatible_split_has_its_actual_reference_derivative
      S Line.toFramedLine e hN
  obtain ⟨hpar',hu'⟩ := the_very_same_smooth_axis_is_parallel_and_of_constant_length_everywhere
    S hGeom j 1 hj hpar hu
  have hInv := (same_regular_weight_and_reciprocal_are_original_orbifold_scalars
    S (fun _ => True) hReg).2
  have hpos := (OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
    S hGeom (fun _ => True) hReg).2.2.1
  have horb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j := by
    have h := original_orbifold_scalar_mul_tensor E S.atlas _ hInv 0 c₀.val.val c₀.property
    have he : (fun q : P => (S.weight q)⁻¹ • c₀.val.val q) = j := by
      funext q
      rw [hc₀]
      exact inv_smul_smul₀ (hpos q).1.ne' (j q)
    rw [he] at h
    exact h
  have hCom (q : P) (v : Tan q) (s : E.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) := by
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
    let L := originalAdjointCommutatorLinear (E.Fiber q) (j q 0)
    obtain ⟨r,hr⟩ := hβ q ![v]
    have hJJ : L (j q 0) = 0 := by
      apply Subtype.ext
      change (op (j q 0)).comp (op (j q 0)) - (op (j q 0)).comp (op (j q 0)) = 0
      exact sub_self _
    have h : Dref.val (fun p => j p 0) q v = L (β q ![v]) := by
      rw [hpar',hr,map_smul,hJJ,smul_zero]
    exact congrArg (fun t => op t s) h
  refine ⟨horb,hu',fun q => (hrank q).1,?_,hCom,axis_first_zero S hGeom j hj β hβ hCom⟩
  intro q
  refine axisSquare (fun s : E.Fiber q => show E.Fiber q from pr q.val s) ?_
    (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)) (hAct q)
  intro s
  simp only [pr,ContinuousLinearEquiv.symm_apply_apply]

theorem same_arrow_and_right_cutoff :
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  Measured S → IsClosed (relation S) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let s := S.order;
  let Ah := X 1 s;
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, WPhys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = jet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, WPhys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      WPhys 0 (s+1) z.1 (x - z.2 • cR) → WPhys 1 s a y →
      ∃ b : Tensor 1, WPhys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
  (ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR ∧
    (∀ q : P, ‖cR q 0‖ ≤ 1) ∧ Measurable (χ true) ∧
    (∀ q : P, 0 ≤ χ true q ∧ χ true q ≤ 1)) ∧
    ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
      (∀ (a : Ah) (t : Tensor 1), WPhys 1 s a t → read (incl a) (β+t)) ∧
      ∀ (a : Ah) (z : X 0 (s+1) × ℝ), S.Equivalent (incl a) (incl (
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))));
        (NormedSpace.exp (H z) (a,1)).1)) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys
    hM hClosed hRegular s Ah β DA j hj hOrb hj0 aH haH
    endMap height domain R χ cR hcR dA bracket H hGrad hBracket hH read
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  have hX : ∀ p n, (X p n : Set (ASDDomains.JetSpace μ p n)) = ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S
  refine ⟨?_,actual_two_end_graph_of_the_same_physical_rows S hGeom hM hClosed
    hRegular X hX β DA j hj hOrb hj0 aH haH hcR dA bracket H hGrad hBracket hH⟩
  let cyl := UnitS3 × Completion.PositiveTime
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure S hGeom) ?_
  intro U hEndsU
  refine Exists.elim hEndsU ?_
  intro readTime hEndsTime
  refine Exists.elim hEndsTime ?_
  intro p₀ hEnds
  have hUR : U = R := funext hEnds.1
  rw [hUR] at hEnds
  have hd := hEnds.2.1
  have ho := hEnds.2.2.1
  have hreg := hEnds.2.2.2.1
  have ht := hEnds.2.2.2.2.1
  have hr := hEnds.2.2.2.2.2.2.1
  refine Exists.elim (
    KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column S hGeom R readTime ho hd hreg hr) ?_
  intro Λ hCutAll
  have hΛ := hCutAll.2.1
  have hcut := hCutAll.2.2.1
  have hχ (e : Bool) : χ e = fun p => Λ e 2 p.val := by
    funext p
    by_cases h : p ∈ R e
    · obtain ⟨z,hz,ha,rfl⟩ := (hreg e p).1 h
      have ez := (ht e _).symm.trans (hr e z hz ha)
      simp only [χ,ite_eq_left h]
      rw [show height (ASDGeometry.endPoint G e z hz).val = z.2.val from ez]
      exact ((hΛ e 2 (by norm_num)).2.1 z).symm
    · simp only [χ, ite_eq_right h]
      exact (image_eq_zero_of_notMem_tsupport (fun ht' => h ((hcut e 2 (by norm_num)).2.1 ht'))).symm
  have hReg :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun _ => True) hRegular
  let e := true
  let w := Λ e 2
  let ψ : ℝ → ℝ := fun t => Real.smoothTransition (t - 2)
  have hdψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hwr : ∀ z : cyl, w (endMap e z) = ψ z.2.val := (hΛ e 2 (by norm_num)).2.1
  have hsw : tsupport w ⊆ endMap e '' domain := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := (hΛ e 2 (by norm_num)).2.2 hx
    exact ⟨z,lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hz,hx'⟩
  have hLift : ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let U := ASDGeometry.uniformizingSource G ν C
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C
      ContDiffOn ℝ ∞ lift U ∧
        ∀ k : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν k) lift U := by
    intro s C U lift
    let F := ASDGeometry.uniformizingMap G ν C
    let O := U ∩ F ⁻¹' (endMap e '' domain)
    let time := actualCompletedHeight disk ∘ F
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hF : ContinuousOn F U :=
      C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    obtain ⟨_,_,_,_,_,_,he⟩ := hReg.2.2.2 s
    have ho : IsOpen O := (he e).1
    have ht : ContDiffOn ℝ ∞ time O := (he e).2.1
    constructor
    · apply profile_smoothOn_cover hU hF ho ht hdψ
      · intro x hx
        obtain ⟨p,_,hp⟩ := hx.2
        change w (F x) = ψ (actualCompletedHeight disk (F x))
        rw [← hp,hwr,actualCompletedHeight_openEnd]
      · exact fun _ hx hw' => ⟨hx,hsw hw'⟩
    · intro k x hx
      exact congrArg w ((S.atlas.charts s).deck_base k x hx)
  have hscalar : ASDDomains.OrbifoldScalar E S.atlas (χ true) := by
    intro r
    exact ⟨w ∘ ASDGeometry.uniformizingMap G ν (S.atlas.charts r).chart,(hLift r).1,
      (fun z => (congrFun (hχ true) (ASDAdjoint.coverPoint ν (S.atlas.charts r).chart z)).symm),
      (hLift r).2⟩
  have hco : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR :=
    original_orbifold_scalar_mul_tensor E S.atlas _ hscalar 0 _ hOrb
  have hnorm (q : P) : ‖cR q 0‖ ≤ 1 := by
    change ‖χ true q • j q 0‖ ≤ 1
    rw [norm_smul,hj0,mul_one,Real.norm_eq_abs]
    unfold χ
    split
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp
  refine ⟨hco,hnorm,?_,?_⟩
  · have ht := (actualCompletedHeight_continuous disk).comp
      (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient disk))
    have hc : Continuous (fun q : P => Real.smoothTransition (height q.val - 2)) :=
      Real.smoothTransition.continuous.comp (ht.sub continuous_const)
    exact Measurable.ite (ho true).measurableSet hc.measurable measurable_const
  intro q
  unfold χ
  split
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact ⟨le_rfl,zero_le_one⟩

private theorem checkedExpected :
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
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  Measured S → IsClosed (relation S) →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let s := S.order;
  let Ah := X 1 s;
  ∀ (β : Tensor 1) (DA : ASDAdjoint.NativeAdjointConnection E J
      (ASDAdjoint.addToConnection E Aref β))
    (j : Tensor 0), SmoothTensor ad j → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ p : P, ‖j p 0‖ = 1) → ∀ aH : Ah, WPhys 1 s aH β →
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let height := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk;
  let domain := {z : UnitS3 × Completion.PositiveTime | 1 < z.2.val};
  let R := fun e : Bool => (Subtype.val : P → Completion.Ambient disk) ⁻¹' (endMap e '' domain);
  let χ := fun (e : Bool) (q : P) => @ite ℝ (q ∈ R e) (Classical.propDecidable _)
    (Real.smoothTransition (height q.val - 2)) 0;
  let cR : Tensor 0 := fun q => χ true q • j q;
  ∀ (_hcR : SmoothTensor ad cR)
    (dA : (X 0 (s+1) × ℝ) →L[ℝ] Ah)
    (bracket : (X 0 (s+1) × ℝ) →L[ℝ] Ah →L[ℝ] Ah)
    (H : (X 0 (s+1) × ℝ) →L[ℝ] ((Ah × ℝ) →L[ℝ] (Ah × ℝ))),
    (∀ (u : Core 0 (s+1)) (x : X 0 (s+1)), x.val = jet 0 (s+1) u →
      ∀ c : ℝ, let v := (fun p => S.weight p • u.val.val p) + c • cR;
        ∀ hv : SmoothTensor ad v, WPhys 1 s (dA (x,c))
          (fun q => AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv q)) →
    (∀ (z : X 0 (s+1) × ℝ) (a : Ah) (x : Tensor 0) (y : Tensor 1),
      WPhys 0 (s+1) z.1 (x - z.2 • cR) → WPhys 1 s a y →
      ∃ b : Tensor 1, WPhys 1 s (bracket z a) b ∧
        ∀ (q : P) (v : Tan q), b q ![v] =
          originalAdjointCommutator (E.Fiber q) (x q 0) (y q ![v])) →
    (∀ z p, H z p = (bracket z p.1 - p.2 • dA z, 0)) →
    let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1);
  (ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR ∧
    (∀ q : P, ‖cR q 0‖ ≤ 1) ∧ Measurable (χ true) ∧
    (∀ q : P, 0 ≤ χ true q ∧ χ true q ≤ 1)) ∧
    ∃ incl : Ah → S.Configuration, Continuous incl ∧ Function.Injective incl ∧ read (incl 0) β ∧
      (∀ (a : Ah) (t : Tensor 1), WPhys 1 s a t → read (incl a) (β+t)) ∧
      ∀ (a : Ah) (z : X 0 (s+1) × ℝ), S.Equivalent (incl a) (incl (
        letI : IsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ)) :=
          @NonUnitalSeminormedRing.toIsTopologicalRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
            (@SeminormedRing.toNonUnitalSeminormedRing ((Ah × ℝ) →L[ℝ] (Ah × ℝ))
              (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := (Ah × ℝ))));
        (NormedSpace.exp (H z) (a,1)).1)) := same_arrow_and_right_cutoff.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneSplitAxisCarriesTheTwoEndGraphAndItsRightCutoff
