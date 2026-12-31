import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
import KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalTheActualSecondSlotKeepsTheRepairedSliceAndEveryFiniteDirection
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 156000
set_option synthInstance.maxHeartbeats 5900000
set_option synthInstance.maxSize 7800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 940000000
set_option linter.style.haveILetI false
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Pointwise ENNReal NNReal InnerProductSpace Bundle Classical
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalASDRegularSourcePRO002RealizationDifferentialRows (NativePointRows)
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules (originalNativeSobolevSubmodule)

open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (weakArrow)
open private frameSet_open from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private curvatureAt curvatureAt_action native_two_form_covariance_from_chart_rows
  adjointEvaluation same_hodge_evaluation from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
open private read_graph from
  KnotHolonomy.ProofExecution20261113.OriginalAffineGraphActionFromOneFreeGerm
open private originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedArrowSuppliesThePhysicalTargetGraph

universe u v

section
open CovariantSobolev ContinuousLinearMap

private abbrev FrameOperator := SU2Model →L[ℝ] SU2Model

/-- Fix the actual arrow before selecting the ordinary approximants.
Take both approximants as the input of the local row theorem and use
uniqueness only on the final two native curvatures. -/
private theorem the_specified_weak_arrow_transports_both_of_its_actual_curvature_rows :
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
  let _ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let H := S.endGeometry;
  let m := S.order;
  let TForm := ASDClosedGraph.TwoForm E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let inter := ASDWeightedGauge.Intertwines E H S.atlas g μ m J S.reference Dref S.nativeEnd (fun _ => 1);
  let gm := ASDWeightedGauge.gaugeMap E H S.atlas g μ Aref S.nativeEnd m;
  let represents := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref m;
  let conj := fun (u : S.Gauge) (Fa Fb : TForm) (q : P) =>
    ∀ (v w : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Fb q ![v,w]) ((gm u).map q s) =
        (gm u).map q (ASDAdjoint.AdjointFiber.toEnd _ (Fa q ![v,w]) s);
  ∀ (x y : S.Configuration) (u : S.Gauge), inter u x y →
    ∀ (Fa Fb : TForm), represents x Fa → represents y Fb →
      ∀ᵐ q ∂μ, conj u Fa Fb q ∧
        conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad hGeom H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro m TForm Tan inter gm represents conj x y u hInter Fa Fb hFa hFb
  obtain ⟨T,hm,hT,hRows⟩ :=
    OriginalASDLiteralWeakIntertwiningGivesItsOrdinaryCartanRows.the_same_original_weak_intertwining_supplies_its_actual_ordinary_cartan_rows
      S hGeom x y u hInter
  obtain ⟨A,dA,hA,hdA,hApproxA⟩ :=
    OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations.the_same_original_weak_first_jets_have_their_ordinary_frame_approximation
      S hGeom x u T hm hT
  obtain ⟨B,dB,hB,hdB,hApproxB⟩ :=
    OriginalASDActualWeakFirstJetsHaveOrdinaryFrameApproximations.the_same_original_weak_first_jets_have_their_ordinary_frame_approximation
      S hGeom y u T hm hT
  obtain ⟨R,hR,_,_⟩ :=
    OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction.the_same_original_reference_curvature_and_affine_connection_have_their_literal_cartan_action S
  let C (Q : ASDAdjoint.CovariantTensor E 1) (dQ : ASDAdjoint.CovariantTensor E 2) : TForm :=
    fun p => by
      letI : NormedAddCommGroup (TangentSpace (𝓡 4) p) :=
        inferInstanceAs (NormedAddCommGroup (Model 4))
      letI : NormedSpace ℝ (TangentSpace (𝓡 4) p) :=
        inferInstanceAs (NormedSpace ℝ (Model 4))
      exact curvatureAt (Q p) (dQ p) (R p)
  have hCurv (Q : ASDAdjoint.CovariantTensor E 1) (dQ : ASDAdjoint.CovariantTensor E 2) :
      ASDClosedGraph.WeakCurvatureIdentity E μ Q dQ R (C Q dQ) := by
    refine Eventually.of_forall (fun p v w s => ?_)
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedSpace ℝ (Model 4))
    exact curvatureAt_action (Q p) (dQ p) (R p) v w s
  let FA := C A dA
  let FB := C B dB
  have hFA : represents x FA := ⟨A,dA,R,hA,hdA,hR,hCurv A dA⟩
  have hFB : represents y FB := ⟨B,dB,R,hB,hdB,hR,hCurv B dB⟩
  have hConj : ∀ᵐ q ∂μ, conj u FA FB q := by
    apply native_two_form_covariance_from_chart_rows S hGeom (gm u) FA FB
    intro c i j e O
    let q := e.symm
    letI := E.bundle.normedFiber
    letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber
    letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology
    letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle
    letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    let L := FrameOperator
    let Δ (k : Fin 4) (f : Model 4 → L) (z : Model 4) :=
      fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ k)
    let W := fun x : P =>
      KnotHolonomy.ProofExecution20261113.HermitianLocalUnitaryFrame.localUnitaryFrame E c.val x.val
    let X := chartFrame (n := 4) c
    let read (z : Model 4) (B : E.Fiber (q z) →L[ℂ] E.Fiber (q z)) : L :=
      ((W (q z)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp
        ((B.restrictScalars ℝ).comp
          ((W (q z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ))
    let r (i : Fin 4) (z : Model 4) : L :=
      (LinearMap.toContinuousLinearMap
        ((((EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.constr ℂ))
          (fun j => W (q z) (Aref
            (fun y : P => (W y).symm (EuclideanSpace.basisFun (Fin 2) ℂ j))
            (q z) (X z i))))).restrictScalars ℝ
    let a (Q : ASDAdjoint.CovariantTensor E 1) (j : Fin 4) (z : Model 4) :=
      read z (ASDAdjoint.AdjointFiber.toEnd _ (Q (q z) ![X z j]))
    let d (dQ : ASDAdjoint.CovariantTensor E 2) (i j : Fin 4) (z : Model 4) :=
      read z (ASDAdjoint.AdjointFiber.toEnd _ (dQ (q z) ![X z i,X z j]))
    let b Q (i j : Fin 4) (z : Model 4) :=
      ∑ k : Fin 4, CovariantSobolev.christoffel g c z k i j • a Q k z
    let connection Q (j : Fin 4) (z : Model 4) := r j z + a Q j z
    let first Q dQ (i j : Fin 4) (z : Model 4) :=
      Δ i (r j) z + d dQ i j z + b Q i j z - (r i z * a Q j z - a Q j z * r i z)
    let U (z : Model 4) := read z (u.val.1.map (q z)).toContinuousLinearMap
    let D (i : Fin 4) (z : Model 4) :=
      read z (ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ (q z) ![X z i]))
    let du (i : Fin 4) (z : Model 4) := D i z - (r i z * U z - U z * r i z)
    let row (F : TForm) (i j : Fin 4) (z : Model 4) :=
      read z (ASDAdjoint.AdjointFiber.toEnd _ (F (q z) ![X z i,X z j]))
    let curl Q dQ (i j : Fin 4) (z : Model 4) :=
      first Q dQ i j z - first Q dQ j i z
        + connection Q i z * connection Q j z - connection Q j z * connection Q i z

    have hOpen : IsOpen O :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) c).isOpen_inter_preimage
        (isOpen_extChartAt_target c)
        (((frameSet_open E c).inter
          (trivializationAt ad (ASDAdjoint.Fiber E) c).open_baseSet).inter
          (trivializationAt ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E) c).open_baseSet)
    obtain ⟨hInterRow,hCurl,hNative⟩ := hRows A B dA dB R FA FB hA hB hdA hdB hR
      (hCurv A dA) (hCurv B dB) c
    have hCartan :=
      OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure.the_same_ordinary_weak_cartan_rows_transform_under_the_fixed_gauge
        O hOpen (connection A) (connection B) U (first A dA) (first B dB) du
        (hApproxA c).1 (hApproxB c).1 (hApproxA c).2 hInterRow
    filter_upwards [hCartan i j,hCurl i j,hNative i j] with z hzCartan hzCurl hzNative hzO
    have hcov : curl B dB i j z * U z = U z * curl A dA i j z := hzCartan hzO
    have ha : curl A dA i j z = row FA i j z := (hzCurl hzO).1
    have hb : curl B dB i j z = row FB i j z := (hzCurl hzO).2
    have hRowCov : row FB i j z * U z = U z * row FA i j z :=
      (congrArg (fun Q : L => Q * U z) hb.symm).trans
        (hcov.trans (congrArg (fun Q : L => U z * Q) ha))
    exact hzNative hzO hRowCov
  have hSame (x : S.Configuration) (F F' : TForm) (hF : represents x F) (hF' : represents x F') :
      ∀ᵐ q ∂μ, F q = F' q := by
    obtain ⟨T,dT,R₁,hT,hdT,hR₁,hC⟩ := hF
    obtain ⟨T',dT',R₂,hT',hdT',hR₂,hC'⟩ := hF'
    have h := OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hGeom x T T' dT dT' F F' R₁ R₂ hT hT' hdT hdT' hR₁ hR₂ hC hC'
    exact h.mono fun _ hz => hz.2.2
  have hHodge (Fa Fb : TForm) (q : P) (h : conj u Fa Fb q) :
      conj u (ASDClosedGraph.selfDualPart E g Fa) (ASDClosedGraph.selfDualPart E g Fb) q := by
    intro v w s
    let U := (gm u).map q
    let L : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q := adjointEvaluation (U s)
    let M : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
      (U.toContinuousLinearMap.restrictScalars ℝ) ∘L adjointEvaluation s
    exact same_hodge_evaluation g q (Fa q) (Fb q) L M (fun v w => h v w s) v w
  filter_upwards [hConj, hSame x Fa FA hFa hFA, hSame y Fb FB hFb hFB] with q hq ha hb
  have hc : conj u Fa Fb q := by
    intro v w s
    rw [ha, hb]
    exact hq v w s
  exact ⟨hc, hHodge Fa Fb q hc⟩

end

/-- The values of this graph are full elements of the actual high target.
No multiplier is asserted on all high two-forms. -/
theorem the_measured_projection_and_the_given_weak_arrow_give_the_actual_high_target_graph :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let TF := ASDClosedGraph.TwoForm E
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    S.GeometryConditions → (∀ q : P, 0 < φ q) →
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (fun q => (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (incl : X → S.Configuration)
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
    Function.Injective Aall →
    (∀ y : Y, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
      WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    ∀ (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
      (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y),
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val, 0)) →
    (∀ x, q (B x x) = 0) →
    let raw := fun x : X => T x + (1/2:ℝ) • B x x
    (∀ x : X, ∀ᵐ p ∂μ, (Φ (incl x)).val 0 p =
        φ p • ((WithLp.ofLp (raw x).val).2 0 p)) →
    let L := T - σ.comp (q.comp T)
    let f := fun x : X => L x + (1/2:ℝ) • B x x
    ∃ R : S.Gauge → Submodule ℝ (Y × Y), (∀ u y, (0,y) ∈ R u → y = 0) ∧
      ∀ u x y, weakArrow S u (incl x) (incl y) → (f x, f y) ∈ R u := by
  intro K disk ν omega S G P E J g μ D A φ m
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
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
  intro ad basis TF Low hG hφ Φ hΦ X _ _ incl Y targetFrame Aall hi hrow V T B q σ hq hσ hB raw hraw L f

  classical
  let proj₂ : Y →L[ℝ] ASDDomains.JetSpace μ 2 (m-1) :=
    (WithLp.sndL 2 ℝ _ _).comp Y.subtypeL
  have split (v : V) : q (σ v) = v := by
    apply Subtype.ext
    rw [hq,hσ]
  have hproj₂ (v : V) : proj₂ (σ v) = 0 := by
    change (WithLp.ofLp (σ v).val).2 = 0
    rw [hσ]
  have hf (x : X) : f x = raw x - σ (q (T x)) := by
    change T x - σ (q (T x)) + _ = T x + _ - _
    abel
  have hfirst (x : X) : (WithLp.ofLp (f x).val).1 = 0 := by
    rw [← hq, hf, map_sub, split]
    have hq' : q (raw x) = q (T x) := by
      unfold raw
      rw [map_add, map_smul, hB, smul_zero, add_zero]
    rw [hq', sub_self]
    rfl
  have hsecond (x : X) : (WithLp.ofLp (f x).val).2 = (WithLp.ofLp (raw x).val).2 := by
    change proj₂ (f x) = proj₂ (raw x)
    rw [hf, map_sub, hproj₂, sub_zero]
  let read := fun (y : Y) (p : P) => φ p • targetFrame p (Aall y p)
  have hr₀ : ∀ᵐ p ∂μ, read 0 p = 0 := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 12)) 2 μ] with p hp
    unfold read
    rw [map_zero, hp]
    simp
  have hra (y z : Y) : ∀ᵐ p ∂μ, read (y+z) p = read y p + read z p := by
    filter_upwards [Lp.coeFn_add (Aall y) (Aall z)] with p hp
    unfold read
    rw [map_add, hp]
    simp only [Pi.add_apply, map_add, smul_add]
  have hrs (c : ℝ) (y : Y) : ∀ᵐ p ∂μ, read (c • y) p = c • read y p := by
    filter_upwards [Lp.coeFn_smul c (Aall y)] with p hp
    unfold read
    rw [map_smul, hp]
    simp only [Pi.smul_apply, map_smul]
    exact smul_comm _ _ _
  have hr₁ (y : Y) (h : ∀ᵐ p ∂μ, read y p = 0) : y = 0 := by
    apply hi
    rw [map_zero]
    apply Lp.ext
    filter_upwards [h, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 12)) 2 μ] with p hp h0
    change φ p • targetFrame p (Aall y p) = 0 at hp
    have ht : targetFrame p (Aall y p) = 0 :=
      (smul_eq_zero.mp hp).resolve_left (hφ p).ne'
    exact ((targetFrame p).injective (ht.trans (map_zero (targetFrame p)).symm)).trans h0.symm
  let Tan := TangentSpace (𝓡 4) (M := P)
  let Z := fun p : P => Tan p [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E p
  let rs := fun (p : P) (W : Z p) => CFCMetricReadout.originalTensorReadout
    (V := ASDAdjoint.Fiber E) (p := 2) ad g p basis W.toContinuousMultilinearMap
  let r : ∀ p : P, Z p →ₗ[ℝ] NativePointRows := fun p =>
    { toFun := fun W => WithLp.toLp 2 (0,rs p W)
      map_add' := by
        intro x y
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change 0 = (0 : CovariantSobolev.JetValue
            (n := 4) (r := ASDDomains.coefficientDimension) 0 0) + 0
          rw [add_zero]
        · exact map_add (CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber E) (p := 2) ad g p basis)
            x.toContinuousMultilinearMap y.toContinuousMultilinearMap
      map_smul' := by
        intro c x
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · change 0 = c • (0 : CovariantSobolev.JetValue
            (n := 4) (r := ASDDomains.coefficientDimension) 0 0)
          rw [smul_zero]
        · exact map_smul (CFCMetricReadout.originalTensorReadout
            (V := ASDAdjoint.Fiber E) (p := 2) ad g p basis)
            c x.toContinuousMultilinearMap }
  have hir (p : P) : Function.Injective (r p) := by
    intro W U h
    have he : rs p W = rs p U := congrArg (fun z : NativePointRows => (WithLp.ofLp z).2) h
    have he' : W.toContinuousMultilinearMap = U.toContinuousMultilinearMap :=
      (originalTensorReadout_bijective E J g p 2).1 he
    apply ContinuousAlternatingMap.ext
    intro b
    exact DFunLike.congr_fun he' b
  let plus := ASDClosedGraph.selfDualPart E g
  have rep (x : X) : ∃ F : TF, sameNativeWeakCurvature S (incl x) F ∧
      ∀ᵐ p ∂μ, r p (plus F p) = read (f x) p := by
    obtain ⟨F,hF,hphys⟩ := hΦ (incl x)
    let W := fun p => (plus F p).toContinuousMultilinearMap
    let J₀ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    have h₀ : (WithLp.ofLp (f x).val).1 0 = (0 : Lp J₀ 2 μ) :=
      congrArg (fun z : ASDDomains.JetSpace μ 0 (m-1) => z 0) (hfirst x)
    have h₀' : ⇑((WithLp.ofLp (f x).val).1 0) =ᵐ[μ] fun _ => (0 : J₀) := by
      rw [h₀]
      exact Lp.coeFn_zero J₀ 2 μ
    refine ⟨F,hF,?_⟩
    filter_upwards [h₀',hrow (f x),hraw x,hphys] with p hp ht hl hw
    have he : rs p (plus F p) = φ p • ((WithLp.ofLp (f x).val).2 0 p) := by
      rw [hsecond]
      have hw' : CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) W p =
          (Φ (incl x)).val 0 p := by
        change CovariantWeakSobolev.weightedTensor ad g basis (fun _ => 1) W p =
          (1 : ℝ) • ((Φ (incl x)).val 0 p) at hw
        exact hw.trans (one_smul ℝ _)
      exact (unweighted_tensor_readout basis g W p).symm.trans (hw'.trans hl)
    unfold read
    rw [ht,hp]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change 0 = φ p • (0 : J₀)
      rw [smul_zero]
    · exact he
  let U := fun (u : S.Gauge) (p : P) =>
    (u.val.1.map p).toContinuousLinearMap.restrictScalars ℝ
  let rel := fun (u : S.Gauge) (p : P) (t : Z p × Z p) =>
    ∀ (i j : Tan p) (s : E.Fiber p),
      adjointEvaluation (U u p s) (t.2 ![i,j]) =
        U u p (adjointEvaluation s (t.1 ![i,j]))
  let H : S.Gauge → ∀ p : P, Submodule ℝ (Z p × Z p) := fun u p =>
    { carrier := {t | rel u p t}
      zero_mem' := by
        intro i j s
        change adjointEvaluation (U u p s) 0 = U u p (adjointEvaluation s 0)
        rw [map_zero, map_zero, map_zero]

      add_mem' := by
        intro a b ha hb i j s
        change adjointEvaluation (U u p s) (a.2 ![i,j] + b.2 ![i,j]) =
          U u p (adjointEvaluation s (a.1 ![i,j] + b.1 ![i,j]))
        rw [map_add, map_add, map_add]
        exact congrArg₂ (· + ·) (ha i j s) (hb i j s)
      smul_mem' := by
        intro c a ha i j s
        change adjointEvaluation (U u p s) (c • a.2 ![i,j]) =
          U u p (adjointEvaluation s (c • a.1 ![i,j]))
        rw [map_smul, map_smul, map_smul]
        exact congrArg (c • ·) (ha i j s) }
  have hz (u : S.Gauge) (p : P) (b : Z p) (hb : (0,b) ∈ H u p) : b = 0 := by
    change rel u p (0,b) at hb
    apply ContinuousAlternatingMap.ext
    intro v
    have ev : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
    change b v = 0
    rw [ev]
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (b ![v 0,v 1]) = (0 : E.Fiber p →L[ℂ] E.Fiber p)
    apply ContinuousLinearMap.ext
    intro t
    obtain ⟨s,rfl⟩ := (u.val.1.map p).surjective t
    change adjointEvaluation (U u p s) (b ![v 0,v 1]) = 0
    refine (hb (v 0) (v 1) s).trans ?_
    change U u p (adjointEvaluation s 0) = 0
    rw [map_zero, map_zero]
  have one (u : S.Gauge) : ∃ R : Submodule ℝ (Y × Y), (∀ y, (0,y) ∈ R → y = 0) ∧
      ∀ x y, weakArrow S u (incl x) (incl y) → (f x,f y) ∈ R := by
    obtain ⟨R,hR,hval⟩ := read_graph μ Z r hir read hr₀ hra hrs hr₁ (H u) (hz u)
    refine ⟨R,hR,?_⟩
    intro x y hxy
    obtain ⟨F,hF,hFx⟩ := rep x
    obtain ⟨G',hG',hGy⟩ := rep y
    have hcov := the_specified_weak_arrow_transports_both_of_its_actual_curvature_rows
      S hG (incl x) (incl y) u hxy F G' hF hG'
    apply (hval _ _).mpr
    filter_upwards [hcov,hFx,hGy] with p hp hpx hpy
    exact ⟨plus F p,plus G' p,hp.2,hpx,hpy⟩
  choose R hz' hw using one
  exact ⟨R,hz',hw⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let D := S.nativeAdjoint
    let A := S.reference
    let φ := S.weight
    let m := S.order
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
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
    let _ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let TF := ASDClosedGraph.TwoForm E
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    S.GeometryConditions → (∀ q : P, 0 < φ q) →
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (fun q => (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap)) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (incl : X → S.Configuration)
      (Y : Submodule ℝ (ASDLinearization.TargetSpace μ m))
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows)
      (Aall : Y →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ),
    Function.Injective Aall →
    (∀ y : Y, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
      WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
    let V := originalNativeSobolevSubmodule S 0 (m-1)
    ∀ (T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
      (q : Y →L[ℝ] V) (σ : V →L[ℝ] Y),
    (∀ y : Y, (q y).val = (WithLp.ofLp y.val).1) →
    (∀ v : V, (σ v).val = WithLp.toLp 2 (v.val, 0)) →
    (∀ x, q (B x x) = 0) →
    let raw := fun x : X => T x + (1/2:ℝ) • B x x
    (∀ x : X, ∀ᵐ p ∂μ, (Φ (incl x)).val 0 p =
        φ p • ((WithLp.ofLp (raw x).val).2 0 p)) →
    let L := T - σ.comp (q.comp T)
    let f := fun x : X => L x + (1/2:ℝ) • B x x
    ∃ R : S.Gauge → Submodule ℝ (Y × Y), (∀ u y, (0,y) ∈ R u → y = 0) ∧
      ∀ u x y, weakArrow S u (incl x) (incl y) → (f x, f y) ∈ R u := the_measured_projection_and_the_given_weak_arrow_give_the_actual_high_target_graph.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedArrowSuppliesThePhysicalTargetGraph
