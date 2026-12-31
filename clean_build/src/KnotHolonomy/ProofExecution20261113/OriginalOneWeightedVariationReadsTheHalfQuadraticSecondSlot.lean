import Mathlib.Tactic.Module
import KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredAffineCoreGraphUsesItsPublishedProjection
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers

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
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured)
open OriginalASDSelectedSourceUsesItsActualFrames (ActualSourceFrameReads)

open private native_adjoint_weak_coefficients_continuous weak_add from
  KnotHolonomy.ProofExecution20261113.OriginalASDAdjointWeakJetsCutToTheirActualCompactSupports
open private actual_smooth_step_is_weak unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

open private weak_curvatures_agree from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmoothRealizationOfAnActualSolutionHasPointwiseAntiSelfDualCurvature
open private actual_hodge_at_add actual_hodge_at_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers

namespace KnotHolonomy.ProofExecution20261113.OriginalOneWeightedVariationReadsTheHalfQuadraticSecondSlot

universe u

/-- All coefficients are real, also for the actual real restriction
of the complex endomorphism. The two commutators in W are ordered. -/
private theorem specific_mixed_identity.{ul, uv}
    {L : Type ul} {V : Type uv} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (op : L →L[ℝ] V →L[ℝ] V) (s : V) (r : ℝ)
    (R A F W p q x y d₁ d₂ v₁ v₂ u w : L)
    (ha : op A s = op R s + op (d₁ - d₂) s +
      op p (op q s) - op q (op p s))
    (he : op F s =
      (op v₁ s + op p (op (r • y) s) - op (r • y) (op p s)) -
      (op v₂ s + op q (op (r • x) s) - op (r • x) (op q s)))
    (hw : W = r • (u - w))
    (hu : op u s = op x (op y s) - op y (op x s))
    (hv : op w s = op y (op x s) - op x (op y s)) :
    op (A + F + (r / 2) • W) s =
      op R s + op ((d₁ + v₁) - (d₂ + v₂)) s +
        op (p + r • x) (op (q + r • y) s) -
        op (q + r • y) (op (p + r • x) s) := by
  rw [hw]
  simp only [map_add, map_sub, map_smul, _root_.add_apply,
    _root_.sub_apply, _root_.smul_apply] at ha he ⊢
  rw [ha, he, hu, hv]
  (module)

/-- This step makes no smoothness or orbifold extension assumption on
the background beta. Only the variation occurring on CoreGraph is smooth. -/
private theorem one_smooth_weighted_variation_updates_the_same_original_weak_curvature :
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
    let ad := ASDAdjoint.AdjointModel
    let _basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ A D m (fun _ => 1) →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (x : S.Configuration) (b : T 1) (F W : TF),
    let v : T 1 := fun q => φ q • b q
    phys x (β + v) → CovariantSobolev.SmoothTensor ad v →
    ASDLinearization.ExteriorDerivativeRepresents E J g μ A D β v F →
    (∀ᵐ q ∂μ,
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ X Y, ∃ h k : ASDAdjoint.Fiber E q,
        isC (b q ![X]) (b q ![Y]) h ∧
        isC (b q ![Y]) (b q ![X]) k ∧
        W q ![X,Y] = φ q • (h - k)) →
    ∃ H : TF, (∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g H q = 0) ∧
      sameNativeWeakCurvature S x (fun q => H q + F q + (φ q / 2) • W q) := by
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
  intro ad basis T TF phys
    hPDE a β hβ x b F W v hx hv he hw
  obtain ⟨α, dα, R, H, hα, hdα, hR, hH, hplus⟩ :=
    (hPDE a.val).mp a.property
  have hsame : ∀ᵐ q ∂μ, α q = β q := by
    filter_upwards [hα, hβ] with q h₁ h₂
    have hr : CFCMetricReadout.originalTensorReadout ad g q basis (α q) =
        CFCMetricReadout.originalTensorReadout ad g q basis (β q) :=
      (unweighted_tensor_readout basis g α q).symm.trans
        ((h₁.trans h₂.symm).trans (unweighted_tensor_readout basis g β q))
    exact (pointTensor_readout E J g q 1 (α q)).symm.trans
      ((congrArg (pointTensorOfReadout E J g q 1) hr).trans
        (pointTensor_readout E J g q 1 (β q)))
  have hphys : phys x (α + v) := by
    filter_upwards [hsame, hx] with q hq hxq
    rw [unweighted_tensor_readout, Pi.add_apply, hq]
    rw [unweighted_tensor_readout, Pi.add_apply] at hxq
    exact hxq
  let dv := AdjointFirstCovariantTensor.firstTensor E J g D.val v hv
  have hwd : CovariantWeakSobolev.WeakCovariantDerivative ad g D.val basis v dv :=
    actual_smooth_step_is_weak S v hv
  have hdv (q : P) (V : Fin 2 → TangentSpace (𝓡 4) q) :
      dv q V = CovariantSobolev.jetAt ad g D.val v 1 q V :=
    congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g D.val v hv q) V
  obtain ⟨_, hc, hΓ⟩ := native_adjoint_weak_coefficients_continuous S
  have hsum := weak_add g D.val basis hc hΓ hdα hwd
  refine ⟨H, hplus, α + v, dα + dv, R, hphys, hsum, hR, ?_⟩
  filter_upwards [hsame, hH, he, hw] with q hq hHq heq hwq
  intro X Y s
  obtain ⟨h, k, hh, hk, hW⟩ := hwq X Y
  have hlin := heq X Y s
  simp only [ASDLinearization.covariantAction, ← hq] at hlin
  refine specific_mixed_identity (ASDAdjoint.AdjointFiber.realEndInclusion (E.Fiber q))
    s (φ q) (R q ![X,Y]) (H q ![X,Y]) (F q ![X,Y]) (W q ![X,Y])
    (α q ![X]) (α q ![Y]) (b q ![X]) (b q ![Y])
    (dα q ![X,Y]) (dα q ![Y,X]) (dv q ![X,Y]) (dv q ![Y,X]) h k
    (hHq X Y s) ?_ hW (hh s) (hk s)
  rw [hdv q ![X,Y], hdv q ![Y,X]]
  exact hlin

private theorem projection_of_the_same_ordered_three_terms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (q : ASDGeometry.Complement S.completion)
    (H F W : ASDClosedGraph.TwoForm S.bundle)
    (hz : ASDClosedGraph.selfDualPart S.bundle S.metricData.metric H q = 0) :
    let plus := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric
    plus (fun r => H r + F r + (S.weight r / 2) • W r) q =
      plus F q + (S.weight q / 2) • plus W q := by
  intro plus
  let star := ASDGeometry.hodgeAt (F := ASDAdjoint.Fiber S.bundle q) S.completion S.metricData.metric q
  let c := S.weight q / 2
  have h1 : star (H q + F q + c • W q) = star (H q + F q) + star (c • W q) :=
    actual_hodge_at_add S q (H + F) (fun r => (S.weight r / 2) • W r)
  have h2 : star (H q + F q) = star (H q) + star (F q) :=
    actual_hodge_at_add S q H F
  have h3 : star (c • W q) = c • star (W q) := actual_hodge_at_smul S q c W
  change (1 / 2 : ℝ) • ((H q + F q + c • W q) + star (H q + F q + c • W q)) =
    (1 / 2 : ℝ) • (F q + star (F q)) +
      c • ((1 / 2 : ℝ) • (W q + star (W q)))
  rw [h1, h2, h3]
  change (1 / 2 : ℝ) • (H q + star (H q)) = 0 at hz
  calc
    _ = (1 / 2 : ℝ) • (H q + star (H q)) +
        (1 / 2 : ℝ) • (F q + star (F q)) +
        c • ((1 / 2 : ℝ) • (W q + star (W q))) := by module
    _ = _ := by rw [hz, zero_add]

/-- The rank-two output is read with the original, unscaled coefficient
basis on the left and the actual scalar weight on the right. -/
theorem the_same_core_curvature_gives_the_unweighted_second_slot_with_factor_one_half :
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
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    let readSD := fun (H : TF) (q : P) =>
      (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (readSD H)) →
    S.GeometryConditions →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ A D m (fun _ => 1) →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (x : S.Configuration) (b : T 1) (F W : TF),
    let v : T 1 := fun q => φ q • b q
    phys x (β + v) → CovariantSobolev.SmoothTensor ad v →
    ASDLinearization.ExteriorDerivativeRepresents E J g μ A D β v F →
    (∀ᵐ q ∂μ,
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ X Y, ∃ h k : ASDAdjoint.Fiber E q,
        isC (b q ![X]) (b q ![Y]) h ∧
        isC (b q ![Y]) (b q ![X]) k ∧
        W q ![X,Y] = φ q • (h - k)) →
    ∀ (u₂ : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 2 (m-1)) (r₂ : T 2),
    ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-1) φ u₂ r₂ →
    (∀ᵐ q ∂μ, r₂ q = readSD F q) →
    ∀ᵐ q ∂μ, (Φ x).val 0 q = φ q • ((@id (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0) (u₂.val 0 q)) + (1/2 : ℝ) •
        (@id (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0)
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ad g q basis (readSD W q)))) := by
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
  intro ad basis T TF phys
    Low readSD Φ hΦ hG hPDE a β hβ x b F W v hx hv he hw u₂ r₂ hu hr
  obtain ⟨H, hz, hsum⟩ := one_smooth_weighted_variation_updates_the_same_original_weak_curvature
    S hPDE a β hβ x b F W hx hv he hw
  obtain ⟨R, hR, hlow⟩ := hΦ x
  let H' : TF := fun q => H q + F q + (φ q / 2) • W q
  have heq : ∀ᵐ q ∂μ, R q = H' q := weak_curvatures_agree S hG x R H' hR hsum
  filter_upwards [hz, heq, hlow, hu, hr] with q hzq hq hlq huq hrq
  let read := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q basis
  have hlowq : read (readSD R q) = (Φ x).val 0 q := by
    have h := (unweighted_tensor_readout basis g (readSD R) q).symm.trans hlq
    rw [one_smul] at h
    exact h
  have hhighq : read (readSD F q) = φ q • u₂.val 0 q := by
    rw [← hrq]
    exact (unweighted_tensor_readout basis g r₂ q).symm.trans huq
  have hsd : readSD R q = readSD F q + (φ q / 2) • readSD W q := by
    have hp : ASDClosedGraph.selfDualPart E g R q =
        ASDClosedGraph.selfDualPart E g H' q := by
      simp only [ASDClosedGraph.selfDualPart, hq]
    have h := hp.trans (projection_of_the_same_ordered_three_terms S q H F W hzq)
    exact congrArg (fun U : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q =>
      U.toContinuousMultilinearMap) h
  rw [← hlowq, hsd, map_add, map_smul, hhighq]
  rw [smul_add, smul_smul, show φ q * (1/2 : ℝ) = φ q / 2 by ring]
  rfl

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
    let ad := ASDAdjoint.AdjointModel
    let basis := ASDDomains.coefficientBasis
    let T := ASDAdjoint.CovariantTensor E
    let TF := ASDClosedGraph.TwoForm E
    let phys := ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 1 (m - 1) (fun _ => 1)
    let Low := ASDClosedGraph.EquationSpace E J S.atlas g μ A D m
    let readSD := fun (H : TF) (q : P) =>
      (ASDClosedGraph.selfDualPart E g H q).toContinuousMultilinearMap
    ∀ Φ : S.Configuration → Low,
    (∀ x : S.Configuration, ∃ H : TF, sameNativeWeakCurvature S x H ∧
      ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-2)
        (fun _ => 1) (Φ x) (readSD H)) →
    S.GeometryConditions →
    ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ A D m (fun _ => 1) →
    ∀ (a : S.Solution) (β : T 1), phys a.val β →
    ∀ (x : S.Configuration) (b : T 1) (F W : TF),
    let v : T 1 := fun q => φ q • b q
    phys x (β + v) → CovariantSobolev.SmoothTensor ad v →
    ASDLinearization.ExteriorDerivativeRepresents E J g μ A D β v F →
    (∀ᵐ q ∂μ,
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
      let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
        op z t = op x (op y t) - op y (op x t)
      ∀ X Y, ∃ h k : ASDAdjoint.Fiber E q,
        isC (b q ![X]) (b q ![Y]) h ∧
        isC (b q ![Y]) (b q ![X]) k ∧
        W q ![X,Y] = φ q • (h - k)) →
    ∀ (u₂ : ASDDomains.Sobolev E J S.atlas g μ A.val.val D 2 (m-1)) (r₂ : T 2),
    ASDDomains.PhysicalRealization E J S.atlas g μ A.val.val D 2 (m-1) φ u₂ r₂ →
    (∀ᵐ q ∂μ, r₂ q = readSD F q) →
    ∀ᵐ q ∂μ, (Φ x).val 0 q = φ q • ((@id (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0) (u₂.val 0 q)) + (1/2 : ℝ) •
        (@id (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0)
          (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
            ad g q basis (readSD W q)))) := the_same_core_curvature_gives_the_unweighted_second_slot_with_factor_one_half.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneWeightedVariationReadsTheHalfQuadraticSecondSlot
