import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedPrimitiveTestKillsTheActualWeightedScalarJet
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSplitCircleGivesTheQuarterTurnOnEveryPhysicalHighRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev
open OriginalOneBoundedPrimitiveTestKillsTheActualWeightedScalarJet

namespace KnotHolonomy.ProofExecution20261113.OriginalAClosedAndCoclosedPrimitiveWithThatOnePhysicalJetVanishes

universe u

theorem a_closed_and_coclosed_primitive_with_that_one_physical_jet_vanishes :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (j : ASDAdjoint.CovariantTensor E 0), (∀ q, ‖j q 0‖ = 1) →
    ∀ c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ S.reference Dref m,
      c₀.val.val = (fun q : P => φ q • j q) →
    ∀ (x : ASDDomains.Sobolev E S.adjoint S.atlas g μ S.reference.val.val Dref 1 m)
      (α : P → Fin 4 → ℝ) (Φ : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ →
      (∀ᵐ q ∂μ, (∑ i : Fin 4, α q i ^ 2) = φ q ^ 2 * ‖(x.val 0) q‖ ^ 2 ∧
        ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame g q i) = α q i) →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * α q i
        Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      x.val = 0 := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Tan TanMap fixedTan
    hTan hWeight J hJ c₀ hJc x α Φ hΦ hjet htest
  let _ := G.ambientCharts
  let _ := G.ambientManifold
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
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let Adj := ASDAdjoint.Fiber E
  let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
  let V₀ := fun i : Fin (m-1+1) =>
    ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
  let j : V₀ 0 :=
    (ASDDomains.jetMap E S.adjoint S.atlas g μ S.reference.val.val Dref 0 (m-1) c₀).ofLp 0
  have hj : ∀ᵐ q ∂μ, j q = φ q • Read q (J q) := by
    have h0 : ∀ᵐ q ∂μ, j q =
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) c₀.val.val 0 q := by
      exact (c₀.val.property.2 (0 : Fin (m-1+1))).coeFn_toLp
    filter_upwards [h0] with q hq
    rw [hq,← map_smul]
    have hq0 : c₀.val.val q = φ q • J q := congrFun hJc q
    rw [← hq0]
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
       (CovariantSobolev.jetAt ad g Dref.val c₀.val.val 0 q
         (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
       CovariantSobolev.metricFiberCoefficient ad b q
         (c₀.val.val q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change c₀.val.val q _ = c₀.val.val q _
    exact congrArg (c₀.val.val q) (Subsingleton.elim _ _)
  have hread (q : P) (x : TangentSpace (𝓡 4) q [×0]→L[ℝ] Adj q) :
      ‖Read q x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    let e₀ := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e₀ x).trans ?_
    let _ : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖x v‖ ^ 2)
      (Subsingleton.elim _ _)
  have hφ2 : Integrable (fun q => φ q ^ 2) μ := by
    refine (Lp.memLp j).norm.integrable_sq.congr ?_
    filter_upwards [hj] with q hq
    change ‖j q‖ ^ 2 = (φ q)^2
    rw [hq,norm_smul,mul_pow,hread,hJ,one_pow,mul_one,Real.norm_eq_abs,sq_abs]
  have hu : Integrable (fun q => ‖(x.val 0) q‖ ^ 2) μ :=
    (Lp.memLp (x.val 0)).norm.integrable_sq
  have hz := one_bounded_primitive_test_kills_the_actual_weighted_scalar_jet
    S hGeom hTan hWeight.1.1 hWeight.1.2.1 hφ2 (fun q => ‖(x.val 0) q‖)
    α Φ hu hΦ hjet htest
  have hslot : x.val 0 = 0 := by
    apply Lp.ext
    filter_upwards [hz, Lp.coeFn_zero (E := CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) 1 0) (p := 2) (μ := μ)] with q hq h0
    exact (norm_eq_zero.mp hq).trans (Eq.symm h0)
  let z : ASDDomains.Sobolev E S.adjoint S.atlas g μ S.reference.val.val Dref 1 m :=
    ⟨0, subset_closure
      (AdjointCoreSubspace.jetRange_zero E S.adjoint S.atlas g μ S.reference.val.val Dref 1 m)⟩
  have hx : x = z := by
    apply AdjointZeroJetFaithfulness.zeroJet_injective E S.adjoint S.atlas g μ
      S.reference.val.val Dref 1 m hGeom.volume
    exact hslot
  exact congrArg Subtype.val hx

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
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
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (j : ASDAdjoint.CovariantTensor E 0), (∀ q, ‖j q 0‖ = 1) →
    ∀ c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ S.reference Dref m,
      c₀.val.val = (fun q : P => φ q • j q) →
    ∀ (x : ASDDomains.Sobolev E S.adjoint S.atlas g μ S.reference.val.val Dref 1 m)
      (α : P → Fin 4 → ℝ) (Φ : P → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ Φ →
      (∀ᵐ q ∂μ, (∑ i : Fin 4, α q i ^ 2) = φ q ^ 2 * ‖(x.val 0) q‖ ^ 2 ∧
        ∀ i, mvfderiv (𝓡 4) Φ q (metricFrame g q i) = α q i) →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        let test := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * α q i
        Integrable test μ ∧ (∫ q, test q ∂μ) = 0) →
      x.val = 0 := a_closed_and_coclosed_primitive_with_that_one_physical_jet_vanishes.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAClosedAndCoclosedPrimitiveWithThatOnePhysicalJetVanishes
