import KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
import KnotHolonomy.ProofExecution20261113.OriginalTheAxisCoefficientReadsBothTheWholeJetAndEveryScalarTest

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 160000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open PhysicalTangentMetric.PhysicalTangent
open private testedCore from KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
open private singleton_sum from KnotHolonomy.ProofExecution20261113.OriginalTheAxisCoefficientReadsBothTheWholeJetAndEveryScalarTest
open private inner_from_squares from KnotHolonomy.ProofExecution20261113.OriginalTheAxisCoefficientReadsBothTheWholeJetAndEveryScalarTest

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryActualCorePairVanishesAgainstTheWeightedAxisTest

universe u

private theorem slot_pairing.{v}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (j : V) (s t : Fin 4 → V) (r : ℝ) (d : Fin 4 → ℝ)
    (hs : ∀ i, s i = d i • (r • j)) :
    (∑ i, ⟪s i, t i⟫_ℝ) = ∑ i, d i * ⟪r • t i, j⟫_ℝ := by
  apply Finset.sum_congr rfl
  intro i _
  rw [hs, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm (t i) j]

theorem every_actual_core_pair_vanishes_against_the_weighted_axis_test :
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
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (p : ℕ) (q : P) => CFCMetricReadout.originalTensorReadout (p := p) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    ∀ W : ASDAdjoint.CovariantTensor E 1,
      (∀ (q : P) (v : Tan q), W q ![v] = mvfderiv (𝓡 4) χ q v • (φ q • J q 0)) →
    ∀ w : X × Y, w ∈ ASDLinearization.CoreGraph E S.adjoint S.atlas g μ Aref Dref m φ a →
      let f := fun q : P =>
        ⟪χ q • Read 0 q (φ q • J q), ((WithLp.ofLp w.2).1 0) q⟫_ℝ +
        ⟪Read 1 q (W q), (w.1 0) q⟫_ℝ
      Integrable f μ ∧ (∫ q, f q ∂μ) = 0 := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad b Adj Read Tan TanMap fixedTan
    hTan hWeight A a hback J c₀ hJ hJc hpar X Y χ hχ hc W hW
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
  have hφsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hWeight.1.1
  have hφ (q : P) : 0 < φ q := (hWeight.1.2.1 q).1
  have hJsm : SmoothTensor ad J := by
    have h := original_smooth_scalar_mul_tensor E S.adjoint (fun q => (φ q)⁻¹)
      (hφsm.inv₀ (fun q => (hφ q).ne')) 0 c₀.val.val c₀.val.property.1
    have he : (fun q => (φ q)⁻¹ • c₀.val.val q) = J := by
      funext q; rw [hJc]; exact inv_smul_smul₀ (hφ q).ne' (J q)
    rw [he] at h
    exact h
  have hread (q : P) (x : TangentSpace (𝓡 4) q [×0]→L[ℝ] Adj q) :
      ‖Read 0 q x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    let e₀ := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e₀ x).trans ?_
    let _ : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖x v‖ ^ 2)
      (Subsingleton.elim _ _)
  intro w hw f
  rcases w with ⟨x,z⟩
  rcases hw with ⟨v,u₀,u₂,r₀,r₂,F,hx,hz,_ht,hr₀,_hr₂,_hF,hcod,_hr⟩
  let T := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ v
  have hT : SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E S.adjoint φ hφsm 1 v.val.val v.val.property.1
  let y₀ := (WithLp.ofLp z).1 0
  have hr : ∀ᵐ q ∂μ, Read 0 q (r₀ q) = φ q • y₀ q := by
    have he : z = WithLp.toLp 2 (u₀.val,u₂.val) := hz
    dsimp only [y₀]
    rw [he]
    filter_upwards [hr₀] with q hq
    refine Eq.trans ?_ hq
    apply WithLp.ofLp_injective 2
    funext i
    change metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2 =
      (1 : ℝ) * metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2
    rw [one_mul]
  let scalar := fun q => inner ℝ (Read 0 q (φ q • J q)) (y₀ q)
  have hf : ∀ᵐ q ∂μ, inner ℝ (J q 0) (r₀ q 0) = scalar q := by
    filter_upwards [hr] with q hq
    change Read 0 q (r₀ q) = φ q • y₀ q at hq
    have hp := hread q (J q + r₀ q)
    rw [map_add] at hp
    change ‖Read 0 q (J q) + Read 0 q (r₀ q)‖ ^ 2 = ‖J q 0 + r₀ q 0‖ ^ 2 at hp
    rw [norm_add_sq_real,norm_add_sq_real,
      hread q (J q),hread q (r₀ q)] at hp
    have he : inner ℝ (J q 0) (r₀ q 0) =
        inner ℝ (Read 0 q (J q)) (Read 0 q (r₀ q)) := by
      linarith only [hp]
    dsimp only [scalar]
    rw [he,hq,real_inner_smul_right,map_smul,real_inner_smul_left]
  have htest := testedCore S hGeom hTan hφsm A a hback J c₀ hJ hφ hJc hpar T r₀
    hT hJsm hcod scalar hf χ hχ hc
  have hjet : ∀ᵐ q ∂μ, (x 0) q = Read 1 q (v.val.val q) := by
    have hx₀ : x = ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 1 m v := hx
    have haux : ∀ᵐ q ∂μ, (x 0) q =
        weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q := by
      rw [hx₀]
      exact (v.val.property.2 (0 : Fin (m+1))).coeFn_toLp
    filter_upwards [haux] with q hq
    change (x 0) q = weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q at hq
    refine hq.trans ?_
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val v.val.val 0 q
      (fun l => metricFrame g q (i.1 l))) i.2 = metricFiberCoefficient ad b q
      (v.val.val q (fun l => metricFrame g q (i.1 l))) i.2
    simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self]
    rfl
  let e := metricFrame g
  let flux := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (e q i) *
    inner ℝ (T q ![e q i]) (J q 0)
  have hflux : ∀ᵐ q ∂μ, ⟪Read 1 q (W q), (x 0) q⟫_ℝ = flux q := by
    filter_upwards [hjet] with q hq
    change (x 0) q = Read 1 q (v.val.val q) at hq
    rw [hq]
    let slot := fun (U : Tan q [×1]→L[ℝ] Adj q) (i : Fin 4) => U ![e q i]
    have hs (U : Tan q [×1]→L[ℝ] Adj q) :
        ‖Read 1 q U‖ ^ 2 = ∑ i, ‖slot U i‖ ^ 2 := by
      have h := CFCMetricReadout.originalTensorReadout_norm_sq
        (p := 1) (V := Adj) ad g q b (CFCMetricReadout.originalMetricONB g q) U
      simp only [CFCMetricReadout.originalMetricONB_full_value, physicalTensor_apply] at h
      exact h.trans (singleton_sum (fun a => U a) (e q))
    have hsum : ‖Read 1 q (W q) + Read 1 q (v.val.val q)‖ ^ 2 =
        ∑ i, ‖slot (W q) i + slot (v.val.val q) i‖ ^ 2 := by
      rw [← map_add]
      exact hs (W q + v.val.val q)
    refine (inner_from_squares (Read 1 q (W q)) (Read 1 q (v.val.val q))
      (slot (W q)) (slot (v.val.val q)) (hs (W q)) (hs (v.val.val q)) hsum).trans ?_
    exact slot_pairing (J q 0) (slot (W q)) (slot (v.val.val q)) (φ q)
      (fun i => mvfderiv (𝓡 4) χ q (e q i)) (fun i => hW q (e q i))
  have heq : (fun q => χ q * scalar q + flux q) =ᵐ[μ] f := by
    filter_upwards [hflux] with q hq
    change ⟪Read 1 q (W q), (x 0) q⟫_ℝ = flux q at hq
    change χ q * scalar q + flux q =
      ⟪χ q • Read 0 q (φ q • J q), y₀ q⟫_ℝ + ⟪Read 1 q (W q), (x 0) q⟫_ℝ
    dsimp only [scalar]
    rw [hq,real_inner_smul_left]
  exact ⟨htest.1.congr heq, (integral_congr_ae heq.symm).trans htest.2⟩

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
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (p : ℕ) (q : P) => CFCMetricReadout.originalTensorReadout (p := p) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    S.EndWeightConditions (fun _ => True) →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    let X := ASDLinearization.SourceSpace μ m
    let Y := ASDLinearization.TargetSpace μ m
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
    ∀ W : ASDAdjoint.CovariantTensor E 1,
      (∀ (q : P) (v : Tan q), W q ![v] = mvfderiv (𝓡 4) χ q v • (φ q • J q 0)) →
    ∀ w : X × Y, w ∈ ASDLinearization.CoreGraph E S.adjoint S.atlas g μ Aref Dref m φ a →
      let f := fun q : P =>
        ⟪χ q • Read 0 q (φ q • J q), ((WithLp.ofLp w.2).1 0) q⟫_ℝ +
        ⟪Read 1 q (W q), (w.1 0) q⟫_ℝ
      Integrable f μ ∧ (∫ q, f q ∂μ) = 0 := every_actual_core_pair_vanishes_against_the_weighted_axis_test.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryActualCorePairVanishesAgainstTheWeightedAxisTest
