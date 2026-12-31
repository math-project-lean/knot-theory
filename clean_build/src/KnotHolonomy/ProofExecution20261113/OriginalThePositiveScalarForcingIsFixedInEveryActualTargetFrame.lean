import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualFiberReadRespectsTheAxisBracketAndQuarterTurn
import KnotHolonomy.ProofExecution20261113.OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal

open OriginalASDRegularSourcePRO002RealizationNativeSubmodules

open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped Matrix
open AdjointModelIdentification AdjointUnitaryFrame
open private unit_square from KnotHolonomy.ProofExecution20261113.OriginalTheSameActualFiberReadRespectsTheAxisBracketAndQuarterTurn
open private read_model from KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalThePositiveScalarForcingIsFixedInEveryActualTargetFrame

universe u

private abbrev basis₂ := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

private theorem model_square (x : ASDAdjoint.AdjointModel) (hx : ‖x‖ = 1) :
    let L := ASDAdjoint.AdjointFiber.toEnd SU2Model x;
    ∀ w : SU2Model, L (L w) = -w := by
  intro L
  have hx' : ‖modelLinearEquiv x‖ = 1 := (modelIdentification.val.norm_map x).trans hx
  have h := unit_square (modelLinearEquiv x) hx'
  rw [read_model x] at h
  have he : L.toLinearMap.comp L.toLinearMap =
      -(LinearMap.id : SU2Model →ₗ[ℂ] SU2Model) := by
    apply (LinearMap.toMatrix basis₂ basis₂).injective
    rw [LinearMap.toMatrix_comp basis₂ basis₂ basis₂, map_neg, LinearMap.toMatrix_id]
    exact h
  intro w
  exact congrArg (fun T : SU2Model →ₗ[ℂ] SU2Model => T w) he

private theorem transport_square {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] SU2Model) (J : V →L[ℂ] V) (L : SU2Model →L[ℂ] SU2Model)
    (action : ∀ w, L w = U (J (U.symm w))) (h : ∀ w, L (L w) = -w) :
    ∀ v, J (J v) = -v := by
  have hU (v : V) : L (U v) = U (J v) := by
    rw [action, U.symm_apply_apply]
  intro v
  apply U.injective
  rw [map_neg, ← hU, ← hU, h]

/-- The two evaluations determine the commutator without division in the fiber. -/
private theorem fixed_iff_commutes {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J X : V →L[ℂ] V) (hs : ∀ v, J (J v) = -v) :
    (∀ t : V, (2 : ℂ) • X t =
      (X t - X (J t)) + (J (X t) - J (X (J t)))) ↔
    ∀ t, J (X t) = X (J t) := by
  constructor
  · intro h t
    have h₁ := h t
    have h₂ := h (J t)
    rw [two_smul] at h₁
    rw [two_smul, hs, map_neg, map_neg] at h₂
    apply smul_right_injective V (two_ne_zero : (2 : ℂ) ≠ 0)
    change (2 : ℂ) • J (X t) = (2 : ℂ) • X (J t)
    rw [two_smul, two_smul]
    calc
      J (X t) + J (X t) =
        ((X t - X (J t)) + (J (X t) - J (X (J t)))) +
        ((X (J t) - -X t) + (J (X (J t)) - -J (X t))) -
        (X t + X t) := by abel
      _ = X (J t) + X (J t) := by rw [← h₁, ← h₂]; abel
  · intro h t
    rw [two_smul, h (J t), hs, map_neg, h t]
    abel

theorem the_positive_scalar_forcing_is_fixed_in_every_actual_target_frame :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let μ := S.measure;
  let φ := S.weight;
  ∀ j : ASDAdjoint.CovariantTensor E 0,
    (∀ q : P, ‖j q 0‖ = 1) →
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  let h := S.order-1;
  let V := originalNativeSobolevSubmodule S 0 h;
  ∀ fJ : V, fJ.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 h c₀ →
  ∀ Yh : Submodule ℝ (ASDLinearization.TargetSpace μ S.order),
    (Yh : Set (ASDLinearization.TargetSpace μ S.order)) =
      ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order →
    ∀ (Aall : Yh →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Yh, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
  let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
        (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
  let read := fun (y : Yh) (q : P) => targetFrame q ((Aall y) q)
  let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
    (WithLp.toLp 2
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 0) ad g q ASDDomains.coefficientBasis (a q),
       CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 2) ad g q ASDDomains.coefficientBasis
        ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
          NativePointRows)
  (∀ q : P, ∀ v : E.Fiber q,
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    op (j q 0) (op (j q 0) v) = -v) ∧
  (∀ q : P, ∀ b' : ASDAdjoint.Fiber E q,
    rot q b' b' ↔ ∀ v : E.Fiber q,
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
      op (j q 0) (op b' v) = op b' (op (j q 0) v)) ∧
  ∃ f : Yh, f.val = WithLp.toLp 2 (fJ.val, 0) ∧
  (∀ f' : Yh, f'.val = WithLp.toLp 2 (fJ.val, 0) → f' = f) ∧
  (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
    (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
    read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
    ∀ v w, rot q (F ![v,w]) (F ![v,w])) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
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
  intro E J g Aref Dref ad hS μ φ j hj c₀ hc₀ h V fJ hfJ Yh hY Aall targetFrame hslots
    rot read pair
  have hs (q : P) :
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
      ∀ v : E.Fiber q, op (j q 0) (op (j q 0) v) = -v := by
    intro op
    let τ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
    have hq : q ∈ τ.baseSet :=
      mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
    let U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := S.adjoint.unitaryFrame q q hq
    let e : ASDAdjoint.Fiber E q ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel :=
      frameIsometry E S.adjoint q q hq
    let L := ASDAdjoint.AdjointFiber.toEnd SU2Model (e (j q 0))
    have he : L = ASDAdjoint.conjugateInFrame E q U (j q 0) :=
      S.adjoint.frame_conjugation q q hq (j q 0)
    have action (w : SU2Model) : L w = U (op (j q 0) (U.symm w)) :=
      congrArg (fun T : SU2Model →L[ℂ] SU2Model => T w) he
    exact transport_square U (op (j q 0)) L action
      (model_square (e (j q 0)) ((e.norm_map _).trans (hj q)))
  have hr (q : P) (x : ASDAdjoint.Fiber E q) :
      rot q x x ↔ ∀ v : E.Fiber q,
        let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
        op (j q 0) (op x v) = op x (op (j q 0) v) :=
    fixed_iff_commutes (ASDAdjoint.AdjointFiber.toEnd _ (j q 0))
      (ASDAdjoint.AdjointFiber.toEnd _ x) (hs q)
  refine ⟨hs, hr, ?_⟩
  refine Exists.elim
    (OriginalTheProjectedFaithfulTargetSuppliesItsWholeDenseTestFamily.the_projected_faithful_target_supplies_its_whole_dense_test_family
      S hS S.order Yh hY Aall targetFrame hslots) ?_
  intro q₀ hq₀
  refine Exists.elim hq₀ ?_
  intro i hi
  refine Exists.elim hi ?_
  intro D hD
  let f := i fJ
  have hf : f.val = WithLp.toLp 2 (fJ.val, 0) := hD.2.1 fJ
  have hqf : q₀ f = fJ := hD.2.2.1 fJ
  refine ⟨f, hf, ?_, ?_⟩
  · intro f' hf'
    exact Subtype.ext (hf'.trans hf.symm)
  have hscalar : (WithLp.ofLp f.val).1 = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 h c₀ :=
    (hD.1 f).symm.trans ((congrArg (fun v : V => v.val) hqf).trans hfJ)
  have hslot : ∀ᵐ q ∂μ, (WithLp.ofLp f.val).1 0 q =
      CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) c₀.val.val 0 q := by
    rw [hscalar]
    exact (c₀.val.property.2 0).coeFn_toLp
  have hzero : ∀ᵐ q ∂μ, (WithLp.ofLp f.val).2 0 q = 0 := by
    rw [hf]
    exact Lp.coeFn_zero (NativeCoordinate 2) 2 μ
  filter_upwards [hslots f, hslot, hzero] with q hfq hq hz
  change (WithLp.ofLp f.val).1 0 q =
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) c₀.val.val 0 q at hq
  change (WithLp.ofLp f.val).2 0 q = 0 at hz
  refine ⟨c₀.val.val, 0, ?_, ?_, ?_⟩
  · have hRead : CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) c₀.val.val 0 q = (1 : ℝ) •
        CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (c₀.val.val q) :=
      LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) c₀.val.val 0 q
          (c₀.val.val q) (by
            funext v
            simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
              FiberBundle.extend_apply_self]
            congr 1)
    rw [one_smul] at hRead
    have hstar : ASDGeometry.hodgeAt G g q
        (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smulRight_apply, smul_zero, Finset.sum_const_zero]
    have hhalf : (1 / 2 : ℝ) •
        (0 : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      change (1 / 2 : ℝ) • (0 : ASDAdjoint.Fiber E q) = 0
      exact smul_zero (1 / 2 : ℝ)
    refine hfq.trans ?_
    dsimp only [pair]
    rw [hq.trans hRead, hz, hstar, add_zero, hhalf]
    exact congrArg (fun w : NativeCoordinate 2 =>
      (WithLp.toLp 2
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (c₀.val.val q), w) : NativePointRows))
      (map_zero (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 2) ad g q ASDDomains.coefficientBasis)).symm
  · apply (hr q _).mpr
    intro v
    rw [hc₀]
    let L := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (j q 0)
    change L ((φ q : ℂ) • L v) = (φ q : ℂ) • L (L v)
    exact map_smul L _ _
  · intro v w
    apply (hr q _).mpr
    intro t
    change ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (j q 0) 0 = 0
    exact map_zero _

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let μ := S.measure;
  let φ := S.weight;
  ∀ j : ASDAdjoint.CovariantTensor E 0,
    (∀ q : P, ‖j q 0‖ = 1) →
  ∀ c₀ : ASDLinearization.ScalarCore E J S.atlas g μ S.reference Dref S.order,
    c₀.val.val = (fun q : P => φ q • j q) →
  let h := S.order-1;
  let V := originalNativeSobolevSubmodule S 0 h;
  ∀ fJ : V, fJ.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 h c₀ →
  ∀ Yh : Submodule ℝ (ASDLinearization.TargetSpace μ S.order),
    (Yh : Set (ASDLinearization.TargetSpace μ S.order)) =
      ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref S.order →
    ∀ (Aall : Yh →L[ℝ] Lp (EuclideanSpace ℝ (Fin 12)) 2 μ)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      (∀ y : Yh, ∀ᵐ p ∂μ, targetFrame p (Aall y p) =
        WithLp.toLp 2 ((WithLp.ofLp y.val).1 0 p, (WithLp.ofLp y.val).2 0 p)) →
  let rot := fun (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
        (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))
  let read := fun (y : Yh) (q : P) => targetFrame q ((Aall y) q)
  let pair := fun (q : P) (a : ASDAdjoint.CovariantTensor E 0)
      (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q) =>
    (WithLp.toLp 2
      (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 0) ad g q ASDDomains.coefficientBasis (a q),
       CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := 2) ad g q ASDDomains.coefficientBasis
        ((1 / 2 : ℝ) • (F + ASDGeometry.hodgeAt G g q F)).toContinuousMultilinearMap) :
          NativePointRows)
  (∀ q : P, ∀ v : E.Fiber q,
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    op (j q 0) (op (j q 0) v) = -v) ∧
  (∀ q : P, ∀ b' : ASDAdjoint.Fiber E q,
    rot q b' b' ↔ ∀ v : E.Fiber q,
      let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
      op (j q 0) (op b' v) = op b' (op (j q 0) v)) ∧
  ∃ f : Yh, f.val = WithLp.toLp 2 (fJ.val, 0) ∧
  (∀ f' : Yh, f'.val = WithLp.toLp 2 (fJ.val, 0) → f' = f) ∧
  (∀ᵐ q ∂μ, ∃ (a : ASDAdjoint.CovariantTensor E 0)
    (F : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
    read f q = pair q a F ∧ rot q (a q 0) (a q 0) ∧
    ∀ v w, rot q (F ![v,w]) (F ![v,w])) := the_positive_scalar_forcing_is_fixed_in_every_actual_target_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePositiveScalarForcingIsFixedInEveryActualTargetFrame
