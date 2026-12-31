import KnotHolonomy.ProofExecution20261113.OriginalLowConfigurationControlsBothOrderedRowsAndTheAxis
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsHaveTheirActualCompactOpenLimits
import KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalGaugeIdentifiesItsNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
import KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
import KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously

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

open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalWeakGaugeOrbitsSeparateEveryActualRestrictedQuotient
open private originalEndMultiplication from KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private blockProduct blockProduct_append from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketTensorHasItsLiteralFirstCovariantLeibnizRule
open private ordered_product_reads split_product cast_block degree_one_rank_shift
  shift_native_end_jet_readout native_end_subtract_reads from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActionEndJetLimits
open private CFCBlock endModelProduct from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets
open private OrderedSplit OrderedSplit.left OrderedSplit.right splits from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz
open private pointwise_sobolev from
  KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeArrowsRecoverAllPositiveJets
open private smooth_end_of_smooth_action from
  KnotHolonomy.ProofExecution20261113.OriginalASDCoulombCodifferentialPreservedByTheActualStabilizer
open private originalEnd_sectionSmooth_of_itsActualRealHom from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndProductAndBorelJets
open private smooth_first_is_native_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit
open private smooth_end_step_is_weak from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalGaugeIdentifiesItsNativeCore
open private weightedEndJet_eq_weightedTensor from
  KnotHolonomy.ProofExecution20261113.OriginalASDSelectedEndReceivesItsOriginalSmoothGaugeCore
open private originalFiberSmooth smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private both_ordered_derivative_rows_supply_all_positive_gauge_jets
  the_actual_unweighted_configuration_supplies_the_gauge_coefficients from
  KnotHolonomy.ProofExecution20261113.OriginalLowConfigurationControlsBothOrderedRowsAndTheAxis

namespace KnotHolonomy.ProofExecution20261113.OriginalLiteralSmoothArrowSuppliesTheOriginalGaugeAndReducibility

universe u

private theorem the_actual_first_gauge_equation_supplies_all_positive_integrability :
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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let b := ASDWeightedGauge.endCoefficientBasis;
  let R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) a;
  let m := S.order;
  let incl (q : P) := (ASDAdjoint.adjointSubmodule (E.Fiber q)).subtypeL;
  let _lift (a : ASDAdjoint.CovariantTensor E 1) : T 1 :=
    fun q => (incl q).compContinuousMultilinearMap (a q);
  let rep := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
  0 < ν → S.GeometryConditions → Measured S →
  ∀ (x y : S.Configuration) (a c : ASDAdjoint.CovariantTensor E 1),
    rep x a → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
    rep y c → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 c →
    ∀ (u : ASDWeightedGauge.ContinuousGauge E),
      let U := ASDWeightedGauge.gaugeTensor E u;
      ∀ hU : CovariantSobolev.SmoothTensor F U,
        let δ := EndHigherCovariantJets.endFirstTensor E H g S.nativeEnd.val U hU;
        (∀ (q : P) (v : Tan q) (s : E.Fiber q),
          ASDAdjoint.FrobeniusEnd.toEnd _ (δ q (fun _ => v)) s +
            ASDAdjoint.AdjointFiber.toEnd _ (c q (fun _ => v)) (u.map q s) =
          u.map q (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => v)) s)) →
        ∀ i : Fin m, MemLp (R U (i.val + 1)) 2 μ := by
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
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro F V Tan T b R m incl lift rep hν hGeom hM
  have hTan := fun q : P => (hM.1 q).2.2.2
  have hEnd := hM.2
  intro x y a c hxa ha hoa hyc hc hoc
    u U hU δ he
  let _ := G.ambientSecondCountable
  let _ : BorelSpace P := ⟨rfl⟩
  let Gc := lift a
  let Bc := lift c
  obtain ⟨_,hGc,hG0,hG2,hG4⟩ :=
    the_actual_unweighted_configuration_supplies_the_gauge_coefficients S hν hGeom hM x a hxa ha hoa
  obtain ⟨_,hBc,hB0,hB2,hB4⟩ :=
    the_actual_unweighted_configuration_supplies_the_gauge_coefficients S hν hGeom hM y c hyc hc hoc
  let D := S.nativeEnd
  let r := ASDWeightedGauge.endCoefficientDimension
  let W := V
  let WE (k : ℕ) := CFCBlock r (CovariantSobolev.tensorRank 0 k)
  let AG := ASDWeightedGauge.ContinuousGauge E
  let R0 (e : AG) (k : ℕ) := CovariantSobolev.weightedJet F g D.val b (fun _ => 1)
    (ASDWeightedGauge.gaugeTensor E e) k
  let CF (q : P) := CFCMetricReadout.originalFiberIsometry F (V := W) q b
  let W0 (q : P) (v : W q) : WE 0 := WithLp.toLp 2 (fun a => CF q v a.2)
  have hRead0 (a : AG) (q : P) :
      R0 a 0 q = W0 q (show W q from (a.map q).toContinuousLinearMap) := by
    apply PiLp.ext
    intro l
    simp only [R0,CovariantSobolev.weightedJet,one_mul]
    rfl
  have hNorm (q : P) (v : W q) : ‖W0 q v‖ = ‖v‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [show ‖v‖ = ‖CF q v‖ by rw [(CF q).norm_map],
      EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp [W0,Fintype.sum_prod_type,CovariantSobolev.tensorRank]
    rfl
  have hb (a : AG) (q : P) : ‖R0 a 0 q‖ ≤ 1 := by
    rw [hRead0,hNorm,GaugeZeroJetCompactLimit.gauge_frobenius_norm_one E H a q]
  have hU0 : MemLp (R U 0) ∞ μ := by
    refine memLp_top_of_bound ?_ 1 (Eventually.of_forall (hb u))
    exact (OriginalASDNativeEndProductAndBorelJets.originalEnd_smoothJet_is_measurable_inItsPreferredSlots
      S hTan hEnd U hU 0).aestronglyMeasurable
  have hU4 (k : ℕ) (_ : 0 < k) (_ : k < m)
      (hl : MemLp (R U k) 2 μ) (hh : MemLp (R U (k+1)) 2 μ) : MemLp (R U k) 4 μ := by
    obtain ⟨_,_,h4,_⟩ := pointwise_sobolev S hGeom 0 (fun _ => U) (fun _ => hU)
      k (fun _ => hl) (fun _ => hh)
    exact h4 0
  let Mul (q : P) := originalEndMultiplication (E.Fiber q)
  let L : T 1 := fun q => blockProduct (Mul q) (U q) (Gc q)
  let W' : T 1 := fun q => blockProduct (Mul q) (Bc q) (U q)
  have hd : δ = L - W' := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro z
    let z₀ : Fin 0 → TangentSpace (𝓡 4) q := Fin.elim0
    have h01 : Fin.append z₀ z = z := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
    have h10 : Fin.append z z₀ = z := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
    have h01' := blockProduct_append (Mul q) (U q) (Gc q) z₀ z
    have h10' := blockProduct_append (Mul q) (Bc q) (U q) z z₀
    rw [h01] at h01'
    rw [h10] at h10'
    change δ q z = blockProduct (Mul q) (U q) (Gc q) z -
      blockProduct (Mul q) (Bc q) (U q) z
    rw [h01', h10']
    apply (ASDAdjoint.FrobeniusEnd.operatorEquiv (E.Fiber q)).injective
    apply ContinuousLinearMap.ext
    intro s
    have h := he q (z 0) s
    have hz : (fun _ : Fin 1 => z 0) = z := by
      funext i
      have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
      subst i
      rfl
    rw [hz] at h
    exact eq_sub_of_add_eq h
  have hL := ordered_product_reads S 0 1 U Gc hU hGc
  have hW := ordered_product_reads S 1 0 Bc U hBc hU
  have hshift (j : ℕ) (q : P) :
      cast_block r (degree_one_rank_shift j).symm (R U (j+1) q) =
        ((splits j).map fun o => split_product r 0 1 o (endModelProduct r b)
          (R U (OrderedSplit.left o) q) (R Gc (OrderedSplit.right o) q)).sum -
        ((splits j).map fun o => split_product r 1 0 o (endModelProduct r b)
          (R Bc (OrderedSplit.left o) q) (R U (OrderedSplit.right o) q)).sum := by
    have hstep : R δ j q =
        cast_block r (degree_one_rank_shift j).symm (R U (j+1) q) :=
      shift_native_end_jet_readout S U hU j q
    rw [← hstep,hd]
    have h := (native_end_subtract_reads S 1 L W' hL.1 hW.1).2 j q
    exact h.trans (congrArg₂ (· - ·) (hL.2 j q) (hW.2 j q))
  have hAll := both_ordered_derivative_rows_supply_all_positive_gauge_jets
    μ r m (endModelProduct r b) (R U) (R Gc) (R Bc)
    hU0 hU4 hG0 hG2 hG4 hB0 hB2 hB4 hshift
  exact fun i => hAll (i.val + 1) (Nat.succ_pos _) i.isLt

private theorem the_same_arrow_transports_native_reducibility :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  let Tan := TangentSpace (𝓡 4) (M := P)
  let TanMap := Model 4 →L[ℝ] Model 4
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.OriginalDomainGaugeAdmissionOutput →
  ∀ x y : S.Configuration, S.Equivalent x y → (S.Reducible x ↔ S.Reducible y) := by
  classical
  intro K disk ν omega S G P Tan TanMap hGeom hTan hDom
  let E := S.bundle
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  have hext (a b : ASDWeightedGauge.ContinuousGauge E)
      (h : ∀ q : P, ∀ z : E.Fiber q, a.map q z = b.map q z) : a = b := by
    have he : a.map = b.map := by
      funext q
      exact ContinuousLinearEquiv.ext (funext (h q))
    cases a
    cases b
    cases he
    rfl
  obtain ⟨heq,_,hi,hcomp,_⟩ :=
    OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously.the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously
      S hGeom hTan hDom
  have push (x y : S.Configuration) (h : S.Equivalent x y) (hr : S.Reducible x) :
      S.Reducible y := by
    obtain ⟨u,hu⟩ := h
    obtain ⟨f,hf,h₁,h₂⟩ := hr
    obtain ⟨v,hv,hv'⟩ := hi u
    obtain ⟨b,hb,hb'⟩ := hcomp v f
    obtain ⟨w,hw,hw'⟩ := hcomp b u
    have hwf (q : P) (z : E.Fiber q) :
        w.val.1.map q (u.val.1.map q z) = u.val.1.map q (f.val.1.map q z) := by
      rw [hw,hb,hv]
      change u.val.1.map q (f.val.1.map q ((u.val.1.map q).symm (u.val.1.map q z))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨w,hw' y x y (hb' y x x (hv' x y hu) hf) hu,?_,?_⟩
    · intro hplus
      change w.val.1 = ASDWeightedGauge.ContinuousGauge.identity E at hplus
      apply h₁
      apply hext
      intro q z
      apply (u.val.1.map q).injective
      change u.val.1.map q (f.val.1.map q z) = u.val.1.map q z
      exact (hwf q z).symm.trans
        (congrArg (fun e : ASDWeightedGauge.ContinuousGauge E => e.map q (u.val.1.map q z)) hplus)
    · intro hminus
      change w.val.1 = ASDWeightedGauge.ContinuousGauge.minusIdentity E at hminus
      apply h₂
      apply hext
      intro q z
      apply (u.val.1.map q).injective
      change u.val.1.map q (f.val.1.map q z) = u.val.1.map q (-z)
      rw [map_neg]
      exact (hwf q z).symm.trans
        (congrArg (fun e : ASDWeightedGauge.ContinuousGauge E => e.map q (u.val.1.map q z)) hminus)
  intro x y h
  exact ⟨push x y h,push y x (heq.symm h)⟩

theorem the_literal_smooth_arrow_already_enters_the_original_gauge_and_orbit :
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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let b := ASDWeightedGauge.endCoefficientBasis;
  let _R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) a;
  let m := S.order;
  let rep := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
  0 < ν → S.GeometryConditions → Measured S →
  ∀ (x y : S.Configuration) (a c : ASDAdjoint.CovariantTensor E 1),
    rep x a → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
    rep y c → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 c →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E) (v : ASDConfiguration.SmoothGauge E),
      A.val.val = ASDAdjoint.addToConnection E Aref a →
      B.val.val = ASDAdjoint.addToConnection E Aref c →
      ASDConfiguration.Intertwines E v A B →
      (∃ u : S.Gauge, u.val.1 = ASDWeightedGauge.ContinuousGauge.ofSmooth E v ∧
        weakArrow S u x y) ∧ S.Equivalent x y := by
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
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ H
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  intro F V Tan T b R m rep hν hGeom hM
    x y a c hxa ha hoa hyc hc hoc
    A B v hA hB hI
  let _ := originalFiberSmooth E
  let u := ASDWeightedGauge.ContinuousGauge.ofSmooth E v
  let U := ASDWeightedGauge.gaugeTensor E u
  let w : ASDWeightedGauge.EndSection E := fun p => (v.map p).toContinuousLinearMap
  have hw : ASDWeightedGauge.SmoothEndSection E H w :=
    originalEnd_sectionSmooth_of_itsActualRealHom S w
      (smooth_end_of_smooth_action E w v.smooth)
  have hU : CovariantSobolev.SmoothTensor F U := by
    apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H U).mpr
    intro O _ Y _
    exact (show ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun p => (⟨p,w p⟩ : TotalSpace F V)) from hw).contMDiffOn
  let D := S.nativeEnd
  let δ := EndHigherCovariantJets.endFirstTensor E H g D.val U hU
  have hFirst (q : P) (t : Tan q) :
      δ q (fun _ => t) = D.val w q t :=
    (smooth_first_is_native_derivative S v hU).2 q t
  have he (q : P) (t : Tan q) (z : E.Fiber q) :
      ASDAdjoint.FrobeniusEnd.toEnd _ (δ q (fun _ => t)) z +
        ASDAdjoint.AdjointFiber.toEnd _ (c q (fun _ => t)) (u.map q z) =
        u.map q (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => t)) z) := by
    obtain ⟨s,hs,hsq⟩ := smoothOriginalSection_surjective_at E q z
    have h := hI s hs q t
    rw [hB,hA,ASDAdjoint.addToConnection_apply,ASDAdjoint.addToConnection_apply,map_add] at h
    rw [← hsq,hFirst,D.property.2 w s hw hs q t]
    change (Aref (fun x => v.map x (s x)) q t - v.map q (Aref s q t)) +
      ASDAdjoint.AdjointFiber.toEnd _ (c q (fun _ => t)) (v.map q (s q)) =
      v.map q (ASDAdjoint.AdjointFiber.toEnd _ (a q (fun _ => t)) (s q))
    rw [sub_eq_add_neg,add_right_comm,h]
    abel
  have hPos := the_actual_first_gauge_equation_supplies_all_positive_integrability
    S hν hGeom hM x y a c hxa ha hoa hyc hc hoc u hU he
  let jets : ASDWeightedGauge.PositiveJetSpace μ m :=
    WithLp.toLp 2 (fun i => (hPos i).toLp _)
  let smooth := EndHigherCovariantJets.smoothEndJetTensor E H g Aref D U hU
  let family : ASDWeightedGauge.WeakJets E m := fun i => smooth i.val
  have hFamily : ASDWeightedGauge.WeakJetRealization E H g μ Aref D m u jets family := by
    refine ⟨rfl,?_,?_⟩
    · intro i
      change CovariantWeakSobolev.WeakCovariantDerivative F g D.val b (smooth i.val)
        (EndHigherCovariantJets.smoothEndJetTensor E H g Aref D U hU (i.val+1))
      rw [EndHigherCovariantJets.smoothEndJetTensor_succ]
      exact smooth_end_step_is_weak E H g Aref D (smooth i.val)
        (EndHigherCovariantJets.smoothEndJetTensor_smooth E H g Aref D U hU i.val)
    · intro i
      have h : R U (i.val+1) =ᵐ[μ] (jets i) := (hPos i).coeFn_toLp.symm
      change CovariantSobolev.weightedJet F g D.val b (fun _ => 1) U (i.val+1) =ᵐ[μ] _ at h
      rw [weightedEndJet_eq_weightedTensor E H g Aref D U hU (i.val+1)] at h
      exact h
  have hDom := (the_same_original_gauge_graph_separates_every_restricted_quotient S hGeom hM).1
  let ug : S.Gauge := ⟨(u,jets),(hDom.gauge_maximal u jets).mpr ⟨family,hFamily⟩⟩
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeom.order_admissible
  have hwk : weakArrow S ug x y :=
    ⟨a,c,family,hxa,hyc,hFamily,hm,fun _ => Eventually.of_forall he⟩
  exact ⟨⟨ug,rfl,hwk⟩,⟨ug,hwk⟩⟩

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
  let H := S.endGeometry;
  letI := H.fiberBundle;
  letI := H.vectorBundle;
  letI := H.smoothBundle;
  let F := ASDWeightedGauge.EndModel;
  let V := ASDWeightedGauge.EndFiber E;
  let _Tan := TangentSpace (𝓡 4) (M := P);
  let T := CovariantSobolev.Tensor (n := 4) (V := V);
  let b := ASDWeightedGauge.endCoefficientBasis;
  let _R {p : ℕ} (a : T p) := CovariantSobolev.weightedJet F g S.nativeEnd.val b (fun _ => 1) a;
  let m := S.order;
  let rep := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (m-1) (fun _ => 1);
  0 < ν → S.GeometryConditions → Measured S →
  ∀ (x y : S.Configuration) (a c : ASDAdjoint.CovariantTensor E 1),
    rep x a → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel a →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 a →
    rep y c → CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 c →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection E) (v : ASDConfiguration.SmoothGauge E),
      A.val.val = ASDAdjoint.addToConnection E Aref a →
      B.val.val = ASDAdjoint.addToConnection E Aref c →
      ASDConfiguration.Intertwines E v A B →
      (∃ u : S.Gauge, u.val.1 = ASDWeightedGauge.ContinuousGauge.ofSmooth E v ∧
        weakArrow S u x y) ∧ S.Equivalent x y := the_literal_smooth_arrow_already_enters_the_original_gauge_and_orbit.{u}

end KnotHolonomy.ProofExecution20261113.OriginalLiteralSmoothArrowSuppliesTheOriginalGaugeAndReducibility
