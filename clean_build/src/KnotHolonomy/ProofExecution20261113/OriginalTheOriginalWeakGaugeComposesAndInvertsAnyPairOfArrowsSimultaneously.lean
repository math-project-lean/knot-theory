import KnotHolonomy.ProofExecution20261113.OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition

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

open Set Filter Function Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113

open private first_metric_read_injective from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeFirstJetAndOrbit

namespace KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously

universe u

theorem the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously :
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
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  Equivalence S.Equivalent ∧
  (∃ one : S.Gauge, one.val.1 = ASDWeightedGauge.ContinuousGauge.identity S.bundle ∧
    ∀ a, inter one a a) ∧
  (∀ u : S.Gauge, ∃ v : S.Gauge,
    v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 ∧
    ∀ a b, inter u a b → inter v b a) ∧
  (∀ u v : S.Gauge, ∃ w : S.Gauge,
    w.val.1 = ASDWeightedGauge.ContinuousGauge.compose S.bundle v.val.1 u.val.1 ∧
    ∀ a b c, inter u a b → inter v b c → inter w a c) ∧
  ∀ (X : Type) (incl : X → S.Configuration),
  let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
    inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
  Both id ∧
  (∀ f g : X → X, Both f → Both g → Both (f ∘ g)) ∧
  (∀ f : X ≃ X, Both f → Both f.symm) ∧
  (∀ f : X → X, Both f → ∀ n : ℕ, Both (f^[n])) := by
  classical
  intro K disk ν omega S G P Tan TanMap hGeom hTan hDom inter
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace P := borel P
  obtain ⟨H, D, hGeomR, hEnd, L, _, hGauge, hRel, _⟩ :=
    OriginalASDSelectedEndReturnsTheActualOriginalGaugeAction.the_selected_end_gauge_action_returns_to_the_same_original_raw
      S hGeom hTan
  let R : ASDSetup.Raw.{u} disk ν omega := { S with endGeometry := H, nativeEnd := D }
  let E := R.bundle
  let J := R.adjoint
  let g := R.metricData.metric
  let μ := R.measure
  let m := R.order
  let Aref := R.reference.val.val
  let Dref := R.nativeAdjoint
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) := FramedSU2Bundle.normedFiber E
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) := FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := FramedSU2Bundle.scalarTower E
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let gm (u : R.Gauge) := u.val.1
  let first (hm : 0 < m) (T : ASDWeightedGauge.WeakJets E m) (q : P) (v : Tan q) :=
    ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1, by omega⟩ q (fun _ => v))
  let rel := ASDWeightedGauge.Intertwines R.bundle R.endGeometry R.atlas g μ m J
    R.reference Dref R.nativeEnd (fun _ => 1)
  obtain ⟨one, inv, mul, jet, hJet, hOne, hInv, hMul, hUnique, hOneZero, hInverse, hProduct, _⟩ :=
    OriginalASDNativeGaugeFirstJetAndOrbit.the_same_original_gauge_has_its_weak_first_leibniz_and_orbit_equivalence
      R hGeomR hTan (fun a => (hEnd a).1)
  have hFaith : Function.Injective gm :=
    (OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse.the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse
      R hGeomR).2.1
  change gm one = ASDWeightedGauge.ContinuousGauge.identity E at hOne
  change (∀ u : R.Gauge, gm (inv u) = ASDWeightedGauge.ContinuousGauge.inverse E (gm u)) at hInv
  change (∀ u v : R.Gauge, gm (mul u v) =
    ASDWeightedGauge.ContinuousGauge.compose E (gm u) (gm v)) at hMul
  have identityMap (q : P) (s : E.Fiber q) : (gm one).map q s = s := by
    rw [hOne]
    rfl
  have inverseLeft (u : R.Gauge) (q : P) (s : E.Fiber q) :
      (gm (inv u)).map q ((gm u).map q s) = s := by
    rw [hInv]
    exact ((gm u).map q).symm_apply_apply s
  have inverseRight (u : R.Gauge) (q : P) (s : E.Fiber q) :
      (gm u).map q ((gm (inv u)).map q s) = s := by
    rw [hInv]
    exact ((gm u).map q).apply_symm_apply s
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 4) hGeomR.order_admissible
  have hReal : ASDDomains.RealizationGoal E J R.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) := by
    intro x
    obtain ⟨W, _, _, hW⟩ :=
      OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
        R hGeomR 1 (m - 1) x
    exact ⟨fun q => (1 : ℝ) • W.val 0 q, hW (fun _ => 1)⟩
  have hRepresentative (b : S.Configuration) (B B' : ASDAdjoint.CovariantTensor E 1)
      (hB : ASDDomains.PhysicalRealization E J R.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) b B)
      (hB' : ASDDomains.PhysicalRealization E J R.atlas g μ Aref Dref 1 (m - 1) (fun _ => 1) b B') :
      ∀ᵐ q ∂μ, B q = B' q := by
    have h : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) B =ᵐ[μ]
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) B' := hB.trans hB'.symm
    filter_upwards [h] with q hq
    apply first_metric_read_injective g ASDDomains.coefficientBasis q
    simpa only [CovariantWeakSobolev.weightedTensor,
      CFCMetricReadout.originalTensorReadout_full_value, one_mul] using hq
  have hOneRel (a : S.Configuration) : rel one a a := by
    obtain ⟨A, hA⟩ := hReal a
    refine ⟨A, A, jet one, hA, hA, hJet one, hm, ?_⟩
    intro h
    filter_upwards [hOneZero h] with q hq
    intro t s
    change first h (jet one) q t s +
      ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t)) ((gm one).map q s) =
      (gm one).map q (ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t)) s)
    have hFirst : first h (jet one) q t s = 0 := hq t s
    simp only [hFirst, identityMap, zero_add]
  have hInvRel (u : R.Gauge) (a b : S.Configuration) (hab : rel u a b) : rel (inv u) b a := by
    obtain ⟨A, B, T, hA, hB, hT, _, huv⟩ := hab
    refine ⟨B, A, jet (inv u), hB, hA, hJet _, hm, ?_⟩
    intro h
    filter_upwards [huv h, hUnique h u T hT, hInverse h u] with q hq hqt hqinv
    intro t s
    let U := (gm u).map q
    let V := (gm (inv u)).map q
    let A₀ := ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t))
    let B₀ := ASDAdjoint.AdjointFiber.toEnd _ (B q (fun _ => t))
    change first h (jet (inv u)) q t s + A₀ (V s) = V (B₀ s)
    have hub : first h T q t (V s) + B₀ (U (V s)) = U (A₀ (V s)) :=
      hq t (V s)
    rw [hqt, show U (V s) = s from inverseRight u q s] at hub
    have hvb := congrArg V hub
    simp only [map_add, show ∀ x, V (U x) = x from inverseLeft u q] at hvb
    rw [hqinv t s]
    change -(V (first h (jet u) q t (V s))) + A₀ (V s) = V (B₀ s)
    rw [← hvb]
    abel
  have hMulRel (u v : R.Gauge) (a b c : S.Configuration) (hab : rel u a b)
      (hbc : rel v b c) : rel (mul v u) a c := by
    obtain ⟨A, B, T, hA, hB, hT, _, hAB⟩ := hab
    obtain ⟨B', C, U, hB', hC, hU, _, hBC⟩ := hbc
    refine ⟨A, C, jet (mul v u), hA, hC, hJet _, hm, ?_⟩
    intro h
    filter_upwards [hAB h, hBC h, hUnique h u T hT, hUnique h v U hU,
      hRepresentative b B B' hB hB', hProduct h v u] with q hq₁ hq₂ hqt hqu hqB hqp
    intro t s
    let a₀ := ASDAdjoint.AdjointFiber.toEnd _ (A q (fun _ => t))
    let b₀ := ASDAdjoint.AdjointFiber.toEnd _ (B q (fun _ => t))
    let c₀ := ASDAdjoint.AdjointFiber.toEnd _ (C q (fun _ => t))
    let f := (gm u).map q
    let g := (gm v).map q
    change first h (jet (mul v u)) q t s + c₀ ((gm (mul v u)).map q s) =
      (gm (mul v u)).map q (a₀ s)
    rw [hMul, hqp t s]
    change (first h (jet v) q t (f s) + g (first h (jet u) q t s)) +
      c₀ (g (f s)) = g (f (a₀ s))
    have h₁ : first h T q t s + b₀ (f s) = f (a₀ s) := hq₁ t s
    rw [hqt] at h₁
    have h₂ : first h U q t (f s) + c₀ (g (f s)) =
        g (ASDAdjoint.AdjointFiber.toEnd _ (B' q (fun _ => t)) (f s)) := hq₂ t (f s)
    rw [hqu, ← hqB] at h₂
    calc
      _ = g (first h (jet u) q t s) +
          (first h (jet v) q t (f s) + c₀ (g (f s))) := by abel
      _ = g (first h (jet u) q t s) + g (b₀ (f s)) := by rw [h₂]
      _ = g (f (a₀ s)) := by rw [← map_add, h₁]
  obtain ⟨_, _, ⟨oldOne, hOldOne⟩, oldInv⟩ :=
    OriginalASDGeometricGaugeHasItsActualWeakWitnessAndInverse.the_original_geometric_gauge_has_its_weak_witness_faithfulness_identity_and_inverse
      S hGeom
  have sameOne : L oldOne = one := by
    apply hFaith
    change (L oldOne).val.1 = gm one
    rw [hGauge oldOne, hOldOne, hOne]
  have hCompose : ∀ u v : S.Gauge, ∃ w : S.Gauge,
      w.val.1 = ASDWeightedGauge.ContinuousGauge.compose S.bundle u.val.1 v.val.1 :=
    (hDom.gauge_group hGeom.order_admissible).2.2
  have heq : Equivalence S.Equivalent :=
    (OriginalASDOriginalOrbitsReduceToTheirLiteralGaugeComposition.the_same_original_intertwining_is_reflexive_and_symmetric_and_reduces_to_literal_composition
      S hGeom hTan).2.2 hCompose
  have fixedOne (a : S.Configuration) : inter oldOne a a := by
    apply (hRel oldOne a a).mpr
    change rel (L oldOne) a a
    rw [sameOne]
    exact hOneRel a
  have fixedInverse (u : S.Gauge) : ∃ v : S.Gauge,
      v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 ∧
      ∀ a b, inter u a b → inter v b a := by
    obtain ⟨v, hv⟩ := oldInv u
    have sameInv : L v = inv (L u) := by
      apply hFaith
      change (L v).val.1 = gm (inv (L u))
      rw [hGauge v, hv, hInv (L u)]
      change ASDWeightedGauge.ContinuousGauge.inverse E u.val.1 =
        ASDWeightedGauge.ContinuousGauge.inverse E (L u).val.1
      rw [hGauge u]
    refine ⟨v, hv, ?_⟩
    intro a b hu
    apply (hRel v b a).mpr
    change rel (L v) b a
    rw [sameInv]
    exact hInvRel (L u) a b ((hRel u a b).mp hu)
  have fixedProduct (u v : S.Gauge) : ∃ w : S.Gauge,
      w.val.1 = ASDWeightedGauge.ContinuousGauge.compose S.bundle v.val.1 u.val.1 ∧
      ∀ a b c, inter u a b → inter v b c → inter w a c := by
    obtain ⟨w, hw⟩ := hCompose v u
    have sameProduct : L w = mul (L v) (L u) := by
      apply hFaith
      change (L w).val.1 = gm (mul (L v) (L u))
      rw [hGauge w, hw, hMul (L v) (L u)]
      change ASDWeightedGauge.ContinuousGauge.compose E v.val.1 u.val.1 =
        ASDWeightedGauge.ContinuousGauge.compose E (L v).val.1 (L u).val.1
      rw [hGauge v, hGauge u]
    refine ⟨w, hw, ?_⟩
    intro a b c hu hv
    apply (hRel w a c).mpr
    change rel (L w) a c
    rw [sameProduct]
    exact hMulRel (L u) (L v) a b c ((hRel u a b).mp hu) ((hRel v b c).mp hv)
  refine ⟨heq, ⟨oldOne, hOldOne, fixedOne⟩, fixedInverse, fixedProduct, ?_⟩
  intro X incl Both
  have hid : Both id := by
    intro x y
    exact ⟨oldOne, fixedOne (incl x), fixedOne (incl y)⟩
  have hcomp (f g : X → X) (hf : Both f) (hg : Both g) : Both (f ∘ g) := by
    intro x y
    obtain ⟨u, ux, uy⟩ := hg x y
    obtain ⟨v, vx, vy⟩ := hf (g x) (g y)
    obtain ⟨w, _, hw⟩ := fixedProduct u v
    exact ⟨w, hw _ _ _ ux vx, hw _ _ _ uy vy⟩
  refine ⟨hid, hcomp, ?_, ?_⟩
  · intro f hf x y
    obtain ⟨u, ux, uy⟩ := hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply] at ux uy
    obtain ⟨v, _, hv⟩ := fixedInverse u
    exact ⟨v, hv _ _ ux, hv _ _ uy⟩
  · intro f hf n
    induction n with
    | zero => exact hid
    | succ n ih =>
      rw [Function.iterate_succ]
      exact hcomp _ _ ih hf

private theorem checkedExpected :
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
  let inter := ASDWeightedGauge.Intertwines S.bundle S.endGeometry S.atlas S.metricData.metric
    S.measure S.order S.adjoint S.reference S.nativeAdjoint S.nativeEnd (fun _ => 1);
  Equivalence S.Equivalent ∧
  (∃ one : S.Gauge, one.val.1 = ASDWeightedGauge.ContinuousGauge.identity S.bundle ∧
    ∀ a, inter one a a) ∧
  (∀ u : S.Gauge, ∃ v : S.Gauge,
    v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse S.bundle u.val.1 ∧
    ∀ a b, inter u a b → inter v b a) ∧
  (∀ u v : S.Gauge, ∃ w : S.Gauge,
    w.val.1 = ASDWeightedGauge.ContinuousGauge.compose S.bundle v.val.1 u.val.1 ∧
    ∀ a b c, inter u a b → inter v b c → inter w a c) ∧
  ∀ (X : Type) (incl : X → S.Configuration),
  let Both := fun f : X → X => ∀ x y : X, ∃ u : S.Gauge,
    inter u (incl x) (incl (f x)) ∧ inter u (incl y) (incl (f y));
  Both id ∧
  (∀ f g : X → X, Both f → Both g → Both (f ∘ g)) ∧
  (∀ f : X ≃ X, Both f → Both f.symm) ∧
  (∀ f : X → X, Both f → ∀ n : ℕ, Both (f^[n])) := the_original_weak_gauge_composes_and_inverts_any_pair_of_arrows_simultaneously.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheOriginalWeakGaugeComposesAndInvertsAnyPairOfArrowsSimultaneously
