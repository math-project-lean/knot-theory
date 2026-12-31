import KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachPhysicalHighPair
import KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 183000
set_option maxHeartbeats 1510000000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open KnotHolonomy.ProofExecution20261113 Module
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest (Measured weakArrow)
open KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachPhysicalHighPair
open KnotHolonomy.ProofExecution20261113.OriginalTheActualWeakGaugeGraphExtractsTheSameArrowForEveryConvergingPair

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachMeasuredHighPair

universe u

theorem one_fixed_gauge_extends_each_measured_high_pair :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let s := S.order
    S.GeometryConditions →
    Measured S →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s),
      let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s S.weight
      let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
      ∀ (β : ASDAdjoint.CovariantTensor E 1) (incl : X → S.Configuration),
        Function.Injective incl →
        (∀ (x : X) (v : ASDAdjoint.CovariantTensor E 1),
          phys (enc x) v → read (incl x) (β+v)) →
        ∃ U : S.Gauge → (X ≃L[ℝ] X),
        (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
          v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse E u.val.1 →
          ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) ∧
        (∀ (u : S.Gauge) (a b : X), weakArrow S u (incl a) (incl b) →
          ∀ z : X, weakArrow S u (incl (a+z)) (incl (b+U u z))) ∧
        let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
        Ad id ∧
        (∀ F H, Ad F → Ad H → Ad (F ∘ H)) ∧
        (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) ∧
        (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) ∧
        (∀ F, Ad F → ∀ x y, ∃ u, weakArrow S u (incl x) (incl (F x)) ∧
            weakArrow S u (incl y) (incl (F y))) ∧
        ∀ F, Ad F → ∃ u : S.Gauge,
          (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
          (∀ x z, F (x+z) = F x + U u z) ∧
          (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
          ContDiff ℝ ∞ F := by
  intro K disk ν omega S G P E J H g Aref Dref μ s
    hGeom hM q₀ X hX enc phys read β incl hinj hi
  have hDom := (the_actual_weak_gauge_graph_extracts_the_same_arrow_for_every_converging_pair
    S hGeom hM).1
  exact one_fixed_gauge_extends_each_physical_high_pair S hGeom
    (fun a => (hM.1 a).2.2.2) (fun a => (hM.1 a).1) hM.2 hDom q₀ X hX β incl hinj hi

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let H := S.endGeometry
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI := H.fiberBundle
    letI := H.vectorBundle
    letI := H.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let Aref := S.reference.val.val
    let Dref := S.nativeAdjoint
    let μ := S.measure
    let s := S.order
    S.GeometryConditions →
    Measured S →
    ∀ (_q₀ : P) (X : Submodule ℝ (ASDDomains.JetSpace μ 1 s))
      (hX : (X : Set (ASDDomains.JetSpace μ 1 s)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 s),
      let enc := fun x : X => (⟨x.val,by rw [← hX]; exact x.property⟩ :
        ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s)
      let phys := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s S.weight
      let read := ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 (s-1) (fun _ => 1)
      ∀ (β : ASDAdjoint.CovariantTensor E 1) (incl : X → S.Configuration),
        Function.Injective incl →
        (∀ (x : X) (v : ASDAdjoint.CovariantTensor E 1),
          phys (enc x) v → read (incl x) (β+v)) →
        ∃ U : S.Gauge → (X ≃L[ℝ] X),
        (∃ C : ℝ, 0 < C ∧ ∀ u v : S.Gauge,
          v.val.1 = ASDWeightedGauge.ContinuousGauge.inverse E u.val.1 →
          ∀ x : X, ‖U u x‖ ≤ C * (1 + ‖u.val.2‖) * (1 + ‖v.val.2‖) * ‖x‖) ∧
        (∀ (u : S.Gauge) (a b : X), weakArrow S u (incl a) (incl b) →
          ∀ z : X, weakArrow S u (incl (a+z)) (incl (b+U u z))) ∧
        let Ad := fun F : X → X => ∃ u : S.Gauge, ∀ x, weakArrow S u (incl x) (incl (F x))
        Ad id ∧
        (∀ F H, Ad F → Ad H → Ad (F ∘ H)) ∧
        (∀ F, Ad F → ∃ H, Ad H ∧ H ∘ F = id ∧ F ∘ H = id) ∧
        (∀ x y, S.Equivalent (incl x) (incl y) ↔ ∃ F, Ad F ∧ F x = y) ∧
        (∀ F, Ad F → ∀ x y, ∃ u, weakArrow S u (incl x) (incl (F x)) ∧
            weakArrow S u (incl y) (incl (F y))) ∧
        ∀ F, Ad F → ∃ u : S.Gauge,
          (∀ x, weakArrow S u (incl x) (incl (F x))) ∧
          (∀ x z, F (x+z) = F x + U u z) ∧
          (∃ e : X ≃ₜ X, ∀ x, e x = F x) ∧
          ContDiff ℝ ∞ F := one_fixed_gauge_extends_each_measured_high_pair.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedGaugeExtendsEachMeasuredHighPair
