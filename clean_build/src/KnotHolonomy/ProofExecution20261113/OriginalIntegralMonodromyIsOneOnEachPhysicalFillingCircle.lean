import KnotHolonomy.ProofExecution20261113.OriginalIntegralMeridianFunctionalExtendsByPhysicalExcision
import KnotHolonomy.Topology.CircleFundamentalGroup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Topology
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.ProofExecution20261021
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualContractibleRelativeBoundary Task0304ActualSmallRelativeComparison
open Task0304ActualGlobalMeridianMonodromy
open private actual_boundary_naturality from
  KnotHolonomy.ProofExecution20261021.Task0304ActualGlobalMeridianFunctional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13600000
set_option maxRecDepth 12500
open KnotHolonomy.ProofExecution20261113.OriginalIntegralMeridianFunctionalExtendsByPhysicalExcision
open KnotHolonomy.Topology.CircleFundamentalGroup
open Task0304ActualLocalMeridianFunctional
open private liftedCircleFunctional_positive liftedPositiveLoop liftedCircleBase from
  KnotHolonomy.ProofExecution20261021.Task0304ActualLocalMeridianFunctional
set_option maxHeartbeats 17400000

namespace KnotHolonomy.ProofExecution20261113.OriginalIntegralMonodromyIsOneOnEachPhysicalFillingCircle

private theorem same_pointwise_loop_class {Y : Type} [TopologicalSpace Y]
    {x y : Y} (p : Path x x) (q : Path y y) (h : ∀ t, p t = q t) :
    loopClassZ p = loopClassZ q := by
  have he : x = y := p.source.symm.trans ((h 0).trans q.source)
  subst y
  have hp : p = q := by
    apply Path.ext
    exact funext h
  rw [hp]

theorem the_actual_loop_projecting_to_one_turn_and_bounding_in_the_other_open_set_has_an_integral_character_taking_value_one :
  ∀ (X : Type) [TopologicalSpace X] [ContractibleSpace X] (U A : Set X),
    IsOpen U → IsOpen A → U ∪ A = Set.univ →
    ∀ (Y : Type) [TopologicalSpace Y] (e : C(Y, ↥A)) (y : Y) (m : Path y y)
      (x : ↥(actualIntersectionInU X U A)) (γ : Path x x)
      (F : C(↥(actualIntersectionInU X U A), Circle)),
      (∀ t, (γ t).val.val = (e (m t)).val) →
      (∀ t, F (γ t) = positiveLoop t) →
      (γ.map (continuous_subtype_val : Continuous (fun p : ↥(actualIntersectionInU X U A) => p.val))).Homotopic
        (Path.refl x.val) →
      ∃ φ : FundamentalGroup Y y →* Multiplicative ℤ,
        (φ (FundamentalGroup.fromPath ⟦m⟧)).toAdd = 1 := by
  intro X _ _ U A hU hA hcover Y _ e y m x γ F he hF hfill
  let I := actualIntersectionInU X U A
  let i : C(↥I, ↥U) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(↥I, ↥A) := ⟨fun p => ⟨p.val.val, p.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let f : C(↥I, ULift.{0} Circle) :=
    ⟨fun p => ULift.up (F p), continuous_uliftUp.comp F.continuous⟩
  let L : H1Z ↥I →ₗ[ℤ] ℤ :=
    liftedCircleFunctional.{0}.comp (H1ZFunctor.map (TopCat.ofHom f)).hom
  have hL : L (loopClassZ γ) = 1 := by
    have hc : loopClassZ (γ.map f.continuous) = loopClassZ liftedPositiveLoop.{0} := by
      apply same_pointwise_loop_class
      intro t
      apply ULift.ext
      exact hF t
    unfold L
    rw [LinearMap.comp_apply, loopClassZ_map f γ, hc]
    exact liftedCircleFunctional_positive.{0}
  have hzero : (H1ZFunctor.map (actualSubsetInclusion ↥U I)).hom (loopClassZ γ) = 0 := by
    exact (loopClassZ_map i γ).trans ((loopClassZ_homotopic hfill).trans (loopClassZ_refl x.val))
  obtain ⟨M, hM⟩ :=
    any_integral_overlap_functional_extends_to_the_complement_on_all_cycles_bounding_in_the_other_open_set
      X U A hU hA hcover L
  have hc : loopClassZ (γ.map j.continuous) = loopClassZ (m.map e.continuous) :=
    same_pointwise_loop_class _ _ (fun t => Subtype.ext (he t))
  have hj : (H1ZFunctor.map (actualIntersectionToA X U A)).hom (loopClassZ γ) =
      (H1ZFunctor.map (TopCat.ofHom e)).hom (loopClassZ m) :=
    (loopClassZ_map j γ).trans (hc.trans (loopClassZ_map e m).symm)
  refine ⟨integerMonodromy (M.comp (H1ZFunctor.map (TopCat.ofHom e)).hom) y, ?_⟩
  rw [integerMonodromy_loop, LinearMap.comp_apply, ← hj, hM _ hzero, hL]

end KnotHolonomy.ProofExecution20261113.OriginalIntegralMonodromyIsOneOnEachPhysicalFillingCircle
