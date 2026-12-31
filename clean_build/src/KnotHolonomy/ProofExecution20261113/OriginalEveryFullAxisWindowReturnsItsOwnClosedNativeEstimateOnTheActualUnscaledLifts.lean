import KnotHolonomy.ProofExecution20261113.OriginalBranchedChartReadsTheActualUnweightedTensorOnTheFullAxisBall
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherUniformFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisCompletedReadSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots (fullTensorCoefficients)
open OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
open OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open private adaptedTargetOnWindow from
  KnotHolonomy.ProofExecution20261113.OriginalBranchedChartReadsTheActualUnweightedTensorOnTheFullAxisBall
set_option maxHeartbeats 1500000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

universe u

theorem the_original_full_cover_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let k := S.order - 1
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A₀ D₀ 1 k
    let embed := ASDDomains.jetMap E J S.atlas g μ A₀ D₀ 1 k
    let X := originalNativeSobolevSubmodule S 1 k
    let x := fun a : S.Configuration => (⟨a.val, by
      change a.val ∈ (X : Set (ASDDomains.JetSpace μ 1 k))
      rw [show (X : Set (ASDDomains.JetSpace μ 1 k)) = _ from
        originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k]
      exact a.property⟩ : X)
    let V := Model 4
    S.GeometryConditions → 0 < ν →
    ∀ (s : Completion.Surface disk) (W K : Set V) (j : Fin (k+1)) (q : V → P),
      let C := S.atlas.charts s
      let U := ASDGeometry.uniformizingSource G ν C.chart
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let m := (volume : Measure V).restrict W
      let T := fun (H : ASDAdjoint.CovariantTensor E 1) =>
        originalActualOffAxisCoverTensor E J C 1 H
      IsOpen W → IsCompact (closure W) → closure W ⊆ U →
      IsCompact K → K ⊆ W →
      (∀ᵐ z ∂m, ∃ h : z ∈ Off, q z = ASDAdjoint.coverPoint ν C.chart ⟨z,h⟩) →
      ∃ (R : List (Fin 4) → X →L[ℝ] Lp (FullRead 1) 2 m) (D : ℝ), 0 ≤ D ∧
        (∀ y : X, OrderedWeakJets W k (fun l => R l y)) ∧
        (∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
          (fun z => R [] (x u) z) =ᵐ[m] fun z => fullTensorCoefficients 1 (T H z)) ∧
        (∀ (C : Core) (y : X), y.val = embed C → ∀ᵐ z ∂m.restrict K,
          ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D₀.val b (fun _ => 1)
            C.val.val j.val (q z)‖ ≤ D * ∑ l : Fin (j.val+1), ∑ a : Fin l.val → Fin 4,
              ‖R (List.ofFn a) y z‖) := by
  classical
  intro Knot disk ν omega S G P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  let _ : MeasurableSpace P := borel P
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g b A₀ D₀ k Core embed X x V hGeom hν s W K j q C U Off m T
    hW hCompact hWU hK hKW hq
  let _ : BorelSpace P := ⟨rfl⟩
  have hSub : W ⊆ U := subset_closure.trans hWU
  obtain ⟨q₀,hTarget⟩ := adaptedTargetOnWindow S s W hWU
  have hX := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  obtain ⟨_,_,R,_,hCore,hWeak,hZero,_⟩ :=
    OriginalASDCompletedNativeTensorsHaveTheirActualFiniteFullCoverWeakCoordinateJets.the_same_completed_native_tensor_has_all_bounded_ordered_full_cover_weak_jets
      S hν hGeom s q₀ 1 k W hW hCompact hWU hTarget X hX
  obtain ⟨B,gc,coords,hBC,hgc,hCoords,hOps⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  obtain ⟨D,hD,_,hPoint⟩ :=
    (Classical.choose_spec (hOps 1 j.val)).2.2 K hK (hKW.trans hSub)
  refine ⟨R,D,hD.le,fun y => hWeak y,?_,?_⟩
  · intro u H hu
    have hn :=
      OriginalASDRegularSourcePRO002HigherOriginalBracketRows.same_original_unweighted_physical_realization_has_its_actual_zero_read
        S 1 k u H hu
    apply same_original_full_cover_weighted_zero_read_equality_is_flat_equality
      S hν s W hW hSub (fun z => R [] (x u) z) (fun z => fullTensorCoefficients 1 (T H z))
    filter_upwards [hZero (x u) H hn.symm] with z hz
    refine hz.trans ?_
    apply PiLp.ext
    intro i
    exact congrArg (fun a => (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr a i.2)
      (original_actual_off_axis_cover_tensor_full_value E J C 1 H z
        (fun l => EuclideanSpace.single (i.1 l) (1 : ℝ))).symm
  · intro c y hy
    let theta := originalOrbifoldTensorLift E C 1 c.val.val (c.property s)
    have hs : ContDiffOn ℝ ∞ theta U :=
      original_orbifold_tensor_lift_smooth E C 1 c.val.val (c.property s)
    have hv := original_orbifold_tensor_lift_value E C 1 c.val.val (c.property s)
    have hr := hCore c y hy theta hs hv
    have he : (coords 1) ∘ theta = fun z => fullTensorCoefficients 1 (theta z) := by
      funext z
      apply PiLp.ext
      intro i
      exact hCoords 1 (theta z) i
    let deriv := fun (i : Fin 4) (f : V → FullRead 1) (z : V) =>
      fderiv ℝ f z (EuclideanSpace.single i (1 : ℝ))
    have hall : ∀ᵐ z ∂m, ∀ (l : Fin (j.val+1)) (a : Fin l.val → Fin 4),
        R (List.ofFn a) y z =
          List.foldr deriv (fun w => fullTensorCoefficients 1 (theta w)) (List.ofFn a) z := by
      refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun a => ?_
      exact hr (List.ofFn a) (by
        rw [List.length_ofFn]
        exact (Nat.le_of_lt_succ l.isLt).trans (Nat.le_of_lt_succ j.isLt))
    filter_upwards [ae_restrict_of_ae hq, ae_restrict_of_ae hall,
      ae_restrict_mem hK.measurableSet] with z hz hread hzK
    obtain ⟨hoff,hzq⟩ := hz
    have hp := hPoint c.val.val c.val.property.1 theta hs hv ⟨z,hoff⟩ hzK
    rw [he] at hp
    rw [hzq]
    refine le_trans hp (le_of_eq ?_)
    apply congrArg (fun d : ℝ => D * d)
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (fun v : FullRead 1 => ‖v‖) (hread l a).symm

end KnotHolonomy.ProofExecution20261113.OriginalEveryFullAxisWindowReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
