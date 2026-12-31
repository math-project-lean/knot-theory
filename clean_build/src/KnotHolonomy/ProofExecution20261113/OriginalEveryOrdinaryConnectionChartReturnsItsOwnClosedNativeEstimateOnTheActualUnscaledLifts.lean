import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartReadsTheActualUnweightedTensorAndEveryOrderedPhysicalRow
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTranslation
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisAffineTensorSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002OrdinaryNativeBoundsAssembly
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads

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
open OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads
open OriginalASDRegularSourcePRO002OrdinaryOriginalAffineVolume
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDRegularSourcePRO002OrdinaryHomCoordinates
open OriginalASDRegularSourcePRO002OrdinaryAffineHomRead
open OriginalASDRegularSourcePRO002OrdinaryHomMetricRead
open OriginalASDRegularSourcePRO002HigherFullAxisTranslation (same_translation_returns_every_literal_ordered_derivative)
open OriginalASDMeasuredPRO002OrdinaryGivenCoordinateBounds
open OriginalASDMeasuredPRO002OrdinaryAllRankJetBounds (sameOrdinaryWord)
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open private recover_flat_read translated_direction from
  KnotHolonomy.ProofExecution20261113.OriginalOrdinaryChartReadsTheActualUnweightedTensorAndEveryOrderedPhysicalRow
set_option maxHeartbeats 1510000000
set_option maxRecDepth 178000
set_option synthInstance.maxHeartbeats 6700000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts

universe u

open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSmoothApproximation
open _root_.KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open private color_dimension from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open private measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets

private def columns : BodyHom →L[ℝ] FullRead 1 :=
  (oneReadTwelve color_dimension).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp bodyHomRead

private def rebuild : FullRead 1 →L[ℝ] BodyHom :=
  bodyHomReturn.comp (oneReadTwelve color_dimension).toContinuousLinearEquiv.toContinuousLinearMap

private theorem rebuild_columns (H : BodyHom) : rebuild (columns H) = H := by
  change bodyHomReturn (oneReadTwelve color_dimension
    ((oneReadTwelve color_dimension).symm (bodyHomRead H))) = H
  rw [LinearIsometryEquiv.apply_symm_apply, same_body_hom_return_recovers_the_whole_rank_one_map]

private theorem columns_value (H : BodyHom) :
    columns H = fullTensorCoefficients 1
      ((continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm H) := by
  apply (oneReadTwelve color_dimension).injective
  change oneReadTwelve color_dimension ((oneReadTwelve color_dimension).symm (bodyHomRead H)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply PiLp.ext
  intro r
  rw [same_body_hom_read_has_the_original_literal_coordinates, oneReadTwelve_value]
  simp only [fullTensorCoefficients, WithLp.ofLp_toLp, continuousMultilinearCurryFin1_symm_apply,
    EuclideanSpace.basisFun_apply]

private theorem on_window {W : Set (Model 4)} (ho : IsOpen W)
    {g f : Model 4 → FullRead 1} (c : Model 4)
    (he : ∀ z ∈ W, g z = f (c + z)) (w : List (Fin 4)) :
    ∀ z ∈ W, axisOrdered w g z = sameOrdinaryWord w f (c + z) := by
  have hh : ∀ l : List (Fin 4), ∀ z ∈ W,
      axisOrdered l g z = axisOrdered l (fun y => f (y - -c)) z := by
    intro l
    induction l with
    | nil =>
      intro z hz
      change g z = f (z - -c)
      rw [he z hz, sub_neg_eq_add, add_comm]
    | cons i l ih =>
      intro z hz
      have h : axisOrdered l g =ᶠ[𝓝 z] axisOrdered l (fun y => f (y - -c)) :=
        by filter_upwards [ho.mem_nhds hz] with y hy using ih y hy
      change fderiv ℝ (axisOrdered l g) z (EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ (axisOrdered l (fun y => f (y - -c))) z (EuclideanSpace.single i (1 : ℝ))
      rw [h.fderiv_eq]
  intro z hz
  rw [hh w z hz, same_translation_returns_every_literal_ordered_derivative]
  simp only [sub_neg_eq_add, add_comm z c, sameOrdinaryWord, EuclideanSpace.basisFun_apply,
    axisOrdered]


private theorem apply_smooth_matrix {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : Model 4 → F →L[ℝ] H) (U : Set (Model 4)) (v : F)
    (ha : ContDiffOn ℝ ∞ A U) : ContDiffOn ℝ ∞ (fun z => A z v) U :=
  ha.clm_apply contDiffOn_const

private theorem fixed_smooth_columns {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] FullRead 1) (h : Model 4 → F) (U : Set (Model 4))
    (hs : ContDiffOn ℝ ∞ h U) : ContDiffOn ℝ ∞ (fun z => A (h z)) U :=
  A.contDiff.comp_contDiffOn hs

theorem the_original_ordinary_tensor_and_all_smooth_core_jets_use_one_bounded_family_of_unscaled_ordered_reads :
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
    S.GeometryConditions →
    ∀ (a : P) (W K : Set V) (j : Fin (k+1)),
      let χ := extChartAt (𝓡 4) a
      let θ := fun z : V => χ a + z
      let U := AdjointTensorChartReadout.chartDomain E J a
      let q := fun z => χ.symm (θ z)
      let m := (volume : Measure V).restrict W
      let T := fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
        (continuousMultilinearCurryFin1 ℝ V ASDAdjoint.AdjointModel).symm
          (anchoredHomRead ASDAdjoint.AdjointModel a H (θ z))
      IsOpen W → IsCompact (closure W) → closure W ⊆ θ ⁻¹' U →
      IsCompact K → K ⊆ W →
      ∃ (R : List (Fin 4) → X →L[ℝ] Lp (FullRead 1) 2 m) (D : ℝ), 0 ≤ D ∧
        (∀ y : X, OrderedWeakJets W k (fun l => R l y)) ∧
        (∀ (u : S.Configuration) (H : ASDAdjoint.CovariantTensor E 1),
          ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 k (fun _ => 1) u H →
          (fun z => R [] (x u) z) =ᵐ[m] fun z => fullTensorCoefficients 1 (T H z)) ∧
        (∀ (C : Core) (y : X), y.val = embed C → ∀ᵐ z ∂m.restrict K,
          ‖CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D₀.val b (fun _ => 1)
            C.val.val j.val (q z)‖ ≤ D * ∑ l : Fin (j.val+1), ∑ a : Fin l.val → Fin 4,
              ‖R (List.ofFn a) y z‖) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientSecondCountable
  intro P
  let _ : MeasurableSpace P := borel _
  let _ : BorelSpace P := ⟨rfl⟩
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro μ g b A₀ D₀ k Core embed X x V hGeom a W K j χ θ U q m T ho hc hs hK hKW
  let L := ContinuousLinearEquiv.refl ℝ V
  let Uhat := θ ⁻¹' U
  have ht : Continuous θ := continuous_const.add continuous_id
  have hu : IsOpen Uhat := (AdjointTensorLocalOperator.chartDomain_isOpen E J a).preimage ht
  have hWU : W ⊆ Uhat := subset_closure.trans hs
  have hχ (z : V) (hz : z ∈ Uhat) : θ z ∈ χ.target := hz.1
  obtain ⟨_, hρ, hp, _⟩ :=
    same_original_metric_volume_supplies_its_actual_affine_physical_measure
      G g μ hGeom.volume a L Uhat hu hχ
  have hm := (same_original_metric_volume_supplies_its_actual_affine_physical_measure
      G g μ hGeom.volume a L W ho (fun z hz => hχ z (hWU hz))).2.2.2
  let S₁ : ASDSetup.Raw disk ν omega := { S with weight := fun _ => 1 }
  have hg : S₁.GeometryConditions :=
    ⟨hGeom.order_admissible, hGeom.metric, hGeom.volume, hGeom.ambient_smooth,
      hGeom.ambient_su2, hGeom.parallelReduction, hGeom.angular,
      hGeom.normalReference, hGeom.ends, hGeom.atlasReduction, hGeom.coverConnection⟩
  obtain ⟨_, change₀, R, _, hChange, hZero, _, hCore, hWeak, _⟩ :=
    the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S₁ hg contMDiff_const (fun _ => zero_lt_one) a L Uhat W hu ho hc hs
        Set.Subset.rfl hρ hp hm 1 k X
        (originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k)
  let ad := ASDAdjoint.AdjointModel
  let B := stdOrthonormalBasis ℝ ad
  let e := trivializationAt ad (ASDAdjoint.Fiber E) a
  let dir := fun (z : V) (i : Fin 4) =>
    mfderiv 𝓘(ℝ,V) (𝓡 4) q z (EuclideanSpace.single i (1 : ℝ))
  let literal := fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
    (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 Colors 1 =>
      B.repr (e.continuousLinearMapAt ℝ (q z)
        (H (q z) (fun t => dir z (i.1 t)))) i.2) : FullRead 1)
  let f := fun (H : ASDAdjoint.CovariantTensor E 1) (z : V) =>
    columns (anchoredHomRead ad a H z)
  have hLit (H : ASDAdjoint.CovariantTensor E 1) (z : V) (hz : z ∈ W) :
      literal H z = f H (θ z) := by
    have hz' : θ z ∈ U := hWU hz
    dsimp only [f]
    rw [columns_value]
    apply PiLp.ext
    intro i
    have hargs : (fun t : Fin 1 => dir z (i.1 t)) =
        (fun _ : Fin 1 => chartFrame a (θ z) (i.1 0)) := by
      funext t
      rw [show t = 0 from Subsingleton.elim _ _]
      exact translated_direction a z hz'.1 (i.1 0)
    have hh := same_anchored_hom_basis_read_is_the_original_tensor_coefficient
      ad a H (θ z) hz' (i.1 0)
    rw [EuclideanSpace.basisFun_apply] at hh
    dsimp only [literal, fullTensorCoefficients, WithLp.ofLp_toLp]
    rw [continuousMultilinearCurryFin1_symm_apply, hargs, hh,
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e
        (show q z ∈ e.baseSet from hz'.2)]
  let M := fun z : V => (actualHomMetricRead G g a z).comp rebuild
  have hM : ContDiffOn ℝ ∞ M U := by
    apply contDiffOn_clm_apply.mpr
    intro v
    exact (apply_smooth_matrix (F := BodyHom) (H := ActualHomMetricCoordinates)
      (actualHomMetricRead G g a) χ.target (rebuild v)
      (actualHomMetricRead_smooth G g a)).mono (show U ⊆ χ.target from fun _ hz => hz.1)
  obtain ⟨_, _, _, hCompact⟩ :=
    same_given_smooth_coordinates_bound_all_original_native_jets S 1 a j.val (FullRead 1) M hM
  obtain ⟨D,hD,hEst⟩ := hCompact (θ '' K) (hK.image ht)
    (Set.image_subset_iff.mpr (hKW.trans hWU))
  refine ⟨R,D,hD.le,hWeak,?_,?_⟩
  · intro u H hx
    let ρ := fun z => |LinearMap.det L.toLinearEquiv.toLinearMap| *
      AdjointCoordinateDensity.density G g a (θ z)
    let phys := m.withDensity (fun z => ENNReal.ofReal (ρ z))
    have hmem : ∀ᵐ z ∂phys, z ∈ W :=
      (show phys ≪ m from withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem ho.measurableSet)
    have hq : ContinuousOn q W :=
      (continuousOn_extChartAt_symm (I := 𝓡 4) a).comp ht.continuousOn
        (fun z hz => hχ z (hWU hz))
    let q' := W.piecewise q (fun _ => a)
    have hqm : Measurable q' := measurable_chart_piecewise ho hq a
    have heq : q' =ᵐ[phys] q := hmem.mono fun z hz => Set.piecewise_eq_of_mem _ _ _ hz
    have hmp : MeasurePreserving q' phys (μ.restrict (χ.source ∩ χ ⁻¹' (θ '' W))) :=
      ⟨hqm, (Measure.map_congr heq).trans hm⟩
    have hqmp : Measure.QuasiMeasurePreserving q' phys μ :=
      ⟨hqm, hmp.map_eq ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
    let native := fun p : P =>
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
        ad g p b (H p)
    have hn : (fun p : P => (x u).val.ofLp 0 p) =ᵐ[μ] native :=
      same_original_unweighted_physical_realization_has_its_actual_zero_read S 1 k u H hx
    apply recover_flat_read W ho ρ (hρ.mono hWU) (fun z hz => hp z (hWU hz))
    filter_upwards [hZero (x u), hqmp.ae hn, heq, hmem] with z hz hnz he hw
    change (x u).val.ofLp 0 (q' z) = native (q' z) at hnz
    rw [he] at hnz
    calc
      _ = literal H z := hz.trans ((congrArg (change₀ z) hnz).trans (hChange z hw H))
      _ = f H (θ z) := hLit H z hw
      _ = _ := columns_value _
  · intro C y hy
    let H := C.val.val
    have hof : ContDiffOn ℝ ∞ (fun z : Model 4 => (anchoredHomRead ad a H z : BodyHom)) U :=
      original_smooth_rank_one_tensor_has_its_smooth_anchored_hom_read ad a H C.val.property.1
    have hf : ContDiffOn ℝ ∞ (f H) U := by
      exact fixed_smooth_columns (F := BodyHom) columns (anchoredHomRead ad a H) U hof
    have hb := hEst ⟨H,C.val.property.1⟩ (f H) hf (by
      intro z hz
      change _ = actualHomMetricRead G g a z (rebuild (columns (anchoredHomRead ad a H z)))
      rw [rebuild_columns]
      exact same_original_rank_one_metric_read_has_its_actual_hom_formula G E J g a H z hz)
    have ha : ∀ᵐ z ∂m, ∀ (l : Fin (j.val+1)) (w : Fin l.val → Fin 4),
        R (List.ofFn w) y z = sameOrdinaryWord (List.ofFn w) (f H) (θ z) := by
      refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun w => ?_
      have hl : (List.ofFn w).length ≤ k := by
        rw [List.length_ofFn]
        exact (Nat.le_of_lt_succ l.isLt).trans (Nat.le_of_lt_succ j.isLt)
      filter_upwards [(hCore C y hy).2 (List.ofFn w) hl,
        ae_restrict_mem ho.measurableSet] with z hz hw
      exact hz.trans (on_window ho (χ a) (hLit H) (List.ofFn w) z hw)
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem hK.measurableSet] with z hz hk
    refine (hb (θ z) ⟨z,hk,rfl⟩).trans (le_of_eq ?_)
    apply congrArg (fun r : ℝ => D * r)
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun w _ => ?_
    exact congrArg norm (hz l w).symm

end KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryConnectionChartReturnsItsOwnClosedNativeEstimateOnTheActualUnscaledLifts
