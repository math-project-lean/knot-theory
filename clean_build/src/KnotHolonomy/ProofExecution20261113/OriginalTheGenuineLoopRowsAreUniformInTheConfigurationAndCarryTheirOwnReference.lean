import KnotHolonomy.ProofExecution20261113.OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity
import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction


open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
set_option maxHeartbeats 66000000
set_option maxRecDepth 61000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheGenuineLoopRowsAreUniformInTheConfigurationAndCarryTheirOwnReference

universe u

private theorem coordinate_velocity
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (a : M) (γ : ℝ → M) (t : ℝ) (v : Model 4)
    (hc : ContinuousAt γ t)
    (hs : γ t ∈ (extChartAt (𝓡 4) a).source)
    (hv : HasDerivAt (fun s => extChartAt (𝓡 4) a (γ s)) v t) :
    let χ := extChartAt (𝓡 4) a
    let z := χ (γ t)
    (∑ j : Fin 4, v j • chartFrame a z j) =
      tangentSpaceCast (𝓡 4) (γ t) (χ.symm z) (realCurveTangent (𝓡 4) γ t) := by
  intro χ z
  let δ : ℝ → Model 4 := χ ∘ γ
  have ht : z ∈ χ.target := χ.map_source hs
  have hδ : HasDerivAt δ v t := hv
  have hinv : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := a) z ht).mdifferentiableAt
      ((isOpen_extChartAt_target a).mem_nhds ht)
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) δ t :=
    hδ.differentiableAt.mdifferentiableAt
  have hnear : χ.symm ∘ δ =ᶠ[𝓝 t] γ := by
    have hsrc : ∀ᶠ s in 𝓝 t, γ s ∈ χ.source :=
      hc.eventually_mem ((isOpen_extChartAt_source a).mem_nhds hs)
    filter_upwards [hsrc] with s h
    exact χ.left_inv h
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (χ.symm ∘ δ) t =
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) δ t) :=
    mfderiv_comp t hinv hdiff
  have heq := hnear.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 4)
  rw [hcomp] at heq
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have hchain :
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) δ t e) =
      tangentSpaceCast (𝓡 4) (γ t) (χ.symm z) (realCurveTangent (𝓡 4) γ t) :=
    congrArg (fun L => L e) heq
  have hvel : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Model 4) δ t e =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v := by
    rw [mfderiv_eq_fderiv]
    exact hδ.deriv
  rw [hvel] at hchain
  have hb := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at hb
  have hm := congrArg (fun w =>
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)) hb
  simp only [map_sum, map_smul] at hm
  exact hm.trans hchain

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

private theorem same_fiber_reading
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    letI := S.completion.ambientCharts
    ∀ (A : ActualCore S) (p q : P S) (_hp : p = q)
      (w : TangentSpace (𝓡 4) p) (u : TangentSpace (𝓡 4) q),
      w = tangentSpaceCast (𝓡 4) q p u →
      normalizedActualAdjointFrame S.bundle X.frameChart p (A.val.val p ![w]) =
        normalizedActualAdjointFrame S.bundle X.frameChart q (A.val.val q ![u]) := by
  let := S.completion.ambientCharts
  intro A p q hp w u hw
  subst p
  have he : w = u := hw
  subst w
  rfl

private theorem change_ordinary_frame
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    letI := S.completion.ambientCharts
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    ∀ (a p q : P S) (_hp : p = q),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      p ∈ T.baseSet →
      ∀ (w : TangentSpace (𝓡 4) p) (u : TangentSpace (𝓡 4) q),
      w = tangentSpaceCast (𝓡 4) q p u →
      ∀ (F : S.Configuration → V) (B : ℝ),
        (∀ A : ActualCore S, F (actualCoreOf S A) =
          T.continuousLinearMapAt ℝ p (A.val.val p ![w])) →
        (∀ x y, ‖F x - F y‖ ≤ B * dist x y) →
        ∃ g : S.Configuration → V,
          (∀ A : ActualCore S, g (actualCoreOf S A) =
            normalizedActualAdjointFrame E X.frameChart q (A.val.val q ![u])) ∧
          ∀ x y, ‖g x - g y‖ ≤ B * dist x y := by
  let := S.completion.ambientCharts
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  intro a p q hp T hbase w u hw F B hF hB
  let R := AdjointUnitaryFrame.frameIsometry E J a p hbase
  let U := normalizedActualAdjointFrame E X.frameChart p
  have hR : ∀ b : ASDAdjoint.Fiber E p, T.continuousLinearMapAt ℝ p b = R b := by
    intro b
    exact T.continuousLinearMapAt_apply_of_mem ℝ hbase b
  let g := fun x => U (R.symm (F x))
  refine ⟨g, ?_, ?_⟩
  · intro A
    change U (R.symm (F (actualCoreOf S A))) = _
    rw [hF A, hR, R.symm_apply_apply]
    exact same_fiber_reading S X A p q hp w u hw
  · intro x y
    change ‖U (R.symm (F x)) - U (R.symm (F y))‖ ≤ _
    rw [← map_sub, U.norm_map, ← map_sub, R.symm.norm_map]
    exact hB x y

private theorem ordinary_window
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (hgeom : S.GeometryConditions) (a : P S) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let χ := extChartAt (𝓡 4) a
    ∃ (W : Set (P S)) (C : ℝ),
      IsOpen W ∧ a ∈ W ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ χ W ∧
      0 ≤ C ∧
      ∀ (γ : ℝ → P S) (t : ℝ), ContinuousAt γ t → γ t ∈ W →
        ∀ v : Model 4, HasDerivAt (fun s => χ (γ s)) v t →
        ∃ g : S.Configuration → V,
          (∀ A : ActualCore S, g (actualCoreOf S A) =
            normalizedActualAdjointFrame S.bundle X.frameChart (γ t)
              (A.val.val (γ t) ![realCurveTangent (𝓡 4) γ t])) ∧
          ∀ x x', ‖g x - g x'‖ ≤ (C * ∑ j : Fin 4, ‖v j‖) * dist x x' := by
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro χ
  let E := S.bundle
  let J := S.adjoint
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  let T := trivializationAt V (ASDAdjoint.Fiber E) a
  let O := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
  have hs : a ∈ χ.source := mem_extChartAt_source a
  have ho : IsOpen O :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := 𝓡 4) a) T.open_baseSet
  have ha : χ a ∈ O := by
    refine ⟨χ.map_source hs, ?_⟩
    change χ.symm (χ a) ∈ T.baseSet
    rw [χ.left_inv hs]
    exact mem_baseSet_trivializationAt _ _ a
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  obtain ⟨D, C, f, hD, hc, hsub, hC, _, _, _, hread⟩ :=
    every_actual_smooth_core_reading_on_the_open_window_is_the_continuous_representative_in_each_tangent_direction
      S hgeom a R hR hball
  let W := χ.source ∩ (χ ⁻¹' D)
  have hsource : IsOpen χ.source := isOpen_extChartAt_source a
  have hopen : IsOpen W :=
    (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage hsource hD
  have hchart : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ χ χ.source := by
    unfold χ
    rw [extChartAt_source]
    exact
      (contMDiffOn_extChartAt (I := 𝓡 4) (x := a) (n := ∞))
  refine ⟨W, C, hopen, ⟨hs, hc⟩, hchart.mono inter_subset_left, hC, ?_⟩
  intro γ t hγ ht v hv
  let z := χ (γ t)
  have hz : z ∈ D := ht.2
  have hzo : z ∈ O := hball (Metric.ball_subset_closedBall (hsub hz))
  have hbase : χ.symm z ∈ T.baseSet := hzo.2
  have hid : χ.symm z = γ t := χ.left_inv ht.1
  let w := ∑ j : Fin 4, v j • chartFrame a z j
  let u := realCurveTangent (𝓡 4) γ t
  have hw : w = tangentSpaceCast (𝓡 4) (γ t) (χ.symm z) u :=
    coordinate_velocity a γ t v hγ ht.1 hv
  let F := fun x => ∑ j : Fin 4, v j • f x z j
  let B := C * ∑ j : Fin 4, ‖v j‖
  have hcore : ∀ A : ActualCore S, F (actualCoreOf S A) =
      T.continuousLinearMapAt ℝ (χ.symm z) (A.val.val (χ.symm z) ![w]) :=
    (hread z hz v).1
  have hbound : ∀ x y, ‖F x - F y‖ ≤ B * dist x y :=
    (hread z hz v).2
  exact change_ordinary_frame S X a (χ.symm z) (γ t) hid hbase w u hw F B hcore hbound

private theorem normalized_local_estimates
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (hgeom : S.GeometryConditions) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    let u := fun (y : Y) => realCurveTangent (𝓡 4) (γ y) (τ y)
    let U := normalizedActualAdjointFrame S.bundle X.frameChart
    let read := fun (a : ActualCore S) (y : Y) => U (q y) (a.val.val (q y) ![u y])
    ∀ p ∈ originalWholeLoopImage S X,
      ∃ (W : Set (P S)) (H : P S → Model 4) (C : ℝ), IsOpen W ∧ p ∈ W ∧
        ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ H W ∧ 0 ≤ C ∧
        ∀ y : Y, q y ∈ W → ∀ v : Model 4,
          HasDerivAt (fun s => H (γ y s)) v (τ y) →
          ∃ g : S.Configuration → V,
            (∀ a, g (actualCoreOf S a) = read a y) ∧
            ∀ x x', ‖g x - g x'‖ ≤ (C * ∑ j : Fin 4, ‖v j‖) * dist x x' := by
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro I₀ Y τ c γ q u U read p _
  obtain ⟨W, C, hopen, hp, hchart, hC, hlocal⟩ :=
    ordinary_window S X hgeom p
  refine ⟨W, extChartAt (𝓡 4) p, C, hopen, hp, hchart, hC, ?_⟩
  intro y hy v hv
  have hγ : Continuous (γ y) :=
    (X.smoothSlices y.2.1 (c y.1.val)).continuous
  exact hlocal (γ y) (τ y) hγ.continuousAt hy v hv

theorem the_actual_approximating_cut_columns_converge_to_the_unique_velocity_readings_with_the_same_native_reference :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    let u := fun (y : Y) => realCurveTangent (𝓡 4) (γ y) (τ y)
    let U := normalizedActualAdjointFrame E X.frameChart
    let read := fun (a : ActualCore S) (y : Y) => U (q y) (a.val.val (q y) ![u y])
    S.GeometryConditions →
    ∃ (r : Y → V) (F : Y → S.Configuration → V),
      (∀ y, q y ∈ complementFrameDomain E X.frameChart ∧
        ∀ T : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J T →
          let B := fun p => U p (T p)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ B (q y) ∧
          mvfderiv (𝓡 4) B (q y) (u y) + bracket (r y) (B (q y)) =
            U (q y) (S.nativeAdjoint.val T (q y) (u y))) ∧
      (∀ y, Continuous (F y) ∧
        (∀ a : ActualCore S, F y (actualCoreOf S a) = read a y) ∧
        ∀ g : S.Configuration → V, Continuous g →
          (∀ a : ActualCore S, g (actualCoreOf S a) = read a y) → g = F y) ∧
      ∀ (x : ℕ → S.Configuration) (a : ℕ → ActualCore S)
        (A : ℕ → ASDConfiguration.SmoothSU2Connection E),
        (∀ n, (A n).val.val = coreConnection S (a n)) →
        Tendsto (fun n => dist (actualCoreOf S (a n)) (x n)) atTop (𝓝 0) →
        ∃ L : ℕ → Y → Matrix2,
          (∀ n y, ∀ χ : P S → ℝ,
            (∀ k, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ k)) →
            χ =ᶠ[𝓝 (q y)] (fun _ => 1) →
            cutColumnMatrix E X.frameChart χ (A n) (q y) (u y) = L n y) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y,
            ‖L n y - ASDAdjoint.modelMatrix (r y + F y (x n))‖ < ε := by
  classical
  intro Knot disk ν omega S X
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro I₀ Y τ c γ q u U read hgeom
  have hwhole : ∀ y, q y ∈ originalWholeLoopImage S X := by
    intro y
    apply mem_iUnion.mpr
    refine ⟨y.2.1, ?_⟩
    exact ⟨(y.1.val, τ y), ⟨y.1.property, y.2.2.property⟩, rfl⟩
  have href := fun y : Y =>
    the_actual_normalized_adjoint_section_differentiates_by_the_very_reference_read_by_all_loop_columns
      S X (q y) (hwhole y)
  choose r hr using (fun y : Y => (href y).2 (u y))
  obtain ⟨C, F, hC, hF, hcore, huniq, hmatrix⟩ :=
    compatible_local_core_estimates_have_one_uniform_extension_along_all_velocities_of_the_actual_atom
      S X read (normalized_local_estimates S X hgeom)
  refine ⟨r, F, ?_, ?_, ?_⟩
  · intro y
    exact ⟨(href y).1, (hr y).1⟩
  · intro y
    have hLip : LipschitzWith ⟨C, hC⟩ (F y) := by
      apply LipschitzWith.of_dist_le_mul
      intro x x'
      rw [dist_eq_norm]
      exact hF y x x'
    exact ⟨hLip.continuous, hcore y, huniq y⟩
  · intro x a A hA hx
    let L := fun (n : ℕ) (y : Y) => ASDAdjoint.modelMatrix (r y + read (a n) y)
    refine ⟨L, ?_, ?_⟩
    · intro n y χ hχ hnear
      exact ((hr y).2 χ ⟨hχ, hnear⟩).2 (a n) (A n) (hA n)
    · exact hmatrix x a hx r

end KnotHolonomy.ProofExecution20261113.OriginalTheGenuineLoopRowsAreUniformInTheConfigurationAndCarryTheirOwnReference
