import KnotHolonomy.FullContracts20261013.ASDSetup

import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm

import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCompactModelDefect

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAtlasFredholmAssembly

import KnotHolonomy.ProofExecution20261113.OriginalFullAxisOverlapRellich

import KnotHolonomy.ProofExecution20261113.OriginalASDCutoffCommutatorRealization

import KnotHolonomy.ProofExecution20261113.OriginalAxisASDWeakAdjointDomain

import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedCarrierEquivalences

import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalAdjointAndHigherBodyGraph

import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel

import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay

import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Topology.Constructions

import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness



import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmAtlasFoundation

noncomputable section

open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 4500000

set_option debug.skipKernelTC false



namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm



universe u v



/-!

Actual constructions for corrected contract r2. The previous contract's

obstruction candidates remain preserved in temp/LAST_LOCAL_CANDIDATE.lean.

The required public ASD theorem is still under construction.

-/



section ActualOrbifoldCoreLift



set_option backward.isDefEq.respectTransparency false



theorem actual_normal_projection_zero_iff (z : Model 4) :

    ASDGeometry.normalProjection z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by

  rw [actual_normal_projection_coordinates]

  constructor

  · intro h

    exact ⟨congrArg (fun w : Model 2 => w 0) h,

      congrArg (fun w : Model 2 => w 1) h⟩

  · rintro ⟨h₂, h₃⟩

    ext i

    fin_cases i <;> simp [h₂, h₃]



theorem actual_normal_uniformizing_coordinates_normal (n : ℕ) (z : Model 4) :

    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z) =

      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n

        (ASDGeometry.normalProjection z) := by

  ext i

  fin_cases i <;>

    simp [ASDGeometry.normalUniformizingCoordinates, ASDGeometry.normalProjection,

      ASDGeometry.normalInclusion, ASDGeometry.tangentialProjection,

      ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_left]



/-- The deleted set is the literal original normal plane. The argument also

applies at the origin and does not assume a smooth base cover there. -/

theorem actual_normal_cover_zero_iff (n : ℕ) (z : Model 2) :

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n z = 0 ↔ z = 0 := by

  constructor

  · intro h

    apply norm_eq_zero.mp

    rw [← KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm n z,

      h, norm_zero]

  · rintro rfl

    simp [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap]



theorem actual_normal_plane_complement_dense :

    Dense {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} := by

  let N := ASDGeometry.normalProjection.toLinearMap.ker

  have hproper : N ≠ ⊤ := by

    intro hN

    have he : EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈ N := by

      rw [hN]

      trivial

    have hn : ASDGeometry.normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := he

    have h := congrArg (fun w : Model 2 => w 0) hn

    norm_num [ASDGeometry.normalProjection, ContinuousLinearMap.smulRight_apply,

      EuclideanSpace.inner_single_left] at h

  have hempty : interior (N : Set (Model 4)) = ∅ := by

    by_contra h

    exact hproper (N.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))

  change Dense ((N : Set (Model 4))ᶜ)

  exact interior_eq_empty_iff_dense_compl.mp hempty



variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}



theorem actual_off_axis_source_eq (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :

    ASDAdjoint.OffAxisSource (G := G) n C =

      ASDGeometry.uniformizingSource G n C ∩

        {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} := by

  ext z

  change (z ∈ ASDGeometry.uniformizingSource G n C ∧

    ASDGeometry.uniformizingMap G n C z ∉ range (Completion.surfaceMap d)) ↔ _

  constructor

  · rintro ⟨hz, hn⟩

    refine ⟨hz, ?_⟩

    intro hzero

    apply hn

    apply (C.surface_iff _ hz).mpr

    apply (actual_normal_projection_zero_iff _).mp

    rw [actual_normal_uniformizing_coordinates_normal, hzero]

    exact (actual_normal_cover_zero_iff n 0).mpr rfl

  · rintro ⟨hz, hn⟩

    refine ⟨hz, ?_⟩

    intro hsurface

    apply hn

    apply (actual_normal_cover_zero_iff n _).mp

    rw [← actual_normal_uniformizing_coordinates_normal]

    exact (actual_normal_projection_zero_iff _).mpr ((C.surface_iff _ hz).mp hsurface)



/-- The original off-axis part is dense in the full uniformizing source,

including its actual surface points. -/

theorem actual_full_source_subset_closure_off_axis (n : ℕ)

    (C : ASDGeometry.AdaptedNormalChart G) :

    ASDGeometry.uniformizingSource G n C ⊆

      closure (ASDAdjoint.OffAxisSource (G := G) n C) := by

  rw [actual_off_axis_source_eq]

  exact actual_normal_plane_complement_dense.open_subset_closure_inter

    (ASDGeometry.uniformizingSource_isOpen G n C)



variable (E : ASDSectors.FramedSU2Bundle.{u} d G)

  {n : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E n omega)



/-- Equality of actual physical pullbacks fixes the smooth tensor on the whole

cover source. No independent choice of axis values remains. -/

theorem actual_orbifold_tensor_lift_unique (degree : ℕ)

    (T : ASDAdjoint.CovariantTensor E degree)

    {f g : Model 4 → ContinuousMultilinearMap ℝ

      (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel}

    (hf : ContinuousOn f (ASDGeometry.uniformizingSource G n C.chart))

    (hg : ContinuousOn g (ASDGeometry.uniformizingSource G n C.chart))

    (hfval : ∀ (z : ASDAdjoint.OffAxisSource (G := G) n C.chart) v,

      f z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint n C.chart z)

        (fun i => ASDAdjoint.coverTangent n C.chart z (v i))))

    (hgval : ∀ (z : ASDAdjoint.OffAxisSource (G := G) n C.chart) v,

      g z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint n C.chart z)

        (fun i => ASDAdjoint.coverTangent n C.chart z (v i)))) :

    Set.EqOn f g (ASDGeometry.uniformizingSource G n C.chart) := by

  have heq : Set.EqOn f g (ASDAdjoint.OffAxisSource (G := G) n C.chart) := by

    intro z hz

    apply ContinuousMultilinearMap.ext

    intro v

    exact (hfval ⟨z, hz⟩ v).trans (hgval ⟨z, hz⟩ v).symm

  exact heq.of_subset_closure hf hg (fun _ hz => hz.1)

    (actual_full_source_subset_closure_off_axis n C.chart)



/-- A selected representative is used only together with its literal physical

values. Uniqueness above makes its restriction to the source independent of the

existential witness. -/

def originalOrbifoldTensorLift (degree : ℕ) (T : ASDAdjoint.CovariantTensor E degree)

    (h : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T) :

    Model 4 → ContinuousMultilinearMap ℝ

      (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel := h.choose



theorem original_orbifold_tensor_lift_smooth (degree : ℕ)

    (T : ASDAdjoint.CovariantTensor E degree)

    (h : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T) :

    ContDiffOn ℝ ∞ (originalOrbifoldTensorLift E C degree T h)

      (ASDGeometry.uniformizingSource G n C.chart) := h.choose_spec.1



theorem original_orbifold_tensor_lift_value (degree : ℕ)

    (T : ASDAdjoint.CovariantTensor E degree)

    (h : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T)

    (z : ASDAdjoint.OffAxisSource (G := G) n C.chart) (v : Fin degree → Model 4) :

    originalOrbifoldTensorLift E C degree T h z.val v =

      C.fiberIsometry z (T (ASDAdjoint.coverPoint n C.chart z)

        (fun i => ASDAdjoint.coverTangent n C.chart z (v i))) := h.choose_spec.2.1 z v



theorem original_orbifold_tensor_lift_deck (degree : ℕ)

    (T : ASDAdjoint.CovariantTensor E degree)

    (h : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T)

    (k : ℤ) (z : Model 4) (hz : z ∈ ASDGeometry.uniformizingSource G n C.chart)

    (v : Fin degree → Model 4) :

    originalOrbifoldTensorLift E C degree T h (ASDAdjoint.deckCoordinates n k z)

      (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates n k) z (v i)) =

        C.isotropy k (originalOrbifoldTensorLift E C degree T h z v) :=

  h.choose_spec.2.2 k z hz v



theorem actual_orbifold_tensor_smooth_zero (degree : ℕ) :

    ASDAdjoint.OrbifoldSmoothTensorInChart E C degree 0 := by

  refine ⟨0, contDiffOn_const, ?_, ?_⟩ <;> intros <;> simp



theorem actual_orbifold_tensor_smooth_add (degree : ℕ)

    (T S : ASDAdjoint.CovariantTensor E degree)

    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T)

    (hS : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree S) :

    ASDAdjoint.OrbifoldSmoothTensorInChart E C degree (T + S) := by

  refine ⟨fun z => originalOrbifoldTensorLift E C degree T hT z +

      originalOrbifoldTensorLift E C degree S hS z,

    (original_orbifold_tensor_lift_smooth E C degree T hT).add

      (original_orbifold_tensor_lift_smooth E C degree S hS), ?_, ?_⟩

  · intro z v

    simp only [_root_.add_apply,

      original_orbifold_tensor_lift_value, Pi.add_apply, map_add]

  · intro k z hz v

    simp only [_root_.add_apply,

      original_orbifold_tensor_lift_deck E C degree T hT k z hz,

      original_orbifold_tensor_lift_deck E C degree S hS k z hz, map_add]



theorem actual_orbifold_tensor_smooth_smul (degree : ℕ) (r : ℝ)

    (T : ASDAdjoint.CovariantTensor E degree)

    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T) :

    ASDAdjoint.OrbifoldSmoothTensorInChart E C degree (r • T) := by

  refine ⟨fun z => r • originalOrbifoldTensorLift E C degree T hT z,

    (original_orbifold_tensor_lift_smooth E C degree T hT).const_smul r, ?_, ?_⟩

  · intro z v

    simp only [_root_.smul_apply,

      original_orbifold_tensor_lift_value, Pi.smul_apply, map_smul]

  · intro k z hz v

    simp only [_root_.smul_apply,

      original_orbifold_tensor_lift_deck E C degree T hT k z hz, map_smul]



theorem original_orbifold_tensor_lift_add (degree : ℕ)

    (T S : ASDAdjoint.CovariantTensor E degree)

    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T)

    (hS : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree S)

    (hTS : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree (T + S)) :

    Set.EqOn (originalOrbifoldTensorLift E C degree (T + S) hTS)

      (fun z => originalOrbifoldTensorLift E C degree T hT z +

        originalOrbifoldTensorLift E C degree S hS z)

      (ASDGeometry.uniformizingSource G n C.chart) := by

  apply actual_orbifold_tensor_lift_unique E C degree (T + S)

  · exact (original_orbifold_tensor_lift_smooth E C degree (T + S) hTS).continuousOn

  · exact ((original_orbifold_tensor_lift_smooth E C degree T hT).add

      (original_orbifold_tensor_lift_smooth E C degree S hS)).continuousOn

  · exact original_orbifold_tensor_lift_value E C degree (T + S) hTS

  · intro z v

    simp only [_root_.add_apply,

      original_orbifold_tensor_lift_value, Pi.add_apply, map_add]



theorem original_orbifold_tensor_lift_smul (degree : ℕ) (r : ℝ)

    (T : ASDAdjoint.CovariantTensor E degree)

    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree T)

    (hrT : ASDAdjoint.OrbifoldSmoothTensorInChart E C degree (r • T)) :

    Set.EqOn (originalOrbifoldTensorLift E C degree (r • T) hrT)

      (fun z => r • originalOrbifoldTensorLift E C degree T hT z)

      (ASDGeometry.uniformizingSource G n C.chart) := by

  apply actual_orbifold_tensor_lift_unique E C degree (r • T)

  · exact (original_orbifold_tensor_lift_smooth E C degree (r • T) hrT).continuousOn

  · exact ((original_orbifold_tensor_lift_smooth E C degree T hT).const_smul r).continuousOn

  · exact original_orbifold_tensor_lift_value E C degree (r • T) hrT

  · intro z v

    simp only [_root_.smul_apply,

      original_orbifold_tensor_lift_value, Pi.smul_apply, map_smul]



/-- The submodule retains the exact original smooth orbifold-tensor predicate. -/

def originalChartSmoothTensors (degree : ℕ) :

    Submodule ℝ (ASDAdjoint.CovariantTensor E degree) where

  carrier := ASDAdjoint.OrbifoldSmoothTensorInChart E C degree

  zero_mem' := actual_orbifold_tensor_smooth_zero E C degree

  add_mem' := fun hT hS => actual_orbifold_tensor_smooth_add E C degree _ _ hT hS

  smul_mem' := fun r _ hT => actual_orbifold_tensor_smooth_smul E C degree r _ hT



/-- The full-source continuous readout is actually linear; its values at the

axis follow from uniqueness, rather than an arbitrary extension by zero. This

does not yet claim boundedness in the original Sobolev jet norm. -/

def originalFullCoverTensorRead (degree : ℕ) :

    originalChartSmoothTensors E C degree →ₗ[ℝ]

      C(ASDGeometry.uniformizingSource G n C.chart,

        ContinuousMultilinearMap ℝ (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel) where

  toFun a := ⟨fun z => originalOrbifoldTensorLift E C degree a.val a.property z.val,

    (original_orbifold_tensor_lift_smooth E C degree a.val a.property).continuousOn.domRestrict⟩

  map_add' a b := by

    apply ContinuousMap.ext

    intro z

    exact original_orbifold_tensor_lift_add E C degree a.val b.val

      a.property b.property (a + b).property z.property

  map_smul' r a := by

    apply ContinuousMap.ext

    intro z

    exact original_orbifold_tensor_lift_smul E C degree r a.val

      a.property (r • a).property z.property



private theorem actual_full_cover_fderiv_smul_germ

    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

    (r : ℝ) (f g : Model 4 → F) (x : Model 4)

    (hf : DifferentiableAt ℝ f x)

    (heq : g =ᶠ[𝓝 x] (fun y => r • f y)) :

    fderiv ℝ g x = r • fderiv ℝ f x :=

  (heq.fderiv_eq (𝕜 := ℝ)).trans (fderiv_fun_const_smul hf r)



set_option maxHeartbeats 200000 in

set_option synthInstance.maxHeartbeats 50000 in

/-- Different choices of full-space representatives give the same derivative

on the actual open source; this provides the linear ordinary first-jet read. -/

def originalFullCoverTensorDerivativeRead (degree : ℕ) :

    originalChartSmoothTensors E C degree →ₗ[ℝ]

      (ASDGeometry.uniformizingSource G n C.chart →

        Model 4 →L[ℝ] ContinuousMultilinearMap ℝ

          (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel) where

  toFun a z := fderiv ℝ (originalOrbifoldTensorLift E C degree a.val a.property) z.val

  map_add' a b := by

    funext z

    have heq := (original_orbifold_tensor_lift_add E C degree a.val b.val

      a.property b.property (a + b).property).eventuallyEq_of_mem

        ((ASDGeometry.uniformizingSource_isOpen G n C.chart).mem_nhds z.property)

    have hda : DifferentiableAt ℝ

        (originalOrbifoldTensorLift E C degree a.val a.property) z.val :=

      ((original_orbifold_tensor_lift_smooth E C degree a.val a.property).contDiffAt

        ((ASDGeometry.uniformizingSource_isOpen G n C.chart).mem_nhds z.property)).differentiableAt

          (by simp)

    have hdb : DifferentiableAt ℝ

        (originalOrbifoldTensorLift E C degree b.val b.property) z.val :=

      ((original_orbifold_tensor_lift_smooth E C degree b.val b.property).contDiffAt

        ((ASDGeometry.uniformizingSource_isOpen G n C.chart).mem_nhds z.property)).differentiableAt

          (by simp)

    have hdSum := HasFDerivAt.add (𝕜 := ℝ) (E := Model 4)

      (F := ContinuousMultilinearMap ℝ

        (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel)

      hda.hasFDerivAt hdb.hasFDerivAt

    exact (hdSum.congr_of_eventuallyEq heq).fderiv

  map_smul' r a := by

    funext z

    have heq := (original_orbifold_tensor_lift_smul E C degree r a.val

      a.property (r • a).property).eventuallyEq_of_mem

        ((ASDGeometry.uniformizingSource_isOpen G n C.chart).mem_nhds z.property)

    have hda : DifferentiableAt ℝ

        (originalOrbifoldTensorLift E C degree a.val a.property) z.val :=

      ((original_orbifold_tensor_lift_smooth E C degree a.val a.property).contDiffAt

        ((ASDGeometry.uniformizingSource_isOpen G n C.chart).mem_nhds z.property)).differentiableAt

          (by simp)

    exact actual_full_cover_fderiv_smul_germ

      (F := ContinuousMultilinearMap ℝ

        (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel)

      r (originalOrbifoldTensorLift E C degree a.val a.property)

      (originalOrbifoldTensorLift E C degree (r • a.val) (r • a).property)

      z.val hda heq



variable (J : ASDAdjoint.Geometry E) (atlas : ASDAdjoint.OrbifoldAtlas E n omega)

  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)

  (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)



/-- Read the original finite-native-jet core in its own actual atlas chart. -/

def originalOrbifoldCoreCoverRead (degree order : ℕ) (s : Completion.Surface d)

    (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree order) :

    C(ASDGeometry.uniformizingSource G n (atlas.charts s).chart,

      ContinuousMultilinearMap ℝ (fun _ : Fin degree => Model 4) ASDAdjoint.AdjointModel) :=

  originalFullCoverTensorRead E (atlas.charts s) degree ⟨a.val.val, a.property s⟩



theorem original_orbifold_core_cover_read_value (degree order : ℕ)

    (s : Completion.Surface d)

    (a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree order)

    (z : ASDAdjoint.OffAxisSource (G := G) n (atlas.charts s).chart)

    (v : Fin degree → Model 4) :

    originalOrbifoldCoreCoverRead E J atlas g μ Aref Dref degree order s a

      ⟨z.val, z.property.1⟩ v =

        (atlas.charts s).fiberIsometry z

          (a.val.val (ASDAdjoint.coverPoint n (atlas.charts s).chart z)

            (fun i => ASDAdjoint.coverTangent n (atlas.charts s).chart z (v i))) :=

  original_orbifold_tensor_lift_value E (atlas.charts s) degree a.val.val (a.property s) z v



end ActualOrbifoldCoreLift



run_cmd recordBoundary "ACTUAL_FULL_COVER_CORE_LIFT_UNIQUENESS_END"



section ActualUniformizingDifferentialTransport



theorem actual_normal_inclusion_projection (w : Model 2) :

    ASDGeometry.normalProjection (ASDGeometry.normalInclusion w) = w := by

  ext i

  fin_cases i <;> simp [ASDGeometry.normalProjection, ASDGeometry.normalInclusion,

    ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_left]



theorem actual_full_vector_zero_iff (z : Model 4) :

    z = 0 ↔ actualTangentialCoordinateProjection z = 0 ∧ ASDGeometry.normalProjection z = 0 := by

  constructor

  · rintro rfl

    exact ⟨map_zero _, map_zero _⟩

  · rintro ⟨hT, hN⟩

    rw [actual_tangential_coordinate_projection_coordinates] at hT

    rw [actual_normal_projection_coordinates] at hN

    have h₀ := congrArg (fun w : Model 2 => w 0) hT

    have h₁ := congrArg (fun w : Model 2 => w 1) hT

    have h₂ := congrArg (fun w : Model 2 => w 0) hN

    have h₃ := congrArg (fun w : Model 2 => w 1) hN

    ext i

    fin_cases i

    · exact h₀

    · exact h₁

    · exact h₂

    · exact h₃



theorem actual_normal_cover_coframe_tangential (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    actualTangentialCoordinateProjection (actualNormalCoverCoframe n a z u) =

      actualTangentialCoordinateProjection u := by

  rw [actual_normal_cover_coframe_apply, map_add,

    actual_normal_connection_shear_tangential_zero, add_zero]



theorem actual_normal_cover_coframe_normal (n : ℕ)

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :

    ASDGeometry.normalProjection (actualNormalCoverCoframe n a z u) =

      ASDGeometry.normalProjection u +

        ((1 / (n : ℝ)) * a (actualTangentialCoordinateProjection z)

          (actualTangentialCoordinateProjection u)) •

            actualNormalQuarterTurn (ASDGeometry.normalProjection z) := by

  rw [actual_normal_cover_coframe_apply, map_add, actual_normal_connection_shear_apply,

    map_smul, actual_normal_inclusion_projection]



theorem actual_normal_quarter_turn_eq_parent :

    actualNormalQuarterTurn =

      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.quarterTurn := by

  ext w i

  rw [actual_normal_quarter_turn_coordinates,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.quarterTurn_apply]



theorem actual_normal_uniformizing_coordinates_tangential (n : ℕ) (z : Model 4) :

    actualTangentialCoordinateProjection (ASDGeometry.normalUniformizingCoordinates n z) =

      actualTangentialCoordinateProjection z := by

  ext i

  fin_cases i <;> simp [ASDGeometry.normalUniformizingCoordinates,

    actualTangentialCoordinateProjection, ASDGeometry.tangentialProjection,

    ASDGeometry.normalInclusion, ContinuousLinearMap.smulRight_apply,

    EuclideanSpace.inner_single_left]



/-- The derivative preserves the two actual tangent coordinate components. -/

theorem actual_normal_uniformizing_fderiv_tangential (n : ℕ)

    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) (u : Model 4) :

    actualTangentialCoordinateProjection

      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z u) =

        actualTangentialCoordinateProjection u := by

  have hF := (ASDGeometry.normalUniformizingCoordinates_contDiffAt n hz).differentiableAt

    (by simp)

  have hd := actualTangentialCoordinateProjection.hasFDerivAt.comp z hF.hasFDerivAt

  have heq : (fun y => actualTangentialCoordinateProjection y) =ᶠ[𝓝 z]

      (fun y => actualTangentialCoordinateProjection (ASDGeometry.normalUniformizingCoordinates n y)) :=

    Eventually.of_forall fun y => (actual_normal_uniformizing_coordinates_tangential n y).symm

  have hlin := (hd.congr_of_eventuallyEq heq).unique

    actualTangentialCoordinateProjection.hasFDerivAt

  exact congrArg (fun L : Model 4 →L[ℝ] Model 2 => L u) hlin



/-- The two actual normal derivative components are precisely the same radius-

preserving cover derivative from the original geometric parent. -/

theorem actual_normal_uniformizing_fderiv_normal (n : ℕ)

    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) (u : Model 4) :

    ASDGeometry.normalProjection (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z u) =

      fderiv ℝ (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n)

        (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by

  have hF := (ASDGeometry.normalUniformizingCoordinates_contDiffAt n hz).differentiableAt

    (by simp)

  have hP := (KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_contDiffAt n hz).differentiableAt

    (by simp)

  have hd₁ := ASDGeometry.normalProjection.hasFDerivAt.comp z hF.hasFDerivAt

  have hd₂ := hP.hasFDerivAt.comp z ASDGeometry.normalProjection.hasFDerivAt

  have heq : (fun y => KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap n

        (ASDGeometry.normalProjection y)) =ᶠ[𝓝 z]

      (fun y => ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n y)) :=

    Eventually.of_forall fun y => (actual_normal_uniformizing_coordinates_normal n y).symm

  have hlin := (hd₁.congr_of_eventuallyEq heq).unique hd₂

  exact congrArg (fun L : Model 4 →L[ℝ] Model 2 => L u) hlin



theorem actual_normal_uniformizing_angular_pullback (n : ℕ)

    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) (u : Model 4) :

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.thetaForm

      (ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z))

      (ASDGeometry.normalProjection (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z u)) =

        (n : ℝ) * KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.thetaForm

          (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by

  rw [actual_normal_uniformizing_coordinates_normal, actual_normal_uniformizing_fderiv_normal n hz]

  exact KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_thetaForm n hz _



theorem actual_normal_uniformizing_normal_metric_pullback (n : ℕ) (hn : n ≠ 0)

    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) (u v : Model 4) :

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.metric (n : ℝ)

      (ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z))

      (ASDGeometry.normalProjection (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z u))

      (ASDGeometry.normalProjection (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z v)) =

        inner ℝ (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v) := by

  rw [actual_normal_uniformizing_coordinates_normal,

    actual_normal_uniformizing_fderiv_normal n hz,

    actual_normal_uniformizing_fderiv_normal n hz]

  exact KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_metric_pullback hn hz _ _



theorem actual_normal_projection_norm_sq (z : Model 4) :

    ‖ASDGeometry.normalProjection z‖ ^ 2 = (z 2) ^ 2 + (z 3) ^ 2 := by

  rw [actual_normal_projection_coordinates]

  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]



theorem actual_normal_radius_eq_norm (z : Model 4) :

    ASDGeometry.normalRadius z = ‖ASDGeometry.normalProjection z‖ := by

  unfold ASDGeometry.normalRadius

  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp

  rw [Real.sq_sqrt (by positivity), actual_normal_projection_norm_sq]



theorem actual_radial_coefficient_eq_parent (z u : Model 4) :

    ASDGeometry.radialCoefficient z u =

      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.radialForm

        (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by

  rw [ASDGeometry.radialCoefficient, actual_normal_radius_eq_norm,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.radialForm_apply,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.radialUnit,

    real_inner_smul_left,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.inner_coordinates]

  simp [actual_normal_projection_coordinates, div_eq_mul_inv, mul_comm]



theorem actual_angular_coefficient_eq_parent {z : Model 4}

    (hz : ASDGeometry.normalProjection z ≠ 0) (u : Model 4) :

    ASDGeometry.angularCoefficient z u =

      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.thetaForm

        (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by

  rw [ASDGeometry.angularCoefficient,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.thetaForm_eq hz,

    _root_.smul_apply, KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.angularForm_apply,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.angularUnit, real_inner_smul_left,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.inner_coordinates,

    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.quarterTurn_apply,

    ← actual_normal_projection_norm_sq]

  have h₀ (y : Model 4) : ASDGeometry.normalProjection y 0 = y 2 :=

    congrArg (fun w : Model 2 => w 0) (actual_normal_projection_coordinates y)

  have h₁ (y : Model 4) : ASDGeometry.normalProjection y 1 = y 3 :=

    congrArg (fun w : Model 2 => w 1) (actual_normal_projection_coordinates y)

  change (z 2 * u 3 - z 3 * u 2) / ‖ASDGeometry.normalProjection z‖ ^ 2 =

    ‖ASDGeometry.normalProjection z‖⁻¹ * (‖ASDGeometry.normalProjection z‖⁻¹ *

      ((-ASDGeometry.normalProjection z 1) * ASDGeometry.normalProjection u 0 +

        ASDGeometry.normalProjection z 0 * ASDGeometry.normalProjection u 1))

  rw [h₀ z, h₁ z, h₀ u, h₁ u]

  field_simp [norm_ne_zero_iff.mpr hz]

  ring



end ActualUniformizingDifferentialTransport



run_cmd recordBoundary "ACTUAL_UNIFORMIZING_DIFFERENTIAL_METRIC_TRANSPORT_END"



section ActualConeMetricPullback



open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone



theorem actual_parent_metric_radial_theta (nu : ℝ) {w : Model 2} (hw : w ≠ 0)

    (u v : Model 2) :

    metric nu w u v = radialForm w u * radialForm w v +

      ‖w‖ ^ 2 / nu ^ 2 * thetaForm w u * thetaForm w v := by

  have hA (t : Model 2) : angularForm w t = ‖w‖ * thetaForm w t := by

    rw [thetaForm_eq hw, _root_.smul_apply]

    simp [norm_ne_zero_iff.mpr hw]

  unfold metric

  rw [coneAngularForm_apply, coneAngularForm_apply, hA u, hA v]

  simp only [div_eq_mul_inv]

  ring



theorem actual_norm_sq_mul_theta {w : Model 2} (hw : w ≠ 0) (u : Model 2) :

    ‖w‖ ^ 2 * thetaForm w u = inner ℝ (quarterTurn w) u := by

  rw [thetaForm_eq hw, _root_.smul_apply, angularForm_apply, angularUnit,

    real_inner_smul_left]

  simp only [smul_eq_mul]

  field_simp [norm_ne_zero_iff.mpr hw]



/-- Include the SAME normal connection terms, rather than discarding the

mixed tangent/normal terms of the original cone tensor. -/

theorem actual_normal_connection_metric_pullback

    (n : ℕ) (hn : n ≠ 0) {w : Model 2} (hw : w ≠ 0)

    (u v : Model 2) (A B : ℝ) :

    radialForm (coverMap n w) (fderiv ℝ (coverMap n) w u) *

      radialForm (coverMap n w) (fderiv ℝ (coverMap n) w v) +

      ‖coverMap n w‖ ^ 2 / (n : ℝ) ^ 2 *

        (thetaForm (coverMap n w) (fderiv ℝ (coverMap n) w u) + A) *

        (thetaForm (coverMap n w) (fderiv ℝ (coverMap n) w v) + B) =

      inner ℝ (u + (A / (n : ℝ)) • quarterTurn w)

        (v + (B / (n : ℝ)) • quarterTurn w) := by

  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn

  calc

    _ = metric (n : ℝ) (coverMap n w) (fderiv ℝ (coverMap n) w u)

          (fderiv ℝ (coverMap n) w v) +

        (A / (n : ℝ)) * (‖w‖ ^ 2 * thetaForm w v) +

        (B / (n : ℝ)) * (‖w‖ ^ 2 * thetaForm w u) +

        (A / (n : ℝ)) * (B / (n : ℝ)) * ‖w‖ ^ 2 := by

      rw [actual_parent_metric_radial_theta _ (coverMap_ne_zero n hw),

        coverMap_norm, coverMap_thetaForm n hw u, coverMap_thetaForm n hw v]

      field_simp [hnR]

      ring

    _ = inner ℝ u v +

        (A / (n : ℝ)) * inner ℝ (quarterTurn w) v +

        (B / (n : ℝ)) * inner ℝ (quarterTurn w) u +

        (A / (n : ℝ)) * (B / (n : ℝ)) * ‖w‖ ^ 2 := by

      rw [coverMap_metric_pullback hn hw, actual_norm_sq_mul_theta hw,

        actual_norm_sq_mul_theta hw]

    _ = _ := by

      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,

        real_inner_self_eq_norm_sq, quarterTurn_norm]

      rw [real_inner_comm u (quarterTurn w)]

      ring



/-- A full-axis extension value formed from the same surface metric and normal

connection. The following equality identifies it with the original cone tensor

on every actual punctured cover tangent. -/

def actualCoverMetricValue (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) : ℝ :=

  b.tensor (actualTangentialCoordinateProjection z)

      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (actualTangentialCoordinateProjection z)).symm

        (actualTangentialCoordinateProjection u))

      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (actualTangentialCoordinateProjection z)).symm

        (actualTangentialCoordinateProjection v)) +

    inner ℝ (ASDGeometry.normalProjection (actualNormalCoverCoframe n a z u))

      (ASDGeometry.normalProjection (actualNormalCoverCoframe n a z v))



theorem actual_cover_metric_value_symmetric (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :

    actualCoverMetricValue n b a z u v = actualCoverMetricValue n b a z v u := by

  unfold actualCoverMetricValue

  rw [b.symmetric, real_inner_comm]



theorem actual_cover_metric_value_positive (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))

    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) (hu : u ≠ 0) :

    0 < actualCoverMetricValue n b a z u u := by

  by_cases hT : actualTangentialCoordinateProjection u = 0

  · have hN : ASDGeometry.normalProjection (actualNormalCoverCoframe n a z u) ≠ 0 := by

      intro hzero

      apply hu

      apply (actualNormalCoverCoframe n a z).injective

      rw [map_zero]

      apply (actual_full_vector_zero_iff _).mpr

      exact ⟨by rw [actual_normal_cover_coframe_tangential, hT], hzero⟩

    simpa only [actualCoverMetricValue, hT, map_zero, _root_.zero_apply, zero_add] using

      real_inner_self_pos.mpr hN

  · have ht : (NormedSpace.fromTangentSpace (𝕜 := ℝ)

        (actualTangentialCoordinateProjection z)).symm

        (actualTangentialCoordinateProjection u) ≠ 0 := by

      intro hz

      apply hT

      apply (NormedSpace.fromTangentSpace (𝕜 := ℝ)

        (actualTangentialCoordinateProjection z)).symm.injective

      simpa only [map_zero] using hz

    exact add_pos_of_pos_of_nonneg (b.positive _ _ ht) (real_inner_self_nonneg)



theorem actual_original_cone_tensor_full_cover_pullback

    (n : ℕ) (hn : n ≠ 0) (b : SmoothMetric (n := 2) (Model 2))

    (a : Model 2 → Model 2 →L[ℝ] ℝ) {z : Model 4}

    (hz : ASDGeometry.normalProjection z ≠ 0) (u v : Model 4) :

    ASDGeometry.coneTensor n b a (ASDGeometry.normalUniformizingCoordinates n z)

      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z u)

      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z v) =

        actualCoverMetricValue n b a z u v := by

  have hNz : ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z) ≠ 0 := by

    rw [actual_normal_uniformizing_coordinates_normal]

    exact coverMap_ne_zero n hz

  let F : Model 2 → Model 2 → Model 2 → ℝ := fun p s t =>

    b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm s)

      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm t)

  let x := ASDGeometry.normalUniformizingCoordinates n z

  let U := fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z u

  let V := fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z v

  change F (ASDGeometry.baseCoordinates x) (ASDGeometry.baseCoordinates U) (ASDGeometry.baseCoordinates V) +

      ASDGeometry.radialCoefficient x U * ASDGeometry.radialCoefficient x V +

      ASDGeometry.normalRadius x ^ 2 / (n : ℝ) ^ 2 *

        (ASDGeometry.angularCoefficient x U +

          a (ASDGeometry.baseCoordinates x) (ASDGeometry.baseCoordinates U)) *

        (ASDGeometry.angularCoefficient x V +

          a (ASDGeometry.baseCoordinates x) (ASDGeometry.baseCoordinates V)) =

    F (actualTangentialCoordinateProjection z) (actualTangentialCoordinateProjection u)

      (actualTangentialCoordinateProjection v) +

      inner ℝ (ASDGeometry.normalProjection (actualNormalCoverCoframe n a z u))

        (ASDGeometry.normalProjection (actualNormalCoverCoframe n a z v))

  dsimp only [x, U, V]

  simp only [actual_base_coordinates_eq,

    actual_normal_uniformizing_coordinates_tangential, actual_normal_uniformizing_fderiv_tangential n hz,

    actual_normal_radius_eq_norm, actual_radial_coefficient_eq_parent, add_assoc]

  rw [actual_angular_coefficient_eq_parent hNz, actual_angular_coefficient_eq_parent hNz]

  simp only [actual_normal_uniformizing_coordinates_normal, actual_normal_uniformizing_fderiv_normal n hz,

    actual_normal_cover_coframe_normal]

  congr 1

  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, actual_normal_quarter_turn_eq_parent] using

    actual_normal_connection_metric_pullback n hn hz

      (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v)

      (a (actualTangentialCoordinateProjection z) (actualTangentialCoordinateProjection u))

      (a (actualTangentialCoordinateProjection z) (actualTangentialCoordinateProjection v))



end ActualConeMetricPullback



run_cmd recordBoundary "ACTUAL_ORIGINAL_CONE_TENSOR_PULLBACK_END"

section ActualNativeCoverMetric

set_option backward.isDefEq.respectTransparency false

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- The actual orbifold tangent read is the original normal-chart tangent read
after the differential of the same radius-preserving normal cover. -/
theorem actual_cover_tangent_eq_normal_chart
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) n C)
      (hNormal : ¬ ((ASDGeometry.normalUniformizingCoordinates n z.val) 2 = 0 ∧
        (ASDGeometry.normalUniformizingCoordinates n z.val) 3 = 0)) (u : Model 4),
      ASDAdjoint.coverTangent n C z u =
        ASDGeometry.normalChartVector G C (ASDGeometry.normalUniformizingCoordinates n z.val)
          z.property.1 hNormal (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates n) z.val u) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro z hNormal u
  have hz : ASDGeometry.normalProjection z.val ≠ 0 := by
    have hz' : z.val ∈ ASDGeometry.uniformizingSource G n C ∩
        {x : Model 4 | ASDGeometry.normalProjection x ≠ 0} := by
      rw [← actual_off_axis_source_eq]
      exact z.property
    exact hz'.2
  have hC : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) C.chart
      (ASDGeometry.normalUniformizingCoordinates n z.val) :=
    (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4)
      (ASDGeometry.normalUniformizingCoordinates n) z.val :=
    (ASDGeometry.normalUniformizingCoordinates_contDiffAt n hz).contMDiffAt.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z.val hC hF
  dsimp only [ASDAdjoint.coverTangent, ASDGeometry.uniformizingDerivative,
    ASDGeometry.uniformizingMap, ASDGeometry.normalChartVector]
  rw [hchain]
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv]
  rfl

/-- The full pullback is the SAME metric of the original Raw, in the SAME
actual atlas chart. The only positive angular integer is the original nu;
Raw.order is the separate Sobolev order and is not substituted for it. -/
theorem actual_raw_metric_has_exact_full_cover_value
    {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
    (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (p : Completion.Surface d)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
      (u v : Model 4),
      S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
        (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z u)
        (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v) =
      actualCoverMetricValue nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
        z.val u v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro p z u v
  have hchart : (S.atlas.charts p).chart = S.metricData.normalCharts p := hGeom.atlasReduction.1 p
  have hz : ASDGeometry.normalProjection z.val ≠ 0 := by
    have hz' : z.val ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart ∩
        {x : Model 4 | ASDGeometry.normalProjection x ≠ 0} := by
      rw [← actual_off_axis_source_eq]
      exact z.property
    exact hz'.2
  have hNormal : ¬ ((ASDGeometry.normalUniformizingCoordinates nu z.val) 2 = 0 ∧
      (ASDGeometry.normalUniformizingCoordinates nu z.val) 3 = 0) := by
    intro hzero
    exact z.property.2 (((S.atlas.charts p).chart.surface_iff _ z.property.1).mpr hzero)
  have hmodel := hGeom.metric.2.1.2.2 p
  rw [← hchart] at hmodel
  have hphysical := hmodel (ASDGeometry.normalUniformizingCoordinates nu z.val)
    z.property.1 hNormal
    (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val u)
    (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val v)
  rw [actual_cover_tangent_eq_normal_chart nu (S.atlas.charts p).chart z hNormal u,
    actual_cover_tangent_eq_normal_chart nu (S.atlas.charts p).chart z hNormal v]
  exact hphysical.trans (actual_original_cone_tensor_full_cover_pullback nu (ne_of_gt hGeom.metric.1)
    (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) hz u v)

end ActualNativeCoverMetric

run_cmd recordBoundary "ACTUAL_RAW_METRIC_SAME_ATLAS_COVER_VALUE_END"

section ActualCoverMetricSmooth

set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Elementwise

/-- The original surface metric pairing in its literal Cartesian tangent read. -/
def actualSurfaceMetricPairing (b : SmoothMetric (n := 2) (Model 2))
    (p s t : Model 2) : ℝ :=
  b.tensor p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm s)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm t)

theorem actual_surface_metric_coefficients_smooth (b : SmoothMetric (n := 2) (Model 2))
    (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p => actualSurfaceMetricPairing b p
      (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  apply contDiffOn_univ.mp
  simpa [actualSurfaceMetricPairing, chartFrame, extChartAt_model_space_eq_id] using
    b.coefficients_smooth (0 : Model 2) i j

theorem actual_surface_metric_pairing_expansion (b : SmoothMetric (n := 2) (Model 2))
    (p s t : Model 2) :
    actualSurfaceMetricPairing b p s t =
      ∑ i : Fin 2, ∑ j : Fin 2, s i * t j * actualSurfaceMetricPairing b p
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  have hrepr (v : Model 2) : v = ∑ i : Fin 2, v i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_succ]
  conv_lhs => rw [hrepr s, hrepr t]
  simp only [actualSurfaceMetricPairing, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem actual_surface_metric_pairing_smooth (b : SmoothMetric (n := 2) (Model 2))
    (s t : Model 2) : ContDiff ℝ ∞ (fun p => actualSurfaceMetricPairing b p s t) := by
  have heq : (fun p => actualSurfaceMetricPairing b p s t) =
      (fun p => ∑ i : Fin 2, ∑ j : Fin 2, s i * t j * actualSurfaceMetricPairing b p
        (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
    funext fun p => actual_surface_metric_pairing_expansion b p s t
  rw [heq]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul (actual_surface_metric_coefficients_smooth b i j)

theorem actual_cover_metric_pairing_smooth (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (u v : Model 4) :
    ContDiff ℝ ∞ (fun z => actualCoverMetricValue n b a z u v) := by
  have hC := (actual_normal_cover_coframe_smooth n a ha).1
  have hNu : ContDiff ℝ ∞ (fun z =>
      ASDGeometry.normalProjection (actualNormalCoverCoframe n a z u)) :=
    ASDGeometry.normalProjection.contDiff.comp (hC.clm_apply contDiff_const)
  have hNv : ContDiff ℝ ∞ (fun z =>
      ASDGeometry.normalProjection (actualNormalCoverCoframe n a z v)) :=
    ASDGeometry.normalProjection.contDiff.comp (hC.clm_apply contDiff_const)
  change ContDiff ℝ ∞ (fun z => actualSurfaceMetricPairing b
    (actualTangentialCoordinateProjection z) (actualTangentialCoordinateProjection u)
      (actualTangentialCoordinateProjection v) +
        inner ℝ (ASDGeometry.normalProjection (actualNormalCoverCoframe n a z u))
          (ASDGeometry.normalProjection (actualNormalCoverCoframe n a z v)))
  exact ((actual_surface_metric_pairing_smooth b (actualTangentialCoordinateProjection u)
      (actualTangentialCoordinateProjection v)).comp actualTangentialCoordinateProjection.contDiff).add
    (hNu.inner ℝ hNv)

def actualCoverMetricGram (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => actualCoverMetricValue n b a z
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

theorem actual_cover_metric_gram_smooth (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (actualCoverMetricGram n b a) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact actual_cover_metric_pairing_smooth n b a ha _ _

/-- The same full-cover metric as an algebraic bilinear form; no new pairing
or norm is substituted for its previously established physical values. -/
def actualCoverMetricBilinForm (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : LinearMap.BilinForm ℝ (Model 4) :=
  LinearMap.mk₂ ℝ (actualCoverMetricValue n b a z)
    (by
      intro u v w
      simp only [actualCoverMetricValue, map_add, _root_.add_apply, inner_add_left]
      ring)
    (by
      intro r u v
      simp only [actualCoverMetricValue, map_smul, _root_.smul_apply, real_inner_smul_left,
        smul_eq_mul]
      ring)
    (by
      intro u v w
      simp only [actualCoverMetricValue, map_add, inner_add_right]
      ring)
    (by
      intro r u v
      simp only [actualCoverMetricValue, map_smul, real_inner_smul_right, smul_eq_mul]
      ring)

theorem actual_cover_metric_gram_posDef (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualCoverMetricGram n b a z).PosDef := by
  let B := actualCoverMetricBilinForm n b a z
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hsymm : B.IsSymm := ⟨fun u v => actual_cover_metric_value_symmetric n b a z u v⟩
  have hpos : B.toQuadraticMap.PosDef := by
    intro u hu
    exact actual_cover_metric_value_positive n b a z u hu
  have hG := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix e B hsymm).mp hpos
  have heq : actualCoverMetricGram n b a z = B.toMatrix e := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [heq]
  exact hG

theorem actual_cover_metric_det_pos (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    0 < (actualCoverMetricGram n b a z).det :=
  (actual_cover_metric_gram_posDef n b a z).det_pos

theorem actual_cover_metric_det_smooth (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun z => (actualCoverMetricGram n b a z).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
    actual_cover_metric_pairing_smooth n b a ha _ _)

/-- The positive square-root determinant of the actual original-cover Gram. -/
def actualCoverDensity (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : ℝ :=
  Real.sqrt (actualCoverMetricGram n b a z).det

theorem actual_cover_density_pos (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : 0 < actualCoverDensity n b a z :=
  Real.sqrt_pos.mpr (actual_cover_metric_det_pos n b a z)

theorem actual_cover_density_smooth (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (actualCoverDensity n b a) :=
  (actual_cover_metric_det_smooth n b a ha).sqrt
    (fun z => ne_of_gt (actual_cover_metric_det_pos n b a z))

theorem actual_cover_density_measurable (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    Measurable (actualCoverDensity n b a) :=
  (actual_cover_density_smooth n b a ha).continuous.measurable

/-- The density input is now constructed from the SAME original Raw metric
coefficients. Equality with the original physical measure is a later transport
obligation and is not asserted by this coefficient construction. -/
theorem actual_raw_cover_density_positive_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (p : Completion.Surface d) :
    let ρ := actualCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    ContDiff ℝ ∞ ρ ∧ Measurable ρ ∧ ∀ z, 0 < ρ z := by
  have ha := hGeom.metric.2.1.2.1 p
  exact ⟨actual_cover_density_smooth nu _ _ ha,
    actual_cover_density_measurable nu _ _ ha, actual_cover_density_pos nu _ _⟩



/-- Matrix of the actual, radius-regular normal-connection shear coframe. -/
def actualNormalCoverCoframeMatrix (n : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (actualNormalCoverCoframe n a z).toLinearMap

theorem actual_normal_cover_coframe_matrix_apply (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) (i j : Fin 4) :
    actualNormalCoverCoframeMatrix n a z i j =
      (actualNormalCoverCoframe n a z (EuclideanSpace.basisFun (Fin 4) ℝ j)) i := by
  rw [actualNormalCoverCoframeMatrix, LinearMap.toMatrix_apply]
  rfl

theorem actual_normal_cover_coframe_matrix_lower (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualNormalCoverCoframeMatrix n a z).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  fin_cases i <;> fin_cases j
  all_goals norm_num at hij
  all_goals
    simp [actual_normal_cover_coframe_matrix_apply, actual_normal_cover_coframe_apply,
      actual_normal_connection_shear_apply, actualTangentialCoordinateProjection,
      ASDGeometry.normalInclusion, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_left]

theorem actual_normal_cover_coframe_matrix_diag (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) (i : Fin 4) :
    actualNormalCoverCoframeMatrix n a z i i = 1 := by
  fin_cases i <;>
    simp [actual_normal_cover_coframe_matrix_apply, actual_normal_cover_coframe_apply,
      actual_normal_connection_shear_apply, actualTangentialCoordinateProjection,
      ASDGeometry.normalInclusion, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.inner_single_left]

theorem actual_normal_cover_coframe_det_one (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualNormalCoverCoframeMatrix n a z).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (actual_normal_cover_coframe_matrix_lower n a z)]
  simp only [actual_normal_cover_coframe_matrix_diag, Finset.prod_const_one]

theorem actual_normal_cover_coframe_zero (n : ℕ) (z u : Model 4) :
    actualNormalCoverCoframe n (fun _ => 0) z u = u := by
  simp [actual_normal_cover_coframe_apply, actual_normal_connection_shear_apply]

theorem actual_cover_metric_bilin_coframe (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualCoverMetricBilinForm n b a z =
      (actualCoverMetricBilinForm n b (fun _ => 0) z).comp
        (actualNormalCoverCoframe n a z).toLinearMap
        (actualNormalCoverCoframe n a z).toLinearMap := by
  ext u v
  change actualCoverMetricValue n b a z u v = actualCoverMetricValue n b (fun _ => 0) z
    (actualNormalCoverCoframe n a z u) (actualNormalCoverCoframe n a z v)
  simp only [actualCoverMetricValue, actual_normal_cover_coframe_zero,
    actual_normal_cover_coframe_tangential]

theorem actual_cover_metric_gram_eq_bilin_matrix (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualCoverMetricGram n b a z = (actualCoverMetricBilinForm n b a z).toMatrix
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

/-- All connection cross terms are retained in the Gram congruence. -/
theorem actual_cover_metric_gram_coframe_congruence (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualCoverMetricGram n b a z =
      (actualNormalCoverCoframeMatrix n a z).transpose *
        actualCoverMetricGram n b (fun _ => 0) z * actualNormalCoverCoframeMatrix n a z := by
  rw [actual_cover_metric_gram_eq_bilin_matrix, actual_cover_metric_bilin_coframe,
    LinearMap.BilinForm.toMatrix_comp (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    ← actual_cover_metric_gram_eq_bilin_matrix]
  rfl

theorem actual_cover_metric_det_connection_independent (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualCoverMetricGram n b a z).det = (actualCoverMetricGram n b (fun _ => 0) z).det := by
  rw [actual_cover_metric_gram_coframe_congruence, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, actual_normal_cover_coframe_det_one, one_mul, mul_one]

def actualSurfaceMetricGram (b : SmoothMetric (n := 2) (Model 2))
    (p : Model 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => actualSurfaceMetricPairing b p
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)

theorem actual_surface_metric_pairing_zero_left (b : SmoothMetric (n := 2) (Model 2))
    (p t : Model 2) : actualSurfaceMetricPairing b p 0 t = 0 := by
  unfold actualSurfaceMetricPairing
  rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.map_zero, map_zero]
  rfl

theorem actual_surface_metric_pairing_zero_right (b : SmoothMetric (n := 2) (Model 2))
    (p s : Model 2) : actualSurfaceMetricPairing b p s 0 = 0 := by
  unfold actualSurfaceMetricPairing
  rw [(NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.map_zero, map_zero]

theorem actual_cover_metric_zero_connection_gram (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    let G := actualSurfaceMetricGram b (actualTangentialCoordinateProjection z)
    actualCoverMetricGram n b (fun _ => 0) z =
      !![G 0 0, G 0 1, 0, 0; G 1 0, G 1 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  dsimp only
  have hv (u v : Model 4) : actualCoverMetricValue n b (fun _ => 0) z u v =
      actualSurfaceMetricPairing b (actualTangentialCoordinateProjection z)
        (actualTangentialCoordinateProjection u) (actualTangentialCoordinateProjection v) +
        inner ℝ (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v) := by
    simp only [actualCoverMetricValue, actualSurfaceMetricPairing,
      actual_normal_cover_coframe_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualCoverMetricGram, hv, actualSurfaceMetricGram,
      actualTangentialCoordinateProjection, ASDGeometry.normalProjection,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_right,
      actual_surface_metric_pairing_zero_left, actual_surface_metric_pairing_zero_right]

theorem actual_cover_metric_det_eq_surface (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    (actualCoverMetricGram n b a z).det =
      (actualSurfaceMetricGram b (actualTangentialCoordinateProjection z)).det := by
  rw [actual_cover_metric_det_connection_independent, actual_cover_metric_zero_connection_gram]
  norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The true full-cover density depends only on the original surface metric.
The finite-sheet normalization is deliberately not discarded here. -/
theorem actual_cover_density_eq_surface (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualCoverDensity n b a z =
      Real.sqrt (actualSurfaceMetricGram b (actualTangentialCoordinateProjection z)).det := by
  rw [actualCoverDensity, actual_cover_metric_det_eq_surface]

end ActualCoverMetricSmooth

run_cmd recordBoundary "ACTUAL_FULL_COVER_METRIC_COEFFICIENT_SMOOTHNESS_END"

section ActualFullCoverMeasure

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

/-- Extend the published genuine normal-ball formula by an increasing exhaustion. -/
theorem actual_normal_plane_cover_lintegral (n : ℕ) (hn : n ≠ 0)
    (F : Model 2 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (coverMap n z)) = ∫⁻ z, F z := by
  have hmono : Monotone (fun k : ℕ => Metric.ball (0 : Model 2) (k : ℝ)) := by
    intro i j hij
    exact Metric.ball_subset_ball (by exact_mod_cast hij)
  have he (f : Model 2 → ℝ≥0∞) :
      (∫⁻ z, f z) = ⨆ k : ℕ, ∫⁻ z in Metric.ball (0 : Model 2) (k : ℝ), f z := by
    rw [← setLIntegral_iUnion_of_directed f hmono.directed_le, Metric.iUnion_ball_nat]
    simp only [Measure.restrict_univ]
  rw [he (fun z => F (coverMap n z)), he F]
  exact iSup_congr fun k => coverMap_ball_lintegral hn (k : ℝ) F hF

theorem actual_normal_plane_cover_measurePreserving (n : ℕ) (hn : n ≠ 0) :
    MeasurePreserving (coverMap n) (volume : Measure (Model 2)) volume := by
  refine ⟨(coverMap_continuous n).measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (coverMap_continuous n).measurable]
  exact actual_normal_plane_cover_lintegral n hn F hF

/-- The same fixed original four coordinates, grouped into the two actual real planes. -/
def actualFullRealCoverSplit : Model 4 ≃ₗᵢ[ℝ] WithLp 2 (Model 2 × Model 2) :=
  actualFullCoverSplit.trans ((LinearIsometryEquiv.refl ℝ (Model 2)).withLpProdCongr 2
    Complex.orthonormalBasisOneI.repr)

theorem actual_full_real_cover_split_apply (z : Model 4) :
    actualFullRealCoverSplit z = WithLp.toLp 2
      (actualTangentialCoordinateProjection z, ASDGeometry.normalProjection z) := by
  change WithLp.toLp 2 (actualTangentialCoordinateProjection z,
    Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm
      (ASDGeometry.normalProjection z))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem actual_full_real_cover_split_symm_apply (w : Model 2 × Model 2) :
    actualTangentialCoordinateProjection (actualFullRealCoverSplit.symm (WithLp.toLp 2 w)) = w.1 ∧
    ASDGeometry.normalProjection (actualFullRealCoverSplit.symm (WithLp.toLp 2 w)) = w.2 := by
  have h := actualFullRealCoverSplit.apply_symm_apply (WithLp.toLp 2 w)
  rw [actual_full_real_cover_split_apply] at h
  exact Prod.mk.inj (WithLp.toLp_injective 2 h)

/-- Euclidean four-volume, before the original cone-volume sheet normalization. -/
theorem actual_normal_uniformizing_coordinates_measurePreserving (n : ℕ) (hn : n ≠ 0) :
    MeasurePreserving (ASDGeometry.normalUniformizingCoordinates n)
      (volume : Measure (Model 4)) volume := by
  let e := actualFullRealCoverSplit
  let S : Model 4 → Model 2 × Model 2 := fun z => WithLp.ofLp (e z)
  let R : Model 2 × Model 2 → Model 4 := fun w => e.symm (WithLp.toLp 2 w)
  have hS : MeasurePreserving S volume volume :=
    (WithLp.volume_preserving_ofLp (Model 2) (Model 2)).comp e.measurePreserving
  have hR : MeasurePreserving R volume volume :=
    e.symm.measurePreserving.comp (WithLp.volume_preserving_toLp (Model 2) (Model 2))
  have hP : MeasurePreserving (Prod.map (id : Model 2 → Model 2) (coverMap n))
      (volume : Measure (Model 2 × Model 2)) volume := by
    exact (MeasurePreserving.id (volume : Measure (Model 2))).prod
      (actual_normal_plane_cover_measurePreserving n hn)
  have h := hR.comp (hP.comp hS)
  have heq : R ∘ Prod.map (id : Model 2 → Model 2) (coverMap n) ∘ S =
      ASDGeometry.normalUniformizingCoordinates n := by
    funext z
    apply e.injective
    change e (e.symm (WithLp.toLp 2 (Prod.map id (coverMap n) (WithLp.ofLp (e z))))) = _
    rw [e.apply_symm_apply]
    change WithLp.toLp 2 (Prod.map id (coverMap n)
      (WithLp.ofLp (actualFullRealCoverSplit z))) = actualFullRealCoverSplit _
    rw [actual_full_real_cover_split_apply, actual_full_real_cover_split_apply,
      actual_normal_uniformizing_coordinates_tangential, actual_normal_uniformizing_coordinates_normal]
    rfl
  rwa [heq] at h


theorem actual_cover_density_cover_invariant (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    actualCoverDensity n b a (ASDGeometry.normalUniformizingCoordinates n z) =
      actualCoverDensity n b a z := by
  rw [actual_cover_density_eq_surface, actual_cover_density_eq_surface,
    actual_normal_uniformizing_coordinates_tangential]

/-- The genuine smooth-cover Riemannian density measure. This measure still
carries the full finite cover; no physical quotient normalization is implicit. -/
def actualCoverVolume (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) : Measure (Model 4) :=
  (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (actualCoverDensity n b a z))

theorem actual_normal_uniformizing_coordinates_cover_volume_preserving (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) :
    MeasurePreserving (ASDGeometry.normalUniformizingCoordinates n)
      (actualCoverVolume n b a) (actualCoverVolume n b a) := by
  have hmp := actual_normal_uniformizing_coordinates_measurePreserving n hn
  have hρ : Measurable (fun z => ENNReal.ofReal (actualCoverDensity n b a z)) :=
    (actual_cover_density_measurable n b a ha).ennreal_ofReal
  refine ⟨hmp.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hmp.measurable]
  change (∫⁻ z, F (ASDGeometry.normalUniformizingCoordinates n z)
      ∂(volume.withDensity fun z => ENNReal.ofReal (actualCoverDensity n b a z))) =
    ∫⁻ z, F z ∂(volume.withDensity fun z => ENNReal.ofReal (actualCoverDensity n b a z))
  rw [lintegral_withDensity_eq_lintegral_mul (volume : Measure (Model 4)) hρ
      (g := fun z => F (ASDGeometry.normalUniformizingCoordinates n z)) (hF.comp hmp.measurable),
    lintegral_withDensity_eq_lintegral_mul (volume : Measure (Model 4)) hρ (g := F) hF]
  have h := hmp.lintegral_comp (hρ.mul hF)
  simpa only [Pi.mul_apply, actual_cover_density_cover_invariant] using h

theorem actual_full_cover_volume_lintegral (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (F : Model 4 → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F (ASDGeometry.normalUniformizingCoordinates n z) ∂actualCoverVolume n b a) =
      ∫⁻ z, F z ∂actualCoverVolume n b a :=
  (actual_normal_uniformizing_coordinates_cover_volume_preserving n hn b a ha).lintegral_comp hF

end ActualFullCoverMeasure

run_cmd recordBoundary "ACTUAL_FULL_COVER_FLAT_MEASURE_TRANSPORT_END"

section ActualNativeConeDensity

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def actualNativeConeNormalCoframe (n : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] Model 2 :=
  ((radialForm (ASDGeometry.normalProjection z)).comp ASDGeometry.normalProjection).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    ((‖ASDGeometry.normalProjection z‖ / (n : ℝ)) •
      ((thetaForm (ASDGeometry.normalProjection z)).comp ASDGeometry.normalProjection +
        (a (actualTangentialCoordinateProjection z)).comp actualTangentialCoordinateProjection)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem actual_native_cone_normal_coframe_apply (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :
    actualNativeConeNormalCoframe n a z u = WithLp.toLp 2
      ![radialForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u),
        (‖ASDGeometry.normalProjection z‖ / (n : ℝ)) *
          (thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) +
            a (actualTangentialCoordinateProjection z) (actualTangentialCoordinateProjection u))] := by
  ext i
  fin_cases i <;> simp [actualNativeConeNormalCoframe, ContinuousLinearMap.smulRight_apply, mul_add]

def actualNativeConeCoframe (n : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] Model 4 :=
  actualFullRealCoverSplit.symm.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Model 2) (Model 2)).symm.toContinuousLinearMap.comp
      (actualTangentialCoordinateProjection.prod (actualNativeConeNormalCoframe n a z)))

theorem actual_native_cone_coframe_projections (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :
    actualTangentialCoordinateProjection (actualNativeConeCoframe n a z u) =
        actualTangentialCoordinateProjection u ∧
      ASDGeometry.normalProjection (actualNativeConeCoframe n a z u) =
        actualNativeConeNormalCoframe n a z u :=
  actual_full_real_cover_split_symm_apply _

theorem actual_native_cone_coframe_coordinates (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :
    actualNativeConeCoframe n a z u = WithLp.toLp 2
      ![u 0, u 1, (actualNativeConeNormalCoframe n a z u) 0,
        (actualNativeConeNormalCoframe n a z u) 1] := by
  obtain ⟨hT,hN⟩ := actual_native_cone_coframe_projections n a z u
  rw [actual_tangential_coordinate_projection_coordinates,
    actual_tangential_coordinate_projection_coordinates] at hT
  rw [actual_normal_projection_coordinates] at hN
  ext i
  fin_cases i
  · exact congrArg (fun w : Model 2 => w 0) hT
  · exact congrArg (fun w : Model 2 => w 1) hT
  · exact congrArg (fun w : Model 2 => w 0) hN
  · exact congrArg (fun w : Model 2 => w 1) hN

/-- The literal original cone tensor, including its same normal connection,
is the product surface/Euclidean pairing in its native cone coframe. -/
theorem actual_native_cone_tensor_coframe (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) (u v : Model 4) :
    ASDGeometry.coneTensor n b a z u v =
      actualCoverMetricValue n b (fun _ => 0) z
        (actualNativeConeCoframe n a z u) (actualNativeConeCoframe n a z v) := by
  obtain ⟨hTu,hNu⟩ := actual_native_cone_coframe_projections n a z u
  obtain ⟨hTv,hNv⟩ := actual_native_cone_coframe_projections n a z v
  change actualSurfaceMetricPairing b (ASDGeometry.baseCoordinates z)
      (ASDGeometry.baseCoordinates u) (ASDGeometry.baseCoordinates v) +
        ASDGeometry.radialCoefficient z u * ASDGeometry.radialCoefficient z v +
        ASDGeometry.normalRadius z ^ 2 / (n : ℝ) ^ 2 *
          (ASDGeometry.angularCoefficient z u + a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)) *
          (ASDGeometry.angularCoefficient z v + a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)) =
    actualSurfaceMetricPairing b (actualTangentialCoordinateProjection z)
      (actualTangentialCoordinateProjection (actualNativeConeCoframe n a z u))
      (actualTangentialCoordinateProjection (actualNativeConeCoframe n a z v)) +
      inner ℝ (ASDGeometry.normalProjection (actualNormalCoverCoframe n (fun _ => 0) z
        (actualNativeConeCoframe n a z u)))
        (ASDGeometry.normalProjection (actualNormalCoverCoframe n (fun _ => 0) z
          (actualNativeConeCoframe n a z v)))
  simp only [actual_base_coordinates_eq, actual_radial_coefficient_eq_parent,
    actual_angular_coefficient_eq_parent hz, actual_normal_radius_eq_norm,
    actual_normal_cover_coframe_zero, hTu, hTv, hNu, hNv,
    actual_native_cone_normal_coframe_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ,
    star_trivial, Matrix.cons_val_succ, Matrix.cons_val_zero,
    Fin.sum_univ_zero, add_zero]
  ring

run_cmd recordBoundary "ACTUAL_NATIVE_CONE_METRIC_COFRAME_VALUE_END"

def actualNativeConeCoframeMatrix (n : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (actualNativeConeCoframe n a z).toLinearMap

theorem actual_native_cone_coframe_matrix_explicit (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    let C := coframeMatrix (n : ℝ) (ASDGeometry.normalProjection z)
    let q := ‖ASDGeometry.normalProjection z‖ / (n : ℝ)
    let A := a (actualTangentialCoordinateProjection z)
    actualNativeConeCoframeMatrix n a z =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, C 0 0, C 0 1;
        q * A (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        q * A (EuclideanSpace.basisFun (Fin 2) ℝ 1), C 1 0, C 1 1] := by
  dsimp only
  ext i j
  rw [actualNativeConeCoframeMatrix, LinearMap.toMatrix_apply]
  change (actualNativeConeCoframe n a z (EuclideanSpace.basisFun (Fin 4) ℝ j)) i = _
  rw [actual_native_cone_coframe_coordinates, actual_native_cone_normal_coframe_apply]
  simp only [coframeMatrix, coneAngularForm_eq_thetaForm hz, _root_.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [actualTangentialCoordinateProjection, ASDGeometry.normalProjection,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.inner_single_right]

theorem actual_native_cone_coframe_det (n : ℕ)
    (a : Model 2 → Model 2 →L[ℝ] ℝ) {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    (actualNativeConeCoframeMatrix n a z).det = (n : ℝ)⁻¹ := by
  rw [actual_native_cone_coframe_matrix_explicit n a hz]
  have hm (C : Matrix (Fin 2) (Fin 2) ℝ) (r s : ℝ) :
      (!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, C 0 0, C 0 1;
        r, s, C 1 0, C 1 1] : Matrix (Fin 4) (Fin 4) ℝ).det = C.det := by
    norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  rw [hm, coframeMatrix_det _ hz]

def actualNativeConeMetricGram (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ASDGeometry.coneTensor n b a z
    (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)

theorem actual_native_cone_metric_gram_congruence (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    actualNativeConeMetricGram n b a z =
      (actualNativeConeCoframeMatrix n a z).transpose *
        actualCoverMetricGram n b (fun _ => 0) z * actualNativeConeCoframeMatrix n a z := by
  let e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let B := actualCoverMetricBilinForm n b (fun _ => 0) z
  let L := (actualNativeConeCoframe n a z).toLinearMap
  have heq : actualNativeConeMetricGram n b a z = (B.comp L L).toMatrix e := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    exact actual_native_cone_tensor_coframe n b a hz _ _
  rw [heq, LinearMap.BilinForm.toMatrix_comp e e]
  rw [← actual_cover_metric_gram_eq_bilin_matrix]
  rfl

/-- Literal quotient-cone coordinate density, with the original integer retained. -/
theorem actual_native_cone_density_eq_cover_div_degree (n : ℕ) (hn : 0 < n)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    {z : Model 4} (hz : ASDGeometry.normalProjection z ≠ 0) :
    Real.sqrt (actualNativeConeMetricGram n b a z).det = actualCoverDensity n b a z / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [actual_native_cone_metric_gram_congruence n b a hz, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, actual_native_cone_coframe_det n a hz]
  have heq : (n : ℝ)⁻¹ * (actualCoverMetricGram n b (fun _ => 0) z).det * (n : ℝ)⁻¹ =
      ((n : ℝ)⁻¹)^2 * (actualCoverMetricGram n b (fun _ => 0) z).det := by ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (inv_pos.mpr hnR))]
  rw [actualCoverDensity, actual_cover_metric_det_connection_independent n b a z]
  ring

end ActualNativeConeDensity

section ActualConeVolumeNormalization

set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

theorem actual_normal_coordinate_axis_volume_zero :
    (volume : Measure (Model 4)) {z | ASDGeometry.normalProjection z = 0} = 0 := by
  change (volume : Measure (Model 4)) (LinearMap.ker ASDGeometry.normalProjection.toLinearMap) = 0
  apply Measure.addHaar_submodule
  rw [ne_eq, LinearMap.ker_eq_top]
  intro hzero
  have h := congrArg (fun L : Model 4 →ₗ[ℝ] Model 2 =>
    L (EuclideanSpace.basisFun (Fin 4) ℝ 2) 0) hzero
  simp [ASDGeometry.normalProjection, EuclideanSpace.inner_single_right] at h

theorem actual_normal_coordinate_off_axis_ae :
    ∀ᵐ z ∂(volume : Measure (Model 4)), ASDGeometry.normalProjection z ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using actual_normal_coordinate_axis_volume_zero

theorem actual_cover_volume_axis_zero (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) :
    actualCoverVolume n b a {z | ASDGeometry.normalProjection z = 0} = 0 :=
  (withDensity_absolutelyContinuous _ _) actual_normal_coordinate_axis_volume_zero

/-- Literal sqrt-det volume of the native original cone tensor in its given
normal coordinates. Its full smooth cover and its degree remain separate. -/
def actualNativeConeCoordinateVolume (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) : Measure (Model 4) :=
  (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (Real.sqrt (actualNativeConeMetricGram n b a z).det))

theorem actual_native_cone_coordinate_volume_normalized (n : ℕ) (hn : 0 < n)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) :
    actualNativeConeCoordinateVolume n b a =
      (ENNReal.ofReal (n : ℝ))⁻¹ • actualCoverVolume n b a := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : (fun z => ENNReal.ofReal (Real.sqrt (actualNativeConeMetricGram n b a z).det)) =ᵐ[volume]
      (fun z => ENNReal.ofReal (actualCoverDensity n b a z / (n : ℝ))) := by
    filter_upwards [actual_normal_coordinate_off_axis_ae] with z hz
    rw [actual_native_cone_density_eq_cover_div_degree n hn b a hz]
  have hf : (fun z => ENNReal.ofReal (actualCoverDensity n b a z / (n : ℝ))) =
      (ENNReal.ofReal (n : ℝ))⁻¹ • (fun z => ENNReal.ofReal (actualCoverDensity n b a z)) := by
    funext z
    rw [ENNReal.ofReal_div_of_pos hnR]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  unfold actualNativeConeCoordinateVolume
  rw [withDensity_congr_ae hd, hf, withDensity_smul _
    ((actual_cover_density_measurable n b a ha).ennreal_ofReal)]
  rfl

/-- The genuine full-cover volume pushes forward to precisely degree times
the native cone-coordinate volume. This is the sheet factor needed when
transporting the original physical volume through its actual normal chart. -/
theorem actual_full_cover_volume_map_degree (n : ℕ) (hn : 0 < n)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) :
    Measure.map (ASDGeometry.normalUniformizingCoordinates n) (actualCoverVolume n b a) =
      ENNReal.ofReal (n : ℝ) • actualNativeConeCoordinateVolume n b a := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [(actual_normal_uniformizing_coordinates_cover_volume_preserving n (ne_of_gt hn) b a ha).map_eq,
    actual_native_cone_coordinate_volume_normalized n hn b a ha, smul_smul,
    ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hnR)) ENNReal.ofReal_ne_top, one_smul]

end ActualConeVolumeNormalization

run_cmd recordBoundary "ACTUAL_NATIVE_CONE_VOLUME_DEGREE_END"

section ActualNativeNormalChart

set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

/-- Restrict the SAME original adapted normal chart to the actual physical
complement. Nonemptiness only selects total values outside this partial chart. -/
def actualNativeNormalCoordinates {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (hP : Nonempty (ASDGeometry.Complement G)) :
    OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4) := by
  letI := G.ambientCharts
  exact C.chart.symm.subtypeRestr (s := G.complementOpen) hP

theorem actual_native_normal_coordinates_apply
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G))
    (q : ASDGeometry.Complement G) :
    actualNativeNormalCoordinates G C hP q = C.chart.symm q.val := rfl

theorem actual_native_normal_coordinates_source
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G)) :
    (actualNativeNormalCoordinates G C hP).source = {q | q.val ∈ C.chart.target} := by
  let _ := G.ambientCharts
  exact OpenPartialHomeomorph.subtypeRestr_source C.chart.symm hP

theorem actual_native_normal_coordinates_target
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G)) :
    (actualNativeNormalCoordinates G C hP).target =
      C.chart.source ∩ {z | ASDGeometry.normalProjection z ≠ 0} := by
  let _ := G.ambientCharts
  ext z
  rw [actualNativeNormalCoordinates, OpenPartialHomeomorph.subtypeRestr_def,
    OpenPartialHomeomorph.trans_target, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  change (z ∈ C.chart.source ∧ C.chart z ∉ Set.range (Completion.surfaceMap d)) ↔ _
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz,hc⟩
    exact ⟨hz, fun h => hc ((C.surface_iff z hz).mpr
      ((actual_normal_projection_zero_iff z).mp h))⟩
  · rintro ⟨hz,hc⟩
    exact ⟨hz, fun h => hc ((actual_normal_projection_zero_iff z).mpr
      ((C.surface_iff z hz).mp h))⟩

theorem actual_native_normal_coordinates_symm_value
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G))
    {z : Model 4} (hz : z ∈ (actualNativeNormalCoordinates G C hP).target) :
    ((actualNativeNormalCoordinates G C hP).symm z).val = C.chart z := by
  let _ := G.ambientCharts
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply C.chart.symm hP hz

theorem actual_native_normal_coordinates_smooth
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G)) :
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (actualNativeNormalCoordinates G C hP)
      (actualNativeNormalCoordinates G C hP).source := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  change ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞
    (C.chart.symm ∘ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d))
    (actualNativeNormalCoordinates G C hP).source
  apply C.smooth_inverse.comp contMDiff_subtype_val.contMDiffOn
  intro q hq
  rwa [actual_native_normal_coordinates_source] at hq

theorem actual_native_normal_coordinates_symm_smooth
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G)) :
    let _ := G.ambientCharts
    let _ := G.ambientManifold
    ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (actualNativeNormalCoordinates G C hP).symm
      (actualNativeNormalCoordinates G C hP).target := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let e := actualNativeNormalCoordinates G C hP
  change ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target
  have hsub : e.target ⊆ C.chart.source := by
    rw [actual_native_normal_coordinates_target]
    exact Set.inter_subset_left
  have heq : Set.EqOn (Subtype.val ∘ e.symm) C.chart e.target :=
    fun z hz => actual_native_normal_coordinates_symm_value G C hP hz
  have hcomp : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ (Subtype.val ∘ e.symm) e.target :=
    (C.smooth.mono hsub).congr heq
  intro z hz
  exact (ContMDiffWithinAt.subtypeVal_comp_iff G.complementOpen e.symm e.target z).mp (hcomp z hz)


/-- The native normal-coordinate density formula belongs to the SAME original
Raw metric and its original adapted normal chart, with all connection terms. -/
theorem actual_raw_native_normal_metric_density
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts p).chart.source)
    (hN : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Real.sqrt (Matrix.det (fun i j : Fin 4 =>
      S.metricData.metric.tensor (ASDGeometry.normalChartPoint S.completion
        (S.metricData.normalCharts p) z hz hN)
        (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts p) z hz hN
          (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts p) z hz hN
          (EuclideanSpace.basisFun (Fin 4) ℝ j)))) =
      actualCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) z /
        (nu : ℝ) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have hzP : ASDGeometry.normalProjection z ≠ 0 := by
    exact fun h => hN ((actual_normal_projection_zero_iff z).mp h)
  have hgram : (fun i j : Fin 4 =>
      S.metricData.metric.tensor (ASDGeometry.normalChartPoint S.completion
        (S.metricData.normalCharts p) z hz hN)
        (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts p) z hz hN
          (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (ASDGeometry.normalChartVector S.completion (S.metricData.normalCharts p) z hz hN
          (EuclideanSpace.basisFun (Fin 4) ℝ j))) =
      actualNativeConeMetricGram nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) z := by
    ext i j
    exact hGeom.metric.2.1.2.2 p z hz hN _ _
  rw [hgram]
  exact actual_native_cone_density_eq_cover_div_degree nu hGeom.metric.1 _ _ hzP


theorem actual_native_normal_coordinates_maximalAtlas_one
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    actualNativeNormalCoordinates G C hP ∈ IsManifold.maximalAtlas (𝓡 4) 1 (ASDGeometry.Complement G) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  exact (actualNativeNormalCoordinates G C hP).mem_maximalAtlas_of_contMDiffOn
    ((actual_native_normal_coordinates_smooth G C hP).of_le (by simp))
    ((actual_native_normal_coordinates_symm_smooth G C hP).of_le (by simp))

theorem actual_native_normal_coordinates_mfderiv_isInvertible
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G))
    {q : ASDGeometry.Complement G} (hq : q ∈ (actualNativeNormalCoordinates G C hP).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) (actualNativeNormalCoordinates G C hP) q).IsInvertible := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  exact isInvertible_mfderiv_extend (actual_native_normal_coordinates_maximalAtlas_one G C hP) hq

theorem actual_original_normal_coordinates_maximalAtlas_one
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    C.chart.symm ∈ IsManifold.maximalAtlas (𝓡 4) 1 (Completion.Ambient d) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  exact C.chart.symm.mem_maximalAtlas_of_contMDiffOn
    (C.smooth_inverse.of_le (by simp)) (C.smooth.of_le (by simp))

/-- The original open physical inclusion has an invertible tangent derivative
on this SAME native normal chart; the proof factors its actual coordinate map. -/
theorem actual_native_physical_inclusion_mfderiv_isInvertible
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G))
    {q : ASDGeometry.Complement G} (hq : q ∈ (actualNativeNormalCoordinates G C hP).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q).IsInvertible := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hqC : q.val ∈ C.chart.target := by
    simpa only [actual_native_normal_coordinates_source, Set.mem_ofPred_eq] using hq
  have hC : (mfderiv (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm q.val).IsInvertible :=
    isInvertible_mfderiv_extend (actual_original_normal_coordinates_maximalAtlas_one G C) hqC
  have hdC : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) C.chart.symm q.val :=
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hqC)).mdifferentiableAt (by simp)
  have hdV : MDifferentiableAt (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp q hdC hdV
  have heq : C.chart.symm ∘ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) =
      actualNativeNormalCoordinates G C hP := rfl
  rw [heq] at hchain
  have hE := actual_native_normal_coordinates_mfderiv_isInvertible G C hP hq
  rw [hchain] at hE
  rcases hC with ⟨L, hL⟩
  rw [← hL] at hE
  exact ContinuousLinearMap.isInvertible_equiv_comp.mp hE


/-- The inverse of the actual physical normal chart has exactly the original
normalChartVector derivative. The physical point, open-inclusion inverse and
original adapted chart are all retained. -/
theorem actual_native_normal_coordinates_symm_tangent
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G))
    (z : Model 4) (hz : z ∈ C.chart.source) (hN : ¬ (z 2 = 0 ∧ z 3 = 0)) (u : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (actualNativeNormalCoordinates G C hP).symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) =
      ASDGeometry.normalChartVector G C z hz hN u := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let e := actualNativeNormalCoordinates G C hP
  let V : ASDGeometry.Complement G → Completion.Ambient d := Subtype.val
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u
  have hzE : z ∈ e.target := by
    rw [actual_native_normal_coordinates_target]
    exact ⟨hz, fun h => hN ((actual_normal_projection_zero_iff z).mp h)⟩
  have hq : e.symm z ∈ e.source := e.map_target hzE
  have hqeq : e.symm z = ASDGeometry.normalChartPoint G C z hz hN := by
    apply Subtype.ext
    exact actual_native_normal_coordinates_symm_value G C hP hzE
  have hInvC := actual_native_physical_inclusion_mfderiv_isInvertible G C hP hq
  have hdE : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) e.symm z :=
    ((actual_native_normal_coordinates_symm_smooth G C hP).contMDiffAt
      (e.open_target.mem_nhds hzE)).mdifferentiableAt (by simp)
  have hdV : MDifferentiableAt (𝓡 4) (𝓡 4) V (e.symm z) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)).mdifferentiableAt (by simp)
  have hev : V ∘ e.symm =ᶠ[𝓝 z] C.chart := by
    filter_upwards [e.open_target.mem_nhds hzE] with w hw
    exact actual_native_normal_coordinates_symm_value G C hP hw
  have hchain := mfderiv_comp z hdV hdE
  have hder := hev.mfderiv_eq (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  have hval : mfderiv (𝓡 4) (𝓡 4) V (e.symm z)
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z v) =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z v := by
    have h := congrArg (fun L => L v) (hchain.symm.trans hder)
    simpa [tangentSpaceCast, tangentSpaceCastModel] using h
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z v =
    (mfderiv (𝓡 4) (𝓡 4) V (ASDGeometry.normalChartPoint G C z hz hN)).inverse
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart z v)
  rw [← hqeq]
  exact (hInvC.inverse_apply_eq.mpr hval.symm).symm


/-- Literal pullback Gram in any actual physical partial chart. -/
def actualPhysicalChartMetricGram {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (z : Model 4) : Matrix (Fin 4) (Fin 4) ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact fun i j => g.tensor (e.symm z)
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ j)))

def actualPhysicalChartDensity {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4)) (z : Model 4) : ℝ :=
  Real.sqrt (actualPhysicalChartMetricGram G g e z).det

theorem actual_raw_native_physical_chart_density
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ (S.metricData.normalCharts p).chart.source)
    (hN : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    actualPhysicalChartDensity S.completion S.metricData.metric
      (actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP) z =
      actualCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) z /
        (nu : ℝ) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let C := S.metricData.normalCharts p
  let e := actualNativeNormalCoordinates S.completion C hP
  have hzE : z ∈ e.target := by
    rw [actual_native_normal_coordinates_target]
    exact ⟨hz, fun h => hN ((actual_normal_projection_zero_iff z).mp h)⟩
  have hq : e.symm z = ASDGeometry.normalChartPoint S.completion C z hz hN := by
    apply Subtype.ext
    exact actual_native_normal_coordinates_symm_value S.completion C hP hzE
  have hgram : actualPhysicalChartMetricGram S.completion S.metricData.metric e z =
      fun i j : Fin 4 => S.metricData.metric.tensor
        (ASDGeometry.normalChartPoint S.completion C z hz hN)
        (ASDGeometry.normalChartVector S.completion C z hz hN (EuclideanSpace.basisFun (Fin 4) ℝ i))
        (ASDGeometry.normalChartVector S.completion C z hz hN (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
    ext i j
    simp only [actualPhysicalChartMetricGram, e,
      actual_native_normal_coordinates_symm_tangent S.completion C hP z hz hN]
    rw [show (actualNativeNormalCoordinates S.completion C hP).symm z =
      ASDGeometry.normalChartPoint S.completion C z hz hN from hq]
  change Real.sqrt (actualPhysicalChartMetricGram S.completion S.metricData.metric e z).det = _
  rw [hgram]
  exact actual_raw_native_normal_metric_density S hGeom p z hz hN

end ActualNativeNormalChart

run_cmd recordBoundary "ACTUAL_NATIVE_PHYSICAL_NORMAL_CHART_END"

section ActualPhysicalChartVolumeTransition

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

def actualPhysicalChartOverlap {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) : Set (Model 4) :=
  e.target ∩ e.symm ⁻¹' (extChartAt (𝓡 4) a).source

def actualPhysicalChartTransition {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) : Model 4 → Model 4 :=
  (extChartAt (𝓡 4) a) ∘ e.symm

theorem actual_physical_chart_overlap_open {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) : IsOpen (actualPhysicalChartOverlap G e a) :=
  e.isOpen_inter_preimage_symm (isOpen_extChartAt_source a)

theorem actual_physical_chart_transition_injOn {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) :
    Set.InjOn (actualPhysicalChartTransition G e a) (actualPhysicalChartOverlap G e a) := by
  intro x hx y hy hxy
  apply e.symm.injOn hx.1 hy.1
  exact (extChartAt (𝓡 4) a).injOn hx.2 hy.2 hxy

theorem actual_physical_chart_transition_smooth {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) :
    ContDiffOn ℝ ∞ (actualPhysicalChartTransition G e a) (actualPhysicalChartOverlap G e a) := by
  have ha : ContMDiffOn (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) a)
      (extChartAt (𝓡 4) a).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 4) (x := a))
  apply ContMDiffOn.contDiffOn
  exact ha.comp (hEinv.mono Set.inter_subset_left) (fun x hx => hx.2)

/-- The actual injective transition Jacobian, on arbitrary measurable subregions
of this actual physical chart overlap. -/
theorem actual_physical_chart_transition_jacobian {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) (s : Set (Model 4)) (hs : MeasurableSet s)
    (hsub : s ⊆ actualPhysicalChartOverlap G e a) (w : Model 4 → ℝ≥0∞) :
    (∫⁻ x in actualPhysicalChartTransition G e a '' s, w x ∂(volume : Measure (Model 4))) =
      ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ (actualPhysicalChartTransition G e a) x).det| *
        w (actualPhysicalChartTransition G e a x) ∂(volume : Measure (Model 4)) := by
  have hderiv : ∀ x ∈ s, HasFDerivWithinAt (actualPhysicalChartTransition G e a)
      (fderiv ℝ (actualPhysicalChartTransition G e a) x) s x := by
    intro x hx
    have hd := ((actual_physical_chart_transition_smooth G e hEinv a).differentiableOn (by simp))
      |>.differentiableAt ((actual_physical_chart_overlap_open G e a).mem_nhds (hsub hx))
    exact hd.hasFDerivAt.hasFDerivWithinAt
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Model 4)) hs hderiv
    ((actual_physical_chart_transition_injOn G e a).mono hsub) w

theorem actual_physical_chart_inverse_transition_eventually
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (z : Model 4) (hz : z ∈ actualPhysicalChartOverlap G e a) :
    (fun w => (extChartAt (𝓡 4) a).symm (actualPhysicalChartTransition G e a w)) =ᶠ[𝓝 z] e.symm := by
  filter_upwards [(actual_physical_chart_overlap_open G e a).mem_nhds hz] with w hw
  exact (extChartAt (𝓡 4) a).left_inv hw.2


theorem actual_physical_chart_inverse_transition_derivative
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) (z : Model 4) (hz : z ∈ actualPhysicalChartOverlap G e a)
    (v : TangentSpace 𝓘(ℝ, Model 4) z) :
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z v =
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm
        (actualPhysicalChartTransition G e a z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (actualPhysicalChartTransition G e a z)).symm
          (fderiv ℝ (actualPhysicalChartTransition G e a) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v))) := by
  let τ := actualPhysicalChartTransition G e a
  have htarget : τ z ∈ (extChartAt (𝓡 4) a).target :=
    (extChartAt (𝓡 4) a).map_source hz.2
  have ha : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z) :=
    (mdifferentiableOn_extChartAt_symm (I := 𝓡 4) (x := a) _ htarget).mdifferentiableAt
      ((isOpen_extChartAt_target a).mem_nhds htarget)
  have ht : MDifferentiableAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) τ z :=
    (((actual_physical_chart_transition_smooth G e hEinv a).differentiableOn (by simp)).differentiableAt
      ((actual_physical_chart_overlap_open G e a).mem_nhds hz)).mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ((extChartAt (𝓡 4) a).symm ∘ τ) z =
      (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)).comp
        (mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4) τ z) := mfderiv_comp z ha ht
  have heq := (actual_physical_chart_inverse_transition_eventually G e a z hz).mfderiv_eq
    (I := 𝓘(ℝ, Model 4)) (I' := 𝓡 4)
  change mfderiv 𝓘(ℝ, Model 4) (𝓡 4) ((extChartAt (𝓡 4) a).symm ∘ τ) z = _ at heq
  rw [hcomp] at heq
  have hv := congrArg (fun L => L v) heq
  simp only [mfderiv_eq_fderiv] at hv
  simpa [τ, tangentSpaceCast, NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hv.symm

/-- Literal inverse-derivative frame of the actual physical chart. -/
def actualPhysicalChartFrame {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (z : Model 4) (i : Fin 4) : TangentSpace (𝓡 4) (e.symm z) :=
  mfderiv 𝓘(ℝ, Model 4) (𝓡 4) e.symm z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (EuclideanSpace.basisFun (Fin 4) ℝ i))

theorem actual_physical_chart_frame_transition
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) (z : Model 4) (hz : z ∈ actualPhysicalChartOverlap G e a) (i : Fin 4) :
    actualPhysicalChartFrame G e z i = ∑ k : Fin 4,
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr
        (fderiv ℝ (actualPhysicalChartTransition G e a) z
          (EuclideanSpace.basisFun (Fin 4) ℝ i)) k) •
        chartFrame a (actualPhysicalChartTransition G e a z) k := by
  let τ := actualPhysicalChartTransition G e a
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let D := fderiv ℝ τ z
  let L := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) (extChartAt (𝓡 4) a).symm (τ z)
  let c := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (τ z)).symm
  have hrep := B.sum_repr (D (B i))
  have hv := congrArg (fun w : Model 4 => L (c w)) hrep
  simp only [map_sum, map_smul] at hv
  have ht := actual_physical_chart_inverse_transition_derivative G e hEinv a z hz
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i))
  simpa [actualPhysicalChartFrame, chartFrame, τ, B, D, L, c] using ht.trans hv.symm

theorem actual_metric_frame_gram_congruence {V : Type} [TopologicalSpace V]
    [AddCommGroup V] [Module ℝ V] (T : V →L[ℝ] V →L[ℝ] ℝ)
    (ea eb : Fin 4 → V) (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hframe : ∀ i, eb i = ∑ k, A k i • ea k) :
    Matrix.of (fun i j => T (eb i) (eb j)) =
      A.transpose * Matrix.of (fun i j => T (ea i) (ea j)) * A := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  simp only [hframe, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- The same metric in the native physical chart and in the actual preferred
chart, transformed by their genuine coordinate derivative. -/
theorem actual_physical_chart_metric_gram_transition
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) (z : Model 4) (hz : z ∈ actualPhysicalChartOverlap G e a) :
    let τ := actualPhysicalChartTransition G e a
    let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
    actualPhysicalChartMetricGram G g e z =
      A.transpose * CovariantSobolev.chartMetric g a (τ z) * A := by
  let τ := actualPhysicalChartTransition G e a
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
  have hq : (extChartAt (𝓡 4) a).symm (τ z) = e.symm z :=
    (extChartAt (𝓡 4) a).left_inv hz.2
  have hf : ∀ i, actualPhysicalChartFrame G e z i = ∑ k, A k i • chartFrame a (τ z) k := by
    intro i
    simpa [A, B, τ, LinearMap.toMatrix_apply] using actual_physical_chart_frame_transition G e hEinv a z hz i
  have hg := actual_metric_frame_gram_congruence (g.tensor (e.symm z))
    (fun i => chartFrame a (τ z) i) (fun i => actualPhysicalChartFrame G e z i) A hf
  have hleft : actualPhysicalChartMetricGram G g e z =
      Matrix.of (fun i j => g.tensor (e.symm z)
        (actualPhysicalChartFrame G e z i) (actualPhysicalChartFrame G e z j)) := by
    ext i j
    rfl
  have hright : CovariantSobolev.chartMetric g a (τ z) =
      Matrix.of (fun i j => g.tensor (e.symm z) (chartFrame a (τ z) i) (chartFrame a (τ z) j)) := by
    ext i j
    change g.tensor ((extChartAt (𝓡 4) a).symm (τ z))
      (chartFrame a (τ z) i) (chartFrame a (τ z) j) = _
    rw [hq]
    rfl
  change actualPhysicalChartMetricGram G g e z = A.transpose * CovariantSobolev.chartMetric g a (τ z) * A
  rw [hleft, hright]
  exact hg

theorem actual_metric_gram_sqrt_covariance (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt (A.transpose * B * A).det = |A.det| * Real.sqrt B.det := by
  have hd : (A.transpose * B * A).det = A.det ^ 2 * B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [hd, Real.sqrt_mul (sq_nonneg A.det), Real.sqrt_sq_eq_abs]

theorem actual_physical_chart_density_transition
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) (z : Model 4) (hz : z ∈ actualPhysicalChartOverlap G e a) :
    actualPhysicalChartDensity G g e z =
      |(fderiv ℝ (actualPhysicalChartTransition G e a) z).det| *
        AdjointCoordinateDensity.density G g a (actualPhysicalChartTransition G e a z) := by
  let τ := actualPhysicalChartTransition G e a
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let A := LinearMap.toMatrix B B (fderiv ℝ τ z).toLinearMap
  change Real.sqrt (actualPhysicalChartMetricGram G g e z).det =
    |(fderiv ℝ τ z).det| * Real.sqrt (CovariantSobolev.chartMetric g a (τ z)).det
  rw [actual_physical_chart_metric_gram_transition G g e hEinv a z hz, actual_metric_gram_sqrt_covariance]
  simp only [LinearMap.det_toMatrix]
  rfl

theorem actual_physical_chart_density_integral
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) (s : Set (Model 4)) (hs : MeasurableSet s)
    (hsub : s ⊆ actualPhysicalChartOverlap G e a) :
    (∫⁻ x in actualPhysicalChartTransition G e a '' s,
        ENNReal.ofReal (AdjointCoordinateDensity.density G g a x)) =
      ∫⁻ x in s, ENNReal.ofReal (actualPhysicalChartDensity G g e x) := by
  rw [actual_physical_chart_transition_jacobian G e hEinv a s hs hsub
    (fun x => ENNReal.ofReal (AdjointCoordinateDensity.density G g a x))]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [actual_physical_chart_density_transition G g e hEinv a x (hsub hx),
    ENNReal.ofReal_mul (abs_nonneg _)]


/-- The preferred-chart characterization of the ORIGINAL physical measure,
recovered in the inverse direction. No replacement physical measure is assumed. -/
theorem actual_original_volume_preferred_inverse_map
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (a : ASDGeometry.Complement G) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    Measure.map (extChartAt (𝓡 4) a).symm
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))).restrict
          (extChartAt (𝓡 4) a).target) = μ.restrict (extChartAt (𝓡 4) a).source := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let c := extChartAt (𝓡 4) a
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  have hmap : Measure.map c (μ.restrict c.source) = ν.restrict c.target := hμ a
  have hc : AEMeasurable c (μ.restrict c.source) :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ
  have hi : AEMeasurable c.symm (Measure.map c (μ.restrict c.source)) := by
    rw [hmap]
    exact (continuousOn_extChartAt_symm (I := 𝓡 4) a).aemeasurable
      (isOpen_extChartAt_target a).measurableSet
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hi hc]
  calc
    Measure.map (c.symm ∘ c) (μ.restrict c.source) = Measure.map id (μ.restrict c.source) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet] with q hq
      exact c.left_inv hq
    _ = μ.restrict c.source := Measure.map_id

def actualPreferredChartTest {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) : Set (Model 4) :=
  (extChartAt (𝓡 4) a).target ∩ (extChartAt (𝓡 4) a).symm ⁻¹' (t ∩ e.source)

def actualNativeChartTest {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) : Set (Model 4) :=
  e.target ∩ e.symm ⁻¹' (t ∩ (extChartAt (𝓡 4) a).source)

theorem actual_native_chart_test_subset_overlap
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    actualNativeChartTest G e a t ⊆ actualPhysicalChartOverlap G e a := by
  intro z hz
  exact ⟨hz.1,hz.2.2⟩

theorem actual_physical_model_preimage_measurable
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (s : Set (Model 4)) (hs : MeasurableSet s)
    (f : Model 4 → ASDGeometry.Complement G) (hf : ContinuousOn f s)
    (q₀ : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet t → MeasurableSet (s ∩ f ⁻¹' t) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ht
  classical
  let F := s.piecewise f (fun _ => q₀)
  have hF : Measurable F := hf.measurable_piecewise continuous_const.continuousOn hs
  have heq : s ∩ f ⁻¹' t = s ∩ F ⁻¹' t := by
    ext z
    constructor
    · rintro ⟨hz,htz⟩
      refine ⟨hz, ?_⟩
      change F z ∈ t
      rw [show F z = f z from Set.piecewise_eq_of_mem _ _ _ hz]
      exact htz
    · rintro ⟨hz,htz⟩
      refine ⟨hz, ?_⟩
      have hp : F z = f z := Set.piecewise_eq_of_mem _ _ _ hz
      change F z ∈ t at htz
      rw [hp] at htz
      exact htz
  rw [heq]
  exact hs.inter (hF ht)

theorem actual_preferred_chart_test_measurable
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet t → MeasurableSet (actualPreferredChartTest G e a t) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ht
  exact actual_physical_model_preimage_measurable G _ (isOpen_extChartAt_target a).measurableSet
    _ (continuousOn_extChartAt_symm (I := 𝓡 4) a) a _ (ht.inter e.open_source.measurableSet)

theorem actual_native_chart_test_measurable
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet t → MeasurableSet (actualNativeChartTest G e a t) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ht
  exact actual_physical_model_preimage_measurable G _ e.open_target.measurableSet
    _ e.symm.continuousOn (e.symm 0) _ (ht.inter (isOpen_extChartAt_source a).measurableSet)

theorem actual_physical_chart_transition_test_image
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    actualPhysicalChartTransition G e a '' actualNativeChartTest G e a t =
      actualPreferredChartTest G e a t := by
  apply Set.Subset.antisymm
  · rintro y ⟨z,hz,rfl⟩
    refine ⟨(extChartAt (𝓡 4) a).map_source hz.2.2, ?_⟩
    change (extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) (e.symm z)) ∈ t ∩ e.source
    rw [(extChartAt (𝓡 4) a).left_inv hz.2.2]
    exact ⟨hz.2.1,e.map_target hz.1⟩
  · intro y hy
    refine ⟨e ((extChartAt (𝓡 4) a).symm y), ?_, ?_⟩
    · refine ⟨e.map_source hy.2.2, ?_⟩
      change e.symm (e ((extChartAt (𝓡 4) a).symm y)) ∈ t ∩ (extChartAt (𝓡 4) a).source
      rw [e.left_inv hy.2.2]
      exact ⟨hy.2.1,(extChartAt (𝓡 4) a).map_target hy.1⟩
    · change (extChartAt (𝓡 4) a) (e.symm (e ((extChartAt (𝓡 4) a).symm y))) = y
      rw [e.left_inv hy.2.2,(extChartAt (𝓡 4) a).right_inv hy.1]


run_cmd recordBoundary "ACTUAL_ORIGINAL_VOLUME_BOREL_TESTS_END"

/-- Push the literal pullback Gram density back through the SAME actual chart.
This local constructed measure is subsequently identified with the original μ. -/
def actualChartMetricMeasure {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4)) : ASDGeometry.VolumeMeasure G := by
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  exact Measure.map e.symm (((volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (actualPhysicalChartDensity G g e z))).restrict e.target)

theorem actual_physical_chart_inverse_aemeasurable
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4)) (ν : Measure (Model 4)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    AEMeasurable e.symm (ν.restrict e.target) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  exact e.symm.continuousOn.aemeasurable e.open_target.measurableSet

theorem actual_physical_chart_forward_aemeasurable
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4)) (μ : ASDGeometry.VolumeMeasure G) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    AEMeasurable e (μ.restrict e.source) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  exact e.continuousOn.aemeasurable e.open_source.measurableSet

theorem actual_chart_metric_measure_restrict_source
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    (actualChartMetricMeasure G g e).restrict e.source = actualChartMetricMeasure G g e := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (actualPhysicalChartDensity G g e z))
  have hs := actual_physical_chart_inverse_aemeasurable G e ν
  change (Measure.map e.symm (ν.restrict e.target)).restrict e.source =
    Measure.map e.symm (ν.restrict e.target)
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff hs (p := fun q => q ∈ e.source) e.open_source.measurableSet).2
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
  exact e.map_target hz

theorem actual_chart_metric_measure_map
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    Measure.map e ((actualChartMetricMeasure G g e).restrict e.source) =
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (actualPhysicalChartDensity G g e z))).restrict e.target) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (actualPhysicalChartDensity G g e z))
  have hs := actual_physical_chart_inverse_aemeasurable G e ν
  have he := actual_physical_chart_forward_aemeasurable G e (actualChartMetricMeasure G g e)
  rw [actual_chart_metric_measure_restrict_source G g e] at he ⊢
  change Measure.map e (Measure.map e.symm (ν.restrict e.target)) = ν.restrict e.target
  rw [AEMeasurable.map_map_of_aemeasurable he hs]
  calc
    Measure.map (e ∘ e.symm) (ν.restrict e.target) = Measure.map id (ν.restrict e.target) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
      exact e.right_inv hz
    _ = ν.restrict e.target := Measure.map_id

run_cmd recordBoundary "ACTUAL_SAME_CHART_METRIC_MEASURE_MAPS_END"

theorem actual_original_volume_overlap_apply
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet t → (μ.restrict (e.source ∩ (extChartAt (𝓡 4) a).source)) t =
      ∫⁻ z in actualPreferredChartTest G e a t,
        ENNReal.ofReal (AdjointCoordinateDensity.density G g a z) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ht
  let c := extChartAt (𝓡 4) a
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))
  have hi : AEMeasurable c.symm (ν.restrict c.target) :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).aemeasurable
      (isOpen_extChartAt_target a).measurableSet
  have hr : μ.restrict (e.source ∩ c.source) = (μ.restrict c.source).restrict e.source :=
    (Measure.restrict_restrict e.open_source.measurableSet).symm
  have hset : c.symm ⁻¹' (t ∩ e.source) ∩ c.target = actualPreferredChartTest G e a t := by
    ext z
    exact and_comm
  rw [hr, ← actual_original_volume_preferred_inverse_map G g μ hμ a, Measure.restrict_apply ht]
  change Measure.map c.symm (ν.restrict c.target) (t ∩ e.source) = _
  rw [Measure.map_apply_of_aemeasurable hi (ht.inter e.open_source.measurableSet),
    Measure.restrict_apply' (isOpen_extChartAt_target a).measurableSet, hset]
  exact withDensity_apply _ (actual_preferred_chart_test_measurable G e a t ht)

theorem actual_chart_metric_measure_overlap_apply
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (a : ASDGeometry.Complement G) (t : Set (ASDGeometry.Complement G)) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    MeasurableSet t → ((actualChartMetricMeasure G g e).restrict
      (e.source ∩ (extChartAt (𝓡 4) a).source)) t =
      ∫⁻ z in actualNativeChartTest G e a t,
        ENNReal.ofReal (actualPhysicalChartDensity G g e z) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ht
  let ν := (volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (actualPhysicalChartDensity G g e z))
  have hi := actual_physical_chart_inverse_aemeasurable G e ν
  have hset : e.symm ⁻¹' (t ∩ (e.source ∩ (extChartAt (𝓡 4) a).source)) ∩ e.target =
      actualNativeChartTest G e a t := by
    ext z
    constructor
    · rintro ⟨⟨hzt,hze,hza⟩,hZ⟩
      exact ⟨hZ,hzt,hza⟩
    · rintro ⟨hZ,hzt,hza⟩
      exact ⟨⟨hzt,e.map_target hZ,hza⟩,hZ⟩
  rw [Measure.restrict_apply ht]
  change Measure.map e.symm (ν.restrict e.target)
    (t ∩ (e.source ∩ (extChartAt (𝓡 4) a).source)) = _
  rw [Measure.map_apply_of_aemeasurable hi
      (ht.inter (e.open_source.measurableSet.inter (isOpen_extChartAt_source a).measurableSet)),
    Measure.restrict_apply' e.open_target.measurableSet, hset]
  exact withDensity_apply _ (actual_native_chart_test_measurable G e a t ht)

/-- Equality with the ORIGINAL physical measure on every preferred-chart overlap. -/
theorem actual_original_volume_chart_overlap
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target)
    (a : ASDGeometry.Complement G) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    μ.restrict (e.source ∩ (extChartAt (𝓡 4) a).source) =
      (actualChartMetricMeasure G g e).restrict (e.source ∩ (extChartAt (𝓡 4) a).source) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  apply Measure.ext
  intro t ht
  rw [actual_original_volume_overlap_apply G g μ hμ e a t ht,
    actual_chart_metric_measure_overlap_apply G g e a t ht]
  have h := actual_physical_chart_density_integral G g e hEinv a (actualNativeChartTest G e a t)
    (actual_native_chart_test_measurable G e a t ht) (actual_native_chart_test_subset_overlap G e a t)
  rwa [actual_physical_chart_transition_test_image G e a t] at h

run_cmd recordBoundary "ACTUAL_ORIGINAL_VOLUME_LOCAL_OVERLAP_END"

/-- Countably many actual preferred-chart overlaps identify the local metric
measure with the ORIGINAL physical measure on the whole actual chart source. -/
theorem actual_original_volume_chart_restrict
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    μ.restrict e.source = (actualChartMetricMeasure G g e).restrict e.source := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let _ : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  let U : ASDGeometry.Complement G → Set (ASDGeometry.Complement G) :=
    fun a => (extChartAt (𝓡 4) a).source
  have ho : ∀ a, IsOpen (U a) := fun a => isOpen_extChartAt_source a
  have hc : (Set.univ : Set (ASDGeometry.Complement G)) ⊆ ⋃ a, U a := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨q,mem_extChartAt_source q⟩
  obtain ⟨S,hScount,hScov⟩ := isLindelof_univ.elim_countable_subcover U ho hc
  have hcover : (⋃ a ∈ S, U a) = Set.univ := Set.eq_univ_of_univ_subset hScov
  apply Measure.ext_of_biUnion_eq_univ hScount hcover
  intro a ha
  have hr₁ : (μ.restrict e.source).restrict (U a) = μ.restrict (e.source ∩ U a) := by
    rw [Measure.restrict_restrict (ho a).measurableSet,Set.inter_comm]
  have hr₂ : ((actualChartMetricMeasure G g e).restrict e.source).restrict (U a) =
      (actualChartMetricMeasure G g e).restrict (e.source ∩ U a) := by
    rw [Measure.restrict_restrict (ho a).measurableSet,Set.inter_comm]
  rw [hr₁,hr₂]
  exact actual_original_volume_chart_overlap G g μ hμ e hEinv a

/-- Genuine Riemannian coordinate-volume formula for the SAME original μ in
an actual physical chart, proved from its fixed preferred-chart contract. -/
theorem actual_original_volume_chart_map
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
    (hμ : ASDGeometry.MetricVolumeCondition G g μ)
    (e : OpenPartialHomeomorph (ASDGeometry.Complement G) (Model 4))
    (hEinv : ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 4) ∞ e.symm e.target) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    Measure.map e (μ.restrict e.source) =
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal (actualPhysicalChartDensity G g e z))).restrict e.target) := by
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  rw [actual_original_volume_chart_restrict G g μ hμ e hEinv]
  exact actual_chart_metric_measure_map G g e

run_cmd recordBoundary "ACTUAL_ORIGINAL_VOLUME_WHOLE_NATIVE_CHART_END"


/-- Coordinate measure of the original Raw normal chart is the literal native
cone sqrt-det measure, already proved to equal full-cover volume / nu. -/
theorem actual_raw_native_chart_coordinate_measure
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
    (((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (actualPhysicalChartDensity S.completion S.metricData.metric e z))).restrict
        e.target) = (actualNativeConeCoordinateVolume nu (S.metricData.surfaceMetrics p)
          (S.metricData.normalConnections p)).restrict e.target := by
  let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
  change (((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (actualPhysicalChartDensity S.completion S.metricData.metric e z))).restrict
        e.target) = (actualNativeConeCoordinateVolume nu (S.metricData.surfaceMetrics p)
          (S.metricData.normalConnections p)).restrict e.target
  unfold actualNativeConeCoordinateVolume
  rw [restrict_withDensity e.open_target.measurableSet,restrict_withDensity e.open_target.measurableSet]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
  have hz' : z ∈ (S.metricData.normalCharts p).chart.source ∩ {z | ASDGeometry.normalProjection z ≠ 0} := by
    rwa [actual_native_normal_coordinates_target] at hz
  have hN : ¬ (z 2 = 0 ∧ z 3 = 0) := fun h => hz'.2 ((actual_normal_projection_zero_iff z).mpr h)
  rw [actual_raw_native_physical_chart_density S hGeom hP p z hz'.1 hN,
    actual_native_cone_density_eq_cover_div_degree nu hGeom.metric.1 _ _ hz'.2]

theorem actual_raw_original_native_chart_volume_map
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
    Measure.map e (S.measure.restrict e.source) =
      (actualNativeConeCoordinateVolume nu (S.metricData.surfaceMetrics p)
        (S.metricData.normalConnections p)).restrict e.target := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
  have h := actual_original_volume_chart_map S.completion S.metricData.metric S.measure hGeom.volume e
    (actual_native_normal_coordinates_symm_smooth S.completion (S.metricData.normalCharts p) hP)
  rw [actual_raw_native_chart_coordinate_measure S hGeom hP p] at h
  exact h

theorem actual_raw_original_native_chart_volume_inverse_map
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
    Measure.map e.symm ((actualNativeConeCoordinateVolume nu (S.metricData.surfaceMetrics p)
      (S.metricData.normalConnections p)).restrict e.target) = S.measure.restrict e.source := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
  have h := actual_original_volume_chart_restrict S.completion S.metricData.metric S.measure hGeom.volume e
    (actual_native_normal_coordinates_symm_smooth S.completion (S.metricData.normalCharts p) hP)
  rw [actual_chart_metric_measure_restrict_source S.completion S.metricData.metric e] at h
  change S.measure.restrict e.source = Measure.map e.symm
    (((volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (actualPhysicalChartDensity S.completion S.metricData.metric e z))).restrict
        e.target) at h
  rw [actual_raw_native_chart_coordinate_measure S hGeom hP p] at h
  exact h.symm

theorem actual_native_cone_coordinate_volume_cover_preserving (n : ℕ) (hn : 0 < n)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) :
    MeasurePreserving (ASDGeometry.normalUniformizingCoordinates n)
      (actualNativeConeCoordinateVolume n b a) (actualNativeConeCoordinateVolume n b a) := by
  have hmp := actual_normal_uniformizing_coordinates_cover_volume_preserving n (ne_of_gt hn) b a ha
  rw [actual_native_cone_coordinate_volume_normalized n hn b a ha]
  refine ⟨hmp.measurable,?_⟩
  rw [Measure.map_smul _ hmp.measurable.aemeasurable,hmp.map_eq]

/-- The actual finite normal cover, followed by the SAME original physical
normal chart, sends its correctly normalized density to the ORIGINAL S.measure. -/
theorem actual_raw_original_uniformizing_volume_map
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
    let F := ASDGeometry.normalUniformizingCoordinates nu
    let μc := actualNativeConeCoordinateVolume nu (S.metricData.surfaceMetrics p)
      (S.metricData.normalConnections p)
    Measure.map (e.symm ∘ F) (μc.restrict (F ⁻¹' e.target)) = S.measure.restrict e.source := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let e := actualNativeNormalCoordinates S.completion (S.metricData.normalCharts p) hP
  let F := ASDGeometry.normalUniformizingCoordinates nu
  let μc := actualNativeConeCoordinateVolume nu (S.metricData.surfaceMetrics p)
    (S.metricData.normalConnections p)
  change Measure.map (e.symm ∘ F) (μc.restrict (F ⁻¹' e.target)) = S.measure.restrict e.source
  have hmp := actual_native_cone_coordinate_volume_cover_preserving nu hGeom.metric.1
    (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) (hGeom.metric.2.1.2.1 p)
  have hr : Measure.map F (μc.restrict (F ⁻¹' e.target)) = μc.restrict e.target := by
    have h := Measure.restrict_map_of_aemeasurable
      (show AEMeasurable F μc from hmp.measurable.aemeasurable) e.open_target.measurableSet
    rw [hmp.map_eq] at h
    exact h.symm
  have hi : AEMeasurable e.symm (Measure.map F (μc.restrict (F ⁻¹' e.target))) := by
    rw [hr]
    exact actual_physical_chart_inverse_aemeasurable S.completion e μc
  have hf : AEMeasurable F (μc.restrict (F ⁻¹' e.target)) := hmp.measurable.aemeasurable
  rw [← AEMeasurable.map_map_of_aemeasurable hi hf,hr]
  exact actual_raw_original_native_chart_volume_inverse_map S hGeom hP p

run_cmd recordBoundary "ACTUAL_ORIGINAL_RAW_UNIFORMIZING_VOLUME_TRANSPORT_END"


theorem actual_normal_uniformizing_projection_zero_iff (n : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z) = 0 ↔
      ASDGeometry.normalProjection z = 0 := by
  rw [actual_normal_uniformizing_coordinates_normal]
  constructor
  · intro h
    have hn := congrArg norm h
    rw [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm,norm_zero] at hn
    exact norm_eq_zero.mp hn
  · intro h
    apply norm_eq_zero.mp
    rw [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm,h,norm_zero]

theorem actual_original_uniformizing_domain_eq
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G)) :
    (ASDGeometry.normalUniformizingCoordinates n) ⁻¹'
      (actualNativeNormalCoordinates G C hP).target = ASDAdjoint.OffAxisSource (G := G) n C := by
  rw [actual_native_normal_coordinates_target,actual_off_axis_source_eq]
  ext z
  change (ASDGeometry.normalUniformizingCoordinates n z ∈ C.chart.source ∧
      ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates n z) ≠ 0) ↔
    (ASDGeometry.normalUniformizingCoordinates n z ∈ C.chart.source ∧ ASDGeometry.normalProjection z ≠ 0)
  exact and_congr Iff.rfl (not_congr (actual_normal_uniformizing_projection_zero_iff n z))

theorem actual_original_uniformizing_physical_point_eq
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (hP : Nonempty (ASDGeometry.Complement G))
    (z : ASDAdjoint.OffAxisSource (G := G) n C) :
    (actualNativeNormalCoordinates G C hP).symm (ASDGeometry.normalUniformizingCoordinates n z.val) =
      ASDAdjoint.coverPoint n C z := by
  have hz : ASDGeometry.normalUniformizingCoordinates n z.val ∈
      (actualNativeNormalCoordinates G C hP).target := by
    change z.val ∈ (ASDGeometry.normalUniformizingCoordinates n) ⁻¹'
      (actualNativeNormalCoordinates G C hP).target
    rw [actual_original_uniformizing_domain_eq]
    exact z.property
  apply Subtype.ext
  exact actual_native_normal_coordinates_symm_value G C hP hz

run_cmd recordBoundary "ACTUAL_ORIGINAL_OFFAXIS_DOMAIN_COVERPOINT_BINDING_END"


/-- Full-axis smooth positive density for the correctly normalized actual
physical cover. Unlike a punctured native-coordinate expression, it stays
strictly positive on the normal axis. -/
def actualNormalizedCoverDensity (n : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) : ℝ := actualCoverDensity n b a z / (n : ℝ)

theorem actual_normalized_cover_density_pos (n : ℕ) (hn : 0 < n)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    0 < actualNormalizedCoverDensity n b a z :=
  div_pos (actual_cover_density_pos n b a z) (by exact_mod_cast hn)

theorem actual_normalized_cover_density_smooth (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (actualNormalizedCoverDensity n b a) :=
  (actual_cover_density_smooth n b a ha).div_const (n : ℝ)

theorem actual_native_cone_volume_eq_positive_density (n : ℕ) (hn : 0 < n)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ) :
    actualNativeConeCoordinateVolume n b a = (volume : Measure (Model 4)).withDensity
      (fun z => ENNReal.ofReal (actualNormalizedCoverDensity n b a z)) := by
  unfold actualNativeConeCoordinateVolume
  apply withDensity_congr_ae
  filter_upwards [actual_normal_coordinate_off_axis_ae] with z hz
  rw [actual_native_cone_density_eq_cover_div_degree n hn b a hz]
  rfl

/-- The ORIGINAL physical volume, through the SAME actual atlas chart and
cover, with its concrete full-axis positive smooth density. -/
theorem actual_raw_original_atlas_smooth_cover_volume_map
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts p).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let ρ := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    Measure.map (e.symm ∘ ASDGeometry.normalUniformizingCoordinates nu)
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict
        (ASDAdjoint.OffAxisSource (G := S.completion) nu C)) = S.measure.restrict e.source := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have h := actual_raw_original_uniformizing_volume_map S hGeom hP p
  dsimp only at h
  rw [actual_native_cone_volume_eq_positive_density nu hGeom.metric.1,
    actual_original_uniformizing_domain_eq] at h
  dsimp only
  rw [hGeom.atlasReduction.1 p]
  exact h


theorem actual_raw_positive_smooth_physical_cover_density
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions) (p : Completion.Surface d) :
    let ρ := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    ContDiff ℝ ∞ ρ ∧ Measurable ρ ∧ ∀ z, 0 < ρ z := by
  have ha := hGeom.metric.2.1.2.1 p
  exact ⟨actual_normalized_cover_density_smooth nu _ _ ha,
    (actual_normalized_cover_density_smooth nu _ _ ha).continuous.measurable,
    actual_normalized_cover_density_pos nu hGeom.metric.1 _ _⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_RAW_POSITIVE_SMOOTH_COVER_DENSITY_END"


theorem actual_original_off_axis_source_open
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpen (ASDAdjoint.OffAxisSource (G := G) n C) := by
  rw [actual_off_axis_source_eq]
  exact (ASDGeometry.uniformizingSource_isOpen G n C).inter
    ((isOpen_ne : IsOpen {w : Model 2 | w ≠ 0}).preimage ASDGeometry.normalProjection.continuous)

theorem actual_original_cover_point_continuous
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    Continuous (ASDAdjoint.coverPoint n C) := by
  have hc := C.chart.continuousOn.comp_continuous
    ((ASDGeometry.normalUniformizingCoordinates_continuous n).comp
      (continuous_subtype_val : Continuous (Subtype.val : ASDAdjoint.OffAxisSource (G := G) n C → Model 4)))
    (fun z => z.property.1)
  exact hc.subtype_mk (fun z => z.property.2)

/-- Genuine Lp pullback input: the ORIGINAL coverPoint on its ORIGINAL
OffAxisSource is measure-preserving for the actual full-axis smooth physical
density, with the finite-sheet factor already included. -/
theorem actual_raw_original_cover_point_measurePreserving
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts p).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let ρ := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    MeasurePreserving (ASDAdjoint.coverPoint nu C)
      (Measure.comap (Subtype.val : ASDAdjoint.OffAxisSource (G := S.completion) nu C → Model 4)
        ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))))
      (S.measure.restrict e.source) := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let _ : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  let C := (S.atlas.charts p).chart
  let e := actualNativeNormalCoordinates S.completion C hP
  let F := ASDGeometry.normalUniformizingCoordinates nu
  let ρ := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
  let μc := (volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))
  let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C
  let Ψ := e.symm ∘ F
  have hU : MeasurableSet U := (actual_original_off_axis_source_open S.completion nu C).measurableSet
  have hΨcont : ContinuousOn Ψ U := by
    apply e.symm.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous nu).continuousOn
    intro z hz
    change z ∈ F ⁻¹' e.target
    rw [actual_original_uniformizing_domain_eq]
    exact hz
  have hΨ : AEMeasurable Ψ (μc.restrict U) := hΨcont.aemeasurable hU
  have hΨ' : AEMeasurable Ψ (Measure.map (Subtype.val : U → Model 4)
      (Measure.comap (Subtype.val : U → Model 4) μc)) := by
    rw [map_comap_subtype_coe hU]
    exact hΨ
  refine ⟨(actual_original_cover_point_continuous S.completion nu C).measurable,?_⟩
  change Measure.map (ASDAdjoint.coverPoint nu C)
    (Measure.comap (Subtype.val : U → Model 4) μc) = S.measure.restrict e.source
  calc
    Measure.map (ASDAdjoint.coverPoint nu C) (Measure.comap (Subtype.val : U → Model 4) μc) =
        Measure.map (Ψ ∘ (Subtype.val : U → Model 4)) (Measure.comap (Subtype.val : U → Model 4) μc) := by
      congr 1
      funext z
      exact (actual_original_uniformizing_physical_point_eq S.completion nu C hP z).symm
    _ = Measure.map Ψ (Measure.map (Subtype.val : U → Model 4)
        (Measure.comap (Subtype.val : U → Model 4) μc)) :=
      (AEMeasurable.map_map_of_aemeasurable hΨ' measurable_subtype_coe.aemeasurable).symm
    _ = Measure.map Ψ (μc.restrict U) := by rw [map_comap_subtype_coe hU]
    _ = S.measure.restrict e.source := actual_raw_original_atlas_smooth_cover_volume_map S hGeom hP p

run_cmd recordBoundary "ACTUAL_ORIGINAL_COVERPOINT_MEASURE_PRESERVING_END"


/-- Exact physical L2 pullback through the ORIGINAL coverPoint. This applies
in particular to the fixed finite-dimensional native jet readouts. -/
theorem actual_raw_original_cover_point_L2_pullback
    {E : Type} [NormedAddCommGroup E]
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion)) (p : Completion.Surface d) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := (S.atlas.charts p).chart
    let e := actualNativeNormalCoordinates S.completion C hP
    let ρ := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let μc := Measure.comap (Subtype.val : ASDAdjoint.OffAxisSource (G := S.completion) nu C → Model 4)
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z)))
    ∀ f : ASDGeometry.Complement S.completion → E,
      MemLp f (2 : ℝ≥0∞) (S.measure.restrict e.source) →
      MemLp (f ∘ ASDAdjoint.coverPoint nu C) (2 : ℝ≥0∞) μc ∧
        eLpNorm (f ∘ ASDAdjoint.coverPoint nu C) (2 : ℝ≥0∞) μc =
          eLpNorm f (2 : ℝ≥0∞) (S.measure.restrict e.source) := by
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  dsimp only
  intro f hf
  have hmp := actual_raw_original_cover_point_measurePreserving S hGeom hP p
  exact ⟨hf.comp_measurePreserving hmp,eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp⟩

run_cmd recordBoundary "ACTUAL_ORIGINAL_PHYSICAL_L2_COVER_PULLBACK_END"

section ActualPhysicalTensorNorm

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

/-- Exact finite ONB expansion of a multilinear tensor, for every finite order. -/
theorem actual_tensor_orthonormal_expansion {n p : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin n) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F) (v : Fin p → E) :
    T v = ∑ a : Fin p → Fin n, (∏ j, b.repr (v j) (a j)) • T (fun j => b (a j)) := by
  classical
  calc
    T v = T (fun j => ∑ i : Fin n, b.repr (v j) i • b i) := by
      congr 1
      funext j
      exact (b.sum_repr (v j)).symm
    _ = ∑ a : Fin p → Fin n, (∏ j, b.repr (v j) (a j)) • T (fun j => b (a j)) := by
      rw [T.map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      exact T.map_smul_univ _ _

theorem actual_tensor_coefficient_product_parseval {n p : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin n) ℝ E) (v : Fin p → E) :
    (∑ a : Fin p → Fin n, (∏ j, b.repr (v j) (a j)) ^ 2) = ∏ j, ‖v j‖ ^ 2 := by
  classical
  simp_rw [← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (j : Fin p) (i : Fin n) => (b.repr (v j) i) ^ 2)]
  apply Finset.prod_congr rfl
  intro j hj
  have h := congrArg (fun x : ℝ => x ^ 2) (b.repr.norm_map (v j))
  simpa only [EuclideanSpace.real_norm_sq_eq] using h

/-- Hilbert--Schmidt controls actual tensor evaluation with its physical
argument norms. No native-coordinate norm is substituted. -/
theorem actual_tensor_eval_le_HS {n p : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis (Fin n) ℝ E)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F)
    (H : ℝ) (hH : 0 ≤ H)
    (hHS : (∑ a : Fin p → Fin n, ‖T (fun j => b (a j))‖ ^ 2) ≤ H ^ 2)
    (v : Fin p → E) : ‖T v‖ ≤ H * ∏ j, ‖v j‖ := by
  classical
  let c : (Fin p → Fin n) → ℝ := fun a => |∏ j, b.repr (v j) (a j)|
  let t : (Fin p → Fin n) → ℝ := fun a => ‖T (fun j => b (a j))‖
  have hc : 0 ≤ ∑ a, c a * t a :=
    Finset.sum_nonneg fun a ha => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have heval : ‖T v‖ ≤ ∑ a, c a * t a := by
    rw [actual_tensor_orthonormal_expansion b T v]
    calc
      ‖∑ a : Fin p → Fin n, (∏ j, b.repr (v j) (a j)) • T (fun j => b (a j))‖ ≤
          ∑ a : Fin p → Fin n, ‖(∏ j, b.repr (v j) (a j)) • T (fun j => b (a j))‖ := norm_sum_le _ _
      _ = ∑ a, c a * t a := by simp only [norm_smul,Real.norm_eq_abs,c,t]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c t
  have hcp : (∑ a, c a ^ 2) = ∏ j, ‖v j‖ ^ 2 := by
    simp only [c,sq_abs]
    exact actual_tensor_coefficient_product_parseval b v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hH (Finset.prod_nonneg fun j hj => norm_nonneg _))).mp
  calc
    ‖T v‖ ^ 2 ≤ (∑ a, c a * t a) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hc).mpr heval
    _ ≤ (∑ a, c a ^ 2) * ∑ a, t a ^ 2 := hcs
    _ = (∏ j, ‖v j‖ ^ 2) * ∑ a, t a ^ 2 := by rw [hcp]
    _ ≤ (∏ j, ‖v j‖ ^ 2) * H ^ 2 :=
      mul_le_mul_of_nonneg_left hHS (Finset.prod_nonneg fun j hj => sq_nonneg _)
    _ = (H * ∏ j, ‖v j‖) ^ 2 := by rw [Finset.prod_pow,mul_pow];ring


/-- The HS bound with the actual original Raw metric, adjoint bundle and CFC
native-jet readout. Its argument norms are the ORIGINAL physical metric norms. -/
theorem actual_raw_tensor_eval_physical_HS
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (q : ASDGeometry.Complement S.completion)
    {r p : ℕ} (b : Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q))
    (v : Fin p → TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ‖T v‖ ≤
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q b T‖ *
          ∏ j, ‖(PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q).symm (v j)‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let B := CFCMetricReadout.originalMetricONB S.metricData.metric q
  let Tp := PhysicalTangentMetric.PhysicalTangent.physicalTensor S.metricData.metric q T
  have hs := CFCMetricReadout.originalTensorReadout_norm_sq (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q b B T
  exact actual_tensor_eval_le_HS B Tp _ (norm_nonneg _) hs.symm.le
    (fun j => (PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q).symm (v j))


/-- The original physical norm of each genuine cover tangent is exactly read
by the already constructed SAME full-axis metric value. -/
theorem actual_raw_cover_tangent_physical_norm_sq
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ‖(PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)).symm
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v)‖ ^ 2 =
      actualCoverMetricValue nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val v v := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  rw [PhysicalTangentMetric.PhysicalTangent.norm_sq_eq_g]
  exact actual_raw_metric_has_exact_full_cover_value S hGeom s z v v

theorem actual_cover_metric_gram_uniform_compact_diag_bound (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (L : Set (Model 4)) (hL : IsCompact L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ L, ∀ i : Fin 4, actualCoverMetricGram n b a z i i ≤ B := by
  have hs : ContDiff ℝ ∞ (fun z => ∑ i : Fin 4, actualCoverMetricGram n b a z i i) :=
    ContDiff.sum fun i hi => actual_cover_metric_pairing_smooth n b a ha _ _
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro z hz i
  calc
    actualCoverMetricGram n b a z i i ≤ ∑ j : Fin 4, actualCoverMetricGram n b a z j j :=
      Finset.single_le_sum (f := fun j : Fin 4 => actualCoverMetricGram n b a z j j)
        (fun j hj => (actual_cover_metric_gram_posDef n b a z).diag_pos.le)
        (Finset.mem_univ i)
    _ ≤ ‖∑ j : Fin 4, actualCoverMetricGram n b a z j j‖ := le_abs_self _
    _ ≤ M := hM z hz
    _ ≤ max 1 M := le_max_right _ _

/-- Compact cover sets have uniformly bounded ORIGINAL physical tangent
frames, including arbitrarily close to the original normal axis. -/
theorem actual_raw_cover_frame_uniform_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ L → ∀ i : Fin 4,
        ‖(PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric
            (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)).symm
              (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
                (EuclideanSpace.basisFun (Fin 4) ℝ i))‖ ≤ B := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨B,hB,hbound⟩ := actual_cover_metric_gram_uniform_compact_diag_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s) L hL
  refine ⟨B,hB,?_⟩
  intro z hz i
  apply (sq_le_sq₀ (norm_nonneg _) (le_trans zero_le_one hB)).mp
  rw [actual_raw_cover_tangent_physical_norm_sq S hGeom s z]
  change actualCoverMetricGram nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) z.val i i ≤ B ^ 2
  exact (hbound z.val hz i).trans (by nlinarith [sq_nonneg (B - 1)])


/-- Uniform on an actual compact cover set, for every finite tensor order;
the geometric bound is independent of the tensor and its original jet order. -/
theorem actual_raw_cover_tensor_uniform_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 1 ≤ B ∧ ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ L → ∀ (r p : ℕ) (b : Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
        (T : ContinuousMultilinearMap ℝ
          (fun _ : Fin p => TangentSpace (𝓡 4) (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))
          (ASDAdjoint.Fiber S.bundle (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)))
        (a : Fin p → Fin 4),
        ‖T (fun j => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
          (EuclideanSpace.basisFun (Fin 4) ℝ (a j)))‖ ≤ B ^ p *
            ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
              ASDAdjoint.AdjointModel S.metricData.metric
                (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) b T‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hframe⟩ := actual_raw_cover_frame_uniform_compact_bound S hGeom s L hL
  refine ⟨B,hB,?_⟩
  intro z hz r p b T a
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let v : Fin p → TangentSpace (𝓡 4) q := fun j =>
    ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.basisFun (Fin 4) ℝ (a j))
  let H := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q b T‖
  have hp : (∏ j, ‖(PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q).symm (v j)‖) ≤ B ^ p := by
    calc
      _ ≤ ∏ _j : Fin p, B := Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
        (fun j hj => hframe z hz (a j))
      _ = B ^ p := by simp
  calc
    ‖T v‖ ≤ H * ∏ j, ‖(PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric q).symm (v j)‖ :=
      actual_raw_tensor_eval_physical_HS S q b T v
    _ ≤ H * B ^ p := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = B ^ p * H := mul_comm _ _


/-- The actual smooth orbifold lift, with the original physical fiber isometry,
not an independently chosen coordinate field, has locally L2 tensor components
whenever the original physical Hilbert--Schmidt readout is L2. -/
theorem actual_raw_original_tensor_lift_component_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    let C := S.atlas.charts s
    let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
    let rho := actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    let muc := Measure.comap (Subtype.val : U → Model 4)
      ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (rho z)))
    ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C p T)
      (r : ℕ) (b : Basis (Fin r) ℝ ASDAdjoint.AdjointModel),
      MemLp (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q b (T q)‖) (2 : ℝ≥0∞) S.measure →
      ∀ a : Fin p → Fin 4,
        MemLp (fun z : U => originalOrbifoldTensorLift S.bundle C p T hT z.val
          (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))) (2 : ℝ≥0∞)
            (muc.restrict {z : U | z.val ∈ L}) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let C := S.atlas.charts s
  let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
  dsimp only
  intro p T hT r b hmem a
  obtain ⟨B,hB,hbound⟩ := actual_raw_cover_tensor_uniform_compact_bound S hGeom s L hL
  have hpull := (actual_raw_original_cover_point_L2_pullback S hGeom hP s
    (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q b (T q)‖) (hmem.restrict _)).1
  have hfcont : Continuous (fun z : U => originalOrbifoldTensorLift S.bundle C p T hT z.val) :=
    (original_orbifold_tensor_lift_smooth S.bundle C p T hT).continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.property.1)
  have hc : Continuous (fun z : U => originalOrbifoldTensorLift S.bundle C p T hT z.val
      (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))) :=
    (continuous_eval_const _).comp hfcont
  apply ((hpull.restrict _).const_mul (B ^ p)).mono' hc.aestronglyMeasurable
  filter_upwards [ae_restrict_mem ((hL.isClosed.measurableSet).preimage measurable_subtype_coe)] with z hz
  rw [original_orbifold_tensor_lift_value, LinearIsometryEquiv.norm_map]
  exact hbound z hz r p b (T (ASDAdjoint.coverPoint nu C.chart z)) a


/-- The true removed normal plane is null for every absolutely continuous
cover density. Thus actual off-axis L2 components determine full-axis L2 data. -/
theorem actual_full_cover_local_L2_of_off_axis
    {F : Type v} [NormedAddCommGroup F]
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (n : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (rho : Model 4 → ℝ≥0∞) (L : Set (Model 4)) (hL : MeasurableSet L)
    (f : Model 4 → F) :
    MemLp (fun z : ASDAdjoint.OffAxisSource (G := G) n C => f z.val) (2 : ℝ≥0∞)
      ((Measure.comap (Subtype.val : ASDAdjoint.OffAxisSource (G := G) n C → Model 4)
        ((volume : Measure (Model 4)).withDensity rho)).restrict {z | z.val ∈ L}) →
    MemLp f (2 : ℝ≥0∞)
      (((volume : Measure (Model 4)).withDensity rho).restrict
        (L ∩ ASDGeometry.uniformizingSource G n C)) := by
  let U := ASDAdjoint.OffAxisSource (G := G) n C
  let mu := (volume : Measure (Model 4)).withDensity rho
  have hU : MeasurableSet U := (actual_original_off_axis_source_open G n C).measurableSet
  let i : U → Model 4 := Subtype.val
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hU
  intro hf
  have hmap : Measure.map i ((Measure.comap i mu).restrict (i ⁻¹' L)) =
      mu.restrict (L ∩ U) := by
    rw [← hi.restrict_map, map_comap_subtype_coe hU, Measure.restrict_restrict hL]
  have hfull : MemLp f (2 : ℝ≥0∞) (mu.restrict (L ∩ U)) := by
    rw [← hmap]
    exact hi.memLp_map_measure_iff.mpr hf
  have haxis : ∀ᵐ z ∂mu, ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using
      (withDensity_absolutelyContinuous (volume : Measure (Model 4)) rho)
        actual_normal_coordinate_axis_volume_zero
  have hsets : (L ∩ U) =ᵐ[mu] (L ∩ ASDGeometry.uniformizingSource G n C) := by
    filter_upwards [haxis] with z hz
    apply propext
    change (z ∈ L ∧ z ∈ U) ↔ (z ∈ L ∧ z ∈ ASDGeometry.uniformizingSource G n C)
    dsimp only [U]
    rw [actual_off_axis_source_eq]
    simp only [Set.mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hz⟩⟩
  rwa [Measure.restrict_congr_set hsets] at hfull

/-- No analytic input is added: the original finite-native-jet core already
supplies the physical tensor L2 norm at jet order zero. -/
theorem actual_raw_original_core_physical_tensor_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MemLp (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖)
        (2 : ℝ≥0∞) S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hmem := (a.val.property.2 ⟨0,Nat.zero_lt_succ k⟩).norm
  have hzero (q : ASDGeometry.Complement S.completion) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q) := by
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    ext index
    simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul,
      CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      FiberBundle.extend_apply_self]
  simpa only [hzero] using hmem

/-- Every original OrbifoldCore tensor has actual full-axis cover component
L2 values in the positive smooth ORIGINAL physical cover density. -/
theorem actual_raw_original_core_full_axis_component_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (alpha : Fin p → Fin 4) :
    MemLp (fun z : Model 4 => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p
      a.val.val (a.property s) z (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j)))
      (2 : ℝ≥0∞)
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))).restrict
            (L ∩ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) := by
  apply actual_full_cover_local_L2_of_off_axis S.completion nu (S.atlas.charts s).chart _ L
    hL.isClosed.measurableSet
  exact actual_raw_original_tensor_lift_component_L2 S hGeom hP s L hL p a.val.val
    (a.property s) ASDDomains.coefficientDimension ASDDomains.coefficientBasis
      (actual_raw_original_core_physical_tensor_L2 S p k a) alpha


/-- Joint continuity in the actual cover point and tangent vector, retaining
all original normal-connection cross terms. -/
theorem actual_cover_metric_quadratic_continuous (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) :
    Continuous (fun x : Model 4 × Model 4 => actualCoverMetricValue n b a x.1 x.2 x.2) := by
  have hT1 : Continuous (fun x : Model 4 × Model 4 => actualTangentialCoordinateProjection x.1) :=
    actualTangentialCoordinateProjection.continuous.comp continuous_fst
  have hT2 : Continuous (fun x : Model 4 × Model 4 => actualTangentialCoordinateProjection x.2) :=
    actualTangentialCoordinateProjection.continuous.comp continuous_snd
  have hbase : Continuous (fun x : Model 4 × Model 4 => actualSurfaceMetricPairing b
      (actualTangentialCoordinateProjection x.1) (actualTangentialCoordinateProjection x.2)
        (actualTangentialCoordinateProjection x.2)) := by
    have hexp : (fun x : Model 4 × Model 4 => actualSurfaceMetricPairing b
        (actualTangentialCoordinateProjection x.1) (actualTangentialCoordinateProjection x.2)
          (actualTangentialCoordinateProjection x.2)) =
        (fun x : Model 4 × Model 4 => ∑ i : Fin 2, ∑ j : Fin 2,
          (actualTangentialCoordinateProjection x.2) i * (actualTangentialCoordinateProjection x.2) j *
            actualSurfaceMetricPairing b (actualTangentialCoordinateProjection x.1)
              (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
      funext fun x => actual_surface_metric_pairing_expansion b _ _ _
    rw [hexp]
    apply continuous_finsetSum
    intro i hi
    apply continuous_finsetSum
    intro j hj
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hT2).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hT2)).mul
      ((actual_surface_metric_coefficients_smooth b i j).continuous.comp hT1)
  have hC : Continuous (fun x : Model 4 × Model 4 => actualNormalCoverCoframe n a x.1 x.2) :=
    (((actual_normal_cover_coframe_smooth n a ha).1.continuous).comp continuous_fst).clm_apply continuous_snd
  have hN := ASDGeometry.normalProjection.continuous.comp hC
  exact hbase.add (hN.inner hN)

/-- A strictly positive uniform quadratic lower bound on every actual compact
cover set, including the axis; no puncture-dependent constant is used. -/
theorem actual_cover_metric_uniform_compact_coercivity (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (L : Set (Model 4)) (hL : IsCompact L) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ L, ∀ v : Model 4,
      c * ‖v‖ ^ 2 ≤ actualCoverMetricValue n b a z v v := by
  let Q : Model 4 × Model 4 → ℝ := fun x => actualCoverMetricValue n b a x.1 x.2 x.2
  obtain ⟨c,hc,hcQ⟩ := (hL.prod (isCompact_sphere (0 : Model 4) 1)).exists_forall_le'
    (actual_cover_metric_quadratic_continuous n b a ha).continuousOn (a := (0 : ℝ)) (by
      intro x hx
      apply actual_cover_metric_value_positive
      intro hv
      have hn : ‖x.2‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx.2
      simp [hv] at hn)
  refine ⟨c,hc,?_⟩
  intro z hz v
  by_cases hv : v = 0
  · subst v
    simp [actualCoverMetricValue]
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : Model 4 := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : Model 4) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right, w, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ (ne_of_gt hvn)]
  have hunit := hcQ (z,w) ⟨hz,hw⟩
  have hscale : actualCoverMetricValue n b a z w w =
      (‖v‖⁻¹) ^ 2 * actualCoverMetricValue n b a z v v := by
    change actualCoverMetricBilinForm n b a z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) =
      (‖v‖⁻¹) ^ 2 * actualCoverMetricBilinForm n b a z v v
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
    ring
  have heq : ‖v‖ ^ 2 * actualCoverMetricValue n b a z w w = actualCoverMetricValue n b a z v v := by
    rw [hscale]
    field_simp [ne_of_gt hvn]
  have hmul := mul_le_mul_of_nonneg_left hunit (sq_nonneg ‖v‖)
  change ‖v‖ ^ 2 * c ≤ ‖v‖ ^ 2 * actualCoverMetricValue n b a z w w at hmul
  rw [heq] at hmul
  simpa only [mul_comm] using hmul


theorem actual_raw_cover_tangent_bijective
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Function.Bijective (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have hinj : Function.Injective (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v = 0 at hv
    by_contra hne
    have hpos := actual_cover_metric_value_positive nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z.val v hne
    have hsq := actual_raw_cover_tangent_physical_norm_sq S hGeom s z v
    rw [hv, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    linarith
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z).toLinearMap) (by rfl)).mp hinj⟩

/-- The actual covering differential as an isomorphism into the ORIGINAL
physical tangent Hilbert space, with no change to its pointwise values. -/
def actualPhysicalCoverFrameEquiv
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Model 4 ≃L[ℝ] PhysicalTangentMetric.PhysicalTangent S.metricData.metric
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  exact (LinearEquiv.ofBijective (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (actual_raw_cover_tangent_bijective S hGeom s z)).toContinuousLinearEquiv.trans
      (PhysicalTangentMetric.PhysicalTangent.toNativeCL S.metricData.metric
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)).symm

theorem actual_physical_cover_frame_equiv_apply
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    actualPhysicalCoverFrameEquiv S hGeom s z v =
      (PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)).symm
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v) := rfl

theorem actual_raw_cover_frame_inverse_uniform_compact_coercivity
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ c : ℝ, 0 < c ∧ ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ L → ∀ w : PhysicalTangentMetric.PhysicalTangent S.metricData.metric
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z),
        c * ‖(actualPhysicalCoverFrameEquiv S hGeom s z).symm w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨c,hc,hbound⟩ := actual_cover_metric_uniform_compact_coercivity nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s) L hL
  refine ⟨c,hc,?_⟩
  intro z hz w
  have h := hbound z.val hz ((actualPhysicalCoverFrameEquiv S hGeom s z).symm w)
  rw [← actual_raw_cover_tangent_physical_norm_sq S hGeom s z,
    ← actual_physical_cover_frame_equiv_apply S hGeom s z, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h


theorem actual_four_dim_HS_sum_bound {p : ℕ}
    {F : Type v} [NormedAddCommGroup F]
    (f : (Fin p → Fin 4) → F) (H : ℝ) (hH : 0 ≤ H) (hf : ∀ a, ‖f a‖ ≤ H) :
    (∑ a : Fin p → Fin 4, ‖f a‖ ^ 2) ≤ ((2 : ℝ) ^ p * H) ^ 2 := by
  calc
    _ ≤ ∑ _a : Fin p → Fin 4, H ^ 2 :=
      Finset.sum_le_sum fun a ha => (sq_le_sq₀ (norm_nonneg _) hH).mpr (hf a)
    _ = (4 : ℝ) ^ p * H ^ 2 := by simp
    _ = ((2 : ℝ) ^ p * H) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm p 2, pow_mul]
      norm_num

theorem actual_tensor_opNorm_le_uniform_four_frame_bound {p : ℕ}
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) F)
    (H : ℝ) (hH : 0 ≤ H)
    (hf : ∀ a : Fin p → Fin 4, ‖T (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (a j))‖ ≤ H) :
    ‖T‖ ≤ (2 : ℝ) ^ p * H := by
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (pow_nonneg (by norm_num) p) hH)
  intro v
  exact actual_tensor_eval_le_HS (EuclideanSpace.basisFun (Fin 4) ℝ) T _
    (mul_nonneg (pow_nonneg (by norm_num) p) hH)
      (actual_four_dim_HS_sum_bound _ H hH hf) v

theorem actual_raw_tensor_HS_le_uniform_physical_ONB_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (q : ASDGeometry.Complement S.completion)
    {r p : ℕ} (b : Basis (Fin r) ℝ ASDAdjoint.AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q))
      (H : ℝ), 0 ≤ H →
      (∀ a : Fin p → Fin 4,
        ‖PhysicalTangentMetric.PhysicalTangent.physicalTensor S.metricData.metric q T
          (fun j => CFCMetricReadout.originalMetricONB S.metricData.metric q (a j))‖ ≤ H) →
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q b T‖ ≤ (2 : ℝ) ^ p * H := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro T H hH hf
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) p) hH)).mp
  rw [CFCMetricReadout.originalTensorReadout_norm_sq _ _ _ _ (CFCMetricReadout.originalMetricONB S.metricData.metric q)]
  exact actual_four_dim_HS_sum_bound _ H hH hf

theorem actual_raw_cover_frame_inverse_uniform_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ L → ∀ w : PhysicalTangentMetric.PhysicalTangent S.metricData.metric
        (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z),
        ‖(actualPhysicalCoverFrameEquiv S hGeom s z).symm w‖ ≤ C * ‖w‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  obtain ⟨c,hc,hbound⟩ := actual_raw_cover_frame_inverse_uniform_compact_coercivity S hGeom s L hL
  let C := c⁻¹ + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith [inv_pos.mpr hc]
  have hcC : 1 ≤ c * C ^ 2 := by
    have heq : c * C ^ 2 = c + 2 + c⁻¹ := by
      dsimp only [C]
      field_simp [ne_of_gt hc]
      ring
    rw [heq]
    linarith [inv_pos.mpr hc]
  refine ⟨C,hC,?_⟩
  intro z hz w
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_trans zero_le_one hC) (norm_nonneg _))).mp
  rw [mul_pow]
  have h1 := mul_le_mul_of_nonneg_right hcC
    (sq_nonneg ‖(actualPhysicalCoverFrameEquiv S hGeom s z).symm w‖)
  have h2 := mul_le_mul_of_nonneg_left (hbound z hz w) (sq_nonneg C)
  nlinarith only [h1,h2]


theorem actual_physical_cover_frame_inverse_native_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ w : PhysicalTangentMetric.PhysicalTangent S.metricData.metric
      (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z),
      ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z
        ((actualPhysicalCoverFrameEquiv S hGeom s z).symm w) =
          PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric
            (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) w := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  intro w
  have h := (actualPhysicalCoverFrameEquiv S hGeom s z).apply_symm_apply w
  rw [actual_physical_cover_frame_equiv_apply] at h
  have h' := congrArg (PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric
    (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)) h
  simpa only [LinearEquiv.apply_symm_apply] using h'

set_option synthInstance.maxHeartbeats 100000 in
/-- The literal original smooth lift and original intrinsic physical HS readout
have uniform two-sided tensor norm bounds on compact cover sets, simultaneously
for every finite order. Both constants come from the SAME actual cover metric. -/
theorem actual_raw_original_tensor_lift_two_sided_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧
      ∀ (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) p T)
        (r : ℕ) (b : Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
        ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val‖ ≤ B ^ p *
          ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric
              (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) b (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))‖ ∧
        ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
            ASDAdjoint.AdjointModel S.metricData.metric
              (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z) b (T (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))‖ ≤
          C ^ p * ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hforward⟩ := actual_raw_cover_tensor_uniform_compact_bound S hGeom s L hL
  obtain ⟨C,hC,hinverse⟩ := actual_raw_cover_frame_inverse_uniform_compact_bound S hGeom s L hL
  refine ⟨2 * B,2 * C,by linarith,by linarith,?_⟩
  intro p T hT r b z hz
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let f := originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p T hT z.val
  let H := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q b (T q)‖
  constructor
  · have hf : ∀ alpha : Fin p → Fin 4,
        ‖f (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (alpha j))‖ ≤ B ^ p * H := by
      intro alpha
      rw [original_orbifold_tensor_lift_value,LinearIsometryEquiv.norm_map]
      exact hforward z hz r p b (T q) alpha
    have h := actual_tensor_opNorm_le_uniform_four_frame_bound f (B ^ p * H)
      (mul_nonneg (pow_nonneg (le_trans zero_le_one hB) _) (norm_nonneg _)) hf
    calc
      ‖f‖ ≤ (2 : ℝ) ^ p * (B ^ p * H) := h
      _ = (2 * B) ^ p * H := by rw [mul_pow]; ring
  · have hf : ∀ alpha : Fin p → Fin 4,
        ‖PhysicalTangentMetric.PhysicalTangent.physicalTensor S.metricData.metric q (T q)
          (fun j => CFCMetricReadout.originalMetricONB S.metricData.metric q (alpha j))‖ ≤ ‖f‖ * C ^ p := by
      intro alpha
      let w := fun j => CFCMetricReadout.originalMetricONB S.metricData.metric q (alpha j)
      let v := fun j => (actualPhysicalCoverFrameEquiv S hGeom s z).symm (w j)
      have hv (j : Fin p) : ‖v j‖ ≤ C := by
        have h := hinverse z hz (w j)
        have hw : ‖w j‖ = 1 := (CFCMetricReadout.originalMetricONB S.metricData.metric q).norm_eq_one (alpha j)
        calc
          ‖v j‖ ≤ C * ‖w j‖ := h
          _ = C := by rw [hw,mul_one]
      have hvalue : f v = (S.atlas.charts s).fiberIsometry z
          (PhysicalTangentMetric.PhysicalTangent.physicalTensor S.metricData.metric q (T q) w) := by
        rw [original_orbifold_tensor_lift_value, PhysicalTangentMetric.PhysicalTangent.physicalTensor_apply]
        congr 1
        apply congrArg (T q)
        funext j
        exact actual_physical_cover_frame_inverse_native_value S hGeom s z (w j)
      have hnorm := f.le_opNorm_mul_prod_of_le hv
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnorm
      rw [hvalue,LinearIsometryEquiv.norm_map] at hnorm
      exact hnorm
    have h := actual_raw_tensor_HS_le_uniform_physical_ONB_bound S q b (T q) (‖f‖ * C ^ p)
      (mul_nonneg (norm_nonneg f) (pow_nonneg (le_trans zero_le_one hC) _)) hf
    calc
      H ≤ (2 : ℝ) ^ p * (‖f‖ * C ^ p) := h
      _ = (2 * C) ^ p * ‖f‖ := by rw [mul_pow]; ring


/-- L2 of the whole literal coordinate tensor in its usual multilinear norm,
from the original physical core, with its actual full-axis density. -/
theorem actual_raw_original_core_full_axis_tensor_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    MemLp (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) p a.val.val (a.property s))
      (2 : ℝ≥0∞)
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))).restrict
            (L ∩ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let C := S.atlas.charts s
  let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
  apply actual_full_cover_local_L2_of_off_axis (F := ContinuousMultilinearMap ℝ
    (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) S.completion nu C.chart
    (fun z => ENNReal.ofReal (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
      (S.metricData.normalConnections s) z)) L hL.isClosed.measurableSet
      (originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s))
  obtain ⟨B,D,hB,hD,hbound⟩ := actual_raw_original_tensor_lift_two_sided_compact_bound S hGeom s L hL
  have hmem := actual_raw_original_core_physical_tensor_L2 S p k a
  have hpull := (actual_raw_original_cover_point_L2_pullback S hGeom hP s
    (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (a.val.val q)‖)
      (hmem.restrict _)).1
  have hfcont : Continuous (fun z : U => originalOrbifoldTensorLift S.bundle C p a.val.val (a.property s) z.val) :=
    (original_orbifold_tensor_lift_smooth S.bundle C p a.val.val (a.property s)).continuousOn.comp_continuous
      continuous_subtype_val (fun z => z.property.1)
  let _ : PseudoMetricSpace (ContinuousMultilinearMap ℝ
      (fun _ : Fin p => Model 4) ASDAdjoint.AdjointModel) :=
    ContinuousMultilinearMap.instPseudoMetricSpace
  apply ((hpull.restrict _).const_mul (B ^ p)).mono' hfcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem ((hL.isClosed.measurableSet).preimage measurable_subtype_coe)] with z hz
  exact (hbound p a.val.val (a.property s) ASDDomains.coefficientDimension ASDDomains.coefficientBasis z hz).1


run_cmd recordBoundary "ACTUAL_ORIGINAL_TENSOR_TWO_SIDED_AND_FULL_L2_END"

/-- All physical HS jet norms here are the actual original core jet norms. -/
theorem actual_raw_original_core_physical_covariant_jet_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (p k : ℕ)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (j : Fin (k + 1)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    MemLp (fun q => ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
      ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val q)‖)
      (2 : ℝ≥0∞) S.measure := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  have hmem := (a.val.property.2 j).norm
  have heq (q : ASDGeometry.Complement S.completion) :
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j.val q =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
        ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
            S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val q) := by
    rw [CFCMetricReadout.originalTensorReadout_full_value]
    ext index
    simp only [CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    rw [← congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 j.val q)]
  simpa only [heq] using hmem

theorem actual_raw_scalar_tensor_section_smooth
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.SmoothSection S.bundle S.adjoint (fun q => T q 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro T hT
  let Y : Fin 0 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion) :=
    fun i => Fin.elim0 i
  have h := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn S.bundle S.adjoint T hT
    Set.univ isOpen_univ Y (fun i => Fin.elim0 i)
  have heq : (fun q => (⟨q,T q (fun i => Y i q)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) =
      (fun q => (⟨q,T q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle))) := by
    funext q
    congr 1
    apply congrArg (T q)
    exact Subsingleton.elim _ _
  rw [heq] at h
  exact contMDiffOn_univ.mp h

theorem actual_raw_scalar_first_jet_native_value
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (q : ASDGeometry.Complement S.completion)
      (v : Fin 1 → TangentSpace (𝓡 4) q),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q v =
        S.nativeAdjoint.val (fun x => T x 0) q (v 0) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro T q v
  have hTzero (x : ASDGeometry.Complement S.completion)
      (w : Fin 0 → TangentSpace (𝓡 4) x) : T x w = T x 0 := congrArg (T x) (Subsingleton.elim _ _)
  simp [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep,CovariantSobolev.tensorRank,hTzero,FiberBundle.extend_apply_self]


/-- Original scalar native first jets have the exact ordinary cover derivative
plus the SAME cover connection supplied by Raw.GeometryConditions. -/
theorem actual_raw_scalar_first_cover_jet_equation
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts s) S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0)
        (_hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
        (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 0 T)
        (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4),
        fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 0 T hT w 0) z.val v +
          B z.val v (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 0 T hT z.val 0) =
          (S.atlas.charts s).fiberIsometry z
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1
              (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
                (fun _ => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z v)) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB⟩ := hGeom.coverConnection s
  refine ⟨B,hB,?_⟩
  intro T hTs hT z v
  let C := S.atlas.charts s
  let sigma : ASDAdjoint.Section S.bundle := fun q => T q 0
  let f : Model 4 → ASDAdjoint.AdjointModel := fun w => originalOrbifoldTensorLift S.bundle C 0 T hT w 0
  have hfval (w : ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart) :
      f w.val = C.fiberIsometry w (sigma (ASDAdjoint.coverPoint nu C.chart w)) := by
    dsimp only [f,sigma]
    rw [original_orbifold_tensor_lift_value]
    congr 1
    apply congrArg (T (ASDAdjoint.coverPoint nu C.chart w))
    exact Subsingleton.elim _ _
  have hgerm : ASDAdjoint.localLift S.bundle C sigma =ᶠ[𝓝 z.val] f := by
    filter_upwards [(actual_original_off_axis_source_open S.completion nu C.chart).mem_nhds z.property] with w hw
    rw [ASDAdjoint.localLift,dite_eq_left hw]
    exact (hfval ⟨w,hw⟩).symm
  have hnative := hB.2.2 sigma (actual_raw_scalar_tensor_section_smooth S T hTs) z v
  rw [fderivWithin_of_isOpen (actual_original_off_axis_source_open S.completion nu C.chart) z.property,
    hgerm.fderiv_eq (𝕜 := ℝ),hgerm.eq_of_nhds] at hnative
  rw [actual_raw_scalar_first_jet_native_value]
  exact hnative


run_cmd recordBoundary "ACTUAL_SCALAR_NATIVE_COVER_FIRST_JET_END"

set_option synthInstance.maxHeartbeats 100000 in
/-- Scalar ordinary first cover derivatives are uniformly controlled by the
actual ORIGINAL first native jet and original value, on compact full-axis charts. -/
theorem actual_raw_scalar_cover_derivative_compact_bound
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0)
      (hTs : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (hT : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 0 T)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart), z.val ∈ L →
      ∀ i : Fin 4,
      ‖fderiv ℝ (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 0 T hT w 0) z.val
        (EuclideanSpace.basisFun (Fin 4) ℝ i)‖ ≤ M *
        (‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
          ASDAdjoint.AdjointModel S.metricData.metric (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
            ASDDomains.coefficientBasis
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint T hTs 1 (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z))‖ +
          ‖originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 0 T hT z.val 0‖) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  obtain ⟨B,hB,hrow⟩ := actual_raw_scalar_first_cover_jet_equation S hGeom s
  obtain ⟨A,hA⟩ := hL.exists_bound_of_continuousOn (hB.1.continuousOn.mono hLU)
  obtain ⟨D,hD,hframe⟩ := actual_raw_cover_tensor_uniform_compact_bound S hGeom s L hL
  let M := max D (max 1 A)
  have hM : 1 ≤ M := (le_max_left 1 A).trans (le_max_right D (max 1 A))
  refine ⟨M,hM,?_⟩
  intro T hTs hT z hz i
  let q := ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z
  let f := fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 0 T hT w 0
  let J := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hTs 1
  let H := ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis (J q)‖
  let e := EuclideanSpace.basisFun (Fin 4) ℝ i
  let N := (S.atlas.charts s).fiberIsometry z
    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val T 1 q
      (fun _ => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z e))
  have hN : ‖N‖ ≤ D * H := by
    rw [LinearIsometryEquiv.norm_map]
    rw [← congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint T hTs 1 q)]
    change ‖J q (fun _ : Fin 1 => ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z e)‖ ≤ D * H
    calc
      _ ≤ D ^ 1 * H := hframe z hz ASDDomains.coefficientDimension 1 ASDDomains.coefficientBasis (J q) (fun _ => i)
      _ = D * H := by rw [pow_one]
  have hBf : ‖B z.val e (f z.val)‖ ≤ max 1 A * ‖f z.val‖ := by
    calc
      _ ≤ ‖B z.val e‖ * ‖f z.val‖ := (B z.val e).le_opNorm _
      _ ≤ (‖B z.val‖ * ‖e‖) * ‖f z.val‖ :=
        mul_le_mul_of_nonneg_right ((B z.val).le_opNorm _) (norm_nonneg _)
      _ = ‖B z.val‖ * ‖f z.val‖ := by simp only [e,OrthonormalBasis.norm_eq_one,mul_one]
      _ ≤ max 1 A * ‖f z.val‖ :=
        mul_le_mul_of_nonneg_right ((hA z.val hz).trans (le_max_right _ _)) (norm_nonneg _)
  have hderiv : fderiv ℝ f z.val e = N - B z.val e (f z.val) :=
    eq_sub_of_add_eq (hrow T hTs hT z e)
  calc
    ‖fderiv ℝ f z.val e‖ = ‖N - B z.val e (f z.val)‖ := congrArg norm hderiv
    _ ≤ ‖N‖ + ‖B z.val e (f z.val)‖ := norm_sub_le _ _
    _ ≤ D * H + max 1 A * ‖f z.val‖ := add_le_add hN hBf
    _ ≤ M * H + M * ‖f z.val‖ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = M * (H + ‖f z.val‖) := by ring


/-- Actual scalar original cores of order at least one supply full-axis value
and all four ordinary derivative L2 data in the SAME original physical density.
No precompleted cover H1 object or replacement connection is assumed. -/
theorem actual_raw_original_scalar_core_full_axis_first_derivative_L2
    {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hGeom : S.GeometryConditions)
    (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (k : ℕ) (hk : 1 ≤ k)
    (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 k) (i : Fin 4) :
    MemLp (fun z : Model 4 => fderiv ℝ
      (fun w => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 0 a.val.val (a.property s) w 0)
        z (EuclideanSpace.basisFun (Fin 4) ℝ i)) (2 : ℝ≥0∞)
      (((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal
        (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z))).restrict L) := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  let C := S.atlas.charts s
  let U := ASDAdjoint.OffAxisSource (G := S.completion) nu C.chart
  let V := ASDGeometry.uniformizingSource S.completion nu C.chart
  let f := fun w => originalOrbifoldTensorLift S.bundle C 0 a.val.val (a.property s) w 0
  let rho := fun z => ENNReal.ofReal (actualNormalizedCoverDensity nu (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s) z)
  let muc := (volume : Measure (Model 4)).withDensity rho
  let mu := Measure.comap (Subtype.val : U → Model 4) muc
  let j : Fin (k + 1) := ⟨1,Nat.lt_succ_of_le hk⟩
  have hjet := actual_raw_original_core_physical_covariant_jet_L2 S 0 k a j
  have hpull := (actual_raw_original_cover_point_L2_pullback S hGeom hP s _ (hjet.restrict _)).1
  have hvalue : MemLp (fun z : U => f z.val) (2 : ℝ≥0∞) (mu.restrict {z | z.val ∈ L}) := by
    have h := actual_raw_original_tensor_lift_component_L2 S hGeom hP s L hL 0 a.val.val
      (a.property s) ASDDomains.coefficientDimension ASDDomains.coefficientBasis
        (actual_raw_original_core_physical_tensor_L2 S 0 k a) (0 : Fin 0 → Fin 4)
    have heq : (fun t : Fin 0 => EuclideanSpace.basisFun (Fin 4) ℝ ((0 : Fin 0 → Fin 4) t)) =
        (0 : Fin 0 → Model 4) := Subsingleton.elim _ _
    simpa only [heq] using h
  have hf : ContDiffOn ℝ ∞ f V :=
    (continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (original_orbifold_tensor_lift_smooth S.bundle C 0 a.val.val (a.property s))
  have hdf : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) V :=
    (hf.fderiv_of_isOpen (ASDGeometry.uniformizingSource_isOpen S.completion nu C.chart) (by simp)).clm_apply contDiffOn_const
  have hdcont : Continuous (fun z : U => fderiv ℝ f z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
    hdf.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property.1)
  obtain ⟨M,hM,hbound⟩ := actual_raw_scalar_cover_derivative_compact_bound S hGeom s L hL hLU
  have hoff : MemLp (fun z : U => fderiv ℝ f z.val (EuclideanSpace.basisFun (Fin 4) ℝ i))
      (2 : ℝ≥0∞) (mu.restrict {z | z.val ∈ L}) := by
    apply (((hpull.restrict _).add hvalue.norm).const_mul M).mono' hdcont.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (hL.isClosed.measurableSet.preimage measurable_subtype_coe)] with z hz
    exact hbound a.val.val a.val.property.1 (a.property s) z hz i
  have hfull := actual_full_cover_local_L2_of_off_axis S.completion nu C.chart rho L hL.isClosed.measurableSet
    (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) hoff
  have hLU' : L ⊆ ASDGeometry.uniformizingSource S.completion nu C.chart := hLU
  rw [Set.inter_eq_left.mpr hLU'] at hfull
  exact hfull

end ActualPhysicalTensorNorm

run_cmd recordBoundary "ACTUAL_PHYSICAL_TENSOR_HS_EVALUATION_BOUND_END"

end ActualPhysicalChartVolumeTransition

run_cmd recordBoundary "ACTUAL_PHYSICAL_CHART_TRANSITION_JACOBIAN_END"













end KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
