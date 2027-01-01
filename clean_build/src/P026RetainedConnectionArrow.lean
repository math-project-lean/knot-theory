import P012WholeOriginal

set_option maxHeartbeats 8000000

/-! The original reference connection under an actual original retained
orbifold transition. Every tangent direction uses the derivative of the
original base arrow, and the fibre map is the actual original transition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ReferenceArrow
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG13 Geometry.GG13CoverLift Geometry.GG13CoverNative
open Geometry.GG13CoverFirstOrder Geometry.GG17ConnectionDeck
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (p q : Completion.Surface d)
  (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))

theorem transition_off_axis
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    F.change z.val ∈ OffAxisSource n (S.atlas.charts q).chart := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.completion.ambientT2
  have src : z.val ∈ uniformizingSource S.completion n (S.atlas.charts p).chart ∧
      normalProjection z.val ≠ 0 := by
    simpa only [actualOffAxisSource_eq, Set.mem_inter_iff, Set.mem_ofPred_eq] using z.property
  rw [actualOffAxisSource_eq]
  refine ⟨F.target_subset (F.change.map_source hz), ?_⟩
  intro hzero
  have surf := (actualUniformizingMap_surface_iff S.completion n (S.atlas.charts q).chart
    (F.change z.val) (F.target_subset (F.change.map_source hz))).mpr hzero
  rw [F.base_agreement z.val hz] at surf
  exact src.2 ((actualUniformizingMap_surface_iff S.completion n (S.atlas.charts p).chart
    z.val src.1).mp surf)

def transitionPoint
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    OffAxisSource (G := S.completion) n (S.atlas.charts q).chart :=
  ⟨F.change z.val, transition_off_axis S p q F z hz⟩

theorem transitionPoint_base
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    coverPoint n (S.atlas.charts q).chart (transitionPoint S p q F z hz) =
      coverPoint n (S.atlas.charts p).chart z :=
  Subtype.ext (F.base_agreement z.val hz)

def fibre (z : Model 4) : AdjointModel →L[ℝ] AdjointModel :=
  (F.linear z).toContinuousLinearEquiv.toContinuousLinearMap

private theorem transport_section {X : Type*} (V : X → Type*)
    (T : ∀ x, V x) {a b : X} (h : b = a) : h.symm ▸ T a = T b := by
  subst b
  rfl

theorem localLift_transition (T : Section S.bundle)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    localLift S.bundle (S.atlas.charts q) T (F.change z.val) =
      fibre S p q F z.val (localLift S.bundle (S.atlas.charts p) T z.val) := by
  let w := transitionPoint S p q F z hz
  have hb := transitionPoint_base S p q F z hz
  have ht : hb.symm ▸ T (coverPoint n (S.atlas.charts p).chart z) =
      T (coverPoint n (S.atlas.charts q).chart w) :=
    transport_section (Fiber S.bundle) T hb
  have he := F.actual_transition z w hz rfl hb
    (T (coverPoint n (S.atlas.charts p).chart z))
  rw [ht] at he
  change localLift S.bundle (S.atlas.charts q) T w.val = _
  unfold localLift
  rw [dite_eq_left w.property, dite_eq_left z.property]
  exact he.symm

theorem localLift_transition_derivative (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    fderiv ℝ (localLift S.bundle (S.atlas.charts q) T) (F.change z.val)
        (fderiv ℝ F.change z.val v) =
      fderiv ℝ (fibre S p q F) z.val v
          (localLift S.bundle (S.atlas.charts p) T z.val) +
        fibre S p q F z.val
          (fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) z.val v) := by
  let fi := localLift S.bundle (S.atlas.charts p) T
  let fj := localLift S.bundle (S.atlas.charts q) T
  let E := fibre S p q F
  have he : fj ∘ F.change =ᶠ[𝓝 z.val] fun y => E y (fi y) := by
    filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property,
      F.change.open_source.mem_nhds hz] with y hy hf
    exact localLift_transition S p q F T ⟨y,hy⟩ hf
  have hi := (actual_localLift_smoothAt S p T hT z).differentiableAt (by simp)
  have hj := (actual_localLift_smoothAt S q T hT
    (transitionPoint S p q F z hz)).differentiableAt (by simp)
  have hf := (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hE := (F.linear_smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have h1 := hj.hasFDerivAt.comp z.val hf.hasFDerivAt
  have h2 := hE.hasFDerivAt.clm_apply hi.hasFDerivAt
  change HasFDerivAt (fj ∘ (F.change : Model 4 → Model 4)) _ z.val at h1
  change HasFDerivAt (fun y => E y (fi y)) _ z.val at h2
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [h1.fderiv, h2.fderiv] at hd
  have hv := congrArg (fun L : Model 4 →L[ℝ] AdjointModel => L v) hd
  exact hv.trans (add_comm _ _)

theorem coverCoordinates_transition (a : Complement S.completion)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    coverCoordinates S q a (F.change z.val) = coverCoordinates S p a z.val := by
  unfold coverCoordinates
  have h1 := coverBaseExtension_apply S q a (transitionPoint S p q F z hz)
  rw [transitionPoint_base] at h1
  change coverBaseExtension S q a (F.change z.val) = _ at h1
  rw [h1, coverBaseExtension_apply S p a z]

theorem coverCoordinates_transition_derivative (a : Complement S.completion)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source)
    (ha : by letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
             exact coverPoint n (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) a).source)
    (v : Model 4) :
    fderiv ℝ (coverCoordinates S q a) (F.change z.val) (fderiv ℝ F.change z.val v) =
      fderiv ℝ (coverCoordinates S p a) z.val v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hqa : coverPoint n (S.atlas.charts q).chart (transitionPoint S p q F z hz) ∈
      (extChartAt (𝓡 4) a).source := by
    rw [transitionPoint_base]
    exact ha
  have he : coverCoordinates S q a ∘ F.change =ᶠ[𝓝 z.val] coverCoordinates S p a := by
    filter_upwards [(S.atlas.charts p).offAxis_open.mem_nhds z.property,
      F.change.open_source.mem_nhds hz] with y hy hf
    exact coverCoordinates_transition S p q F a ⟨y,hy⟩ hf
  have hf := (F.smooth.contDiffAt (F.change.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hd := ((coverCoordinates_smoothAt S q a (transitionPoint S p q F z hz) hqa).differentiableAt
    (by simp)).hasFDerivAt.comp z.val hf.hasFDerivAt
  change HasFDerivAt (coverCoordinates S q a ∘ (F.change : Model 4 → Model 4)) _ z.val at hd
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [hd.fderiv] at he'
  exact congrArg (fun L : Model 4 →L[ℝ] Model 4 => L v) he'

theorem nativeDirection_transition (hS : S.GeometryConditions)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    actualCoverDirection (actualReferenceCoverCoefficients S hS q)
      (localLift S.bundle (S.atlas.charts q) T) (fderiv ℝ F.change z.val v) (F.change z.val) =
    fibre S p q F z.val
      (actualCoverDirection (actualReferenceCoverCoefficients S hS p)
        (localLift S.bundle (S.atlas.charts p) T) v z.val) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let a := coverPoint n (S.atlas.charts p).chart z
  let w := transitionPoint S p q F z hz
  have hza : coverPoint n (S.atlas.charts p).chart z ∈ (extChartAt (𝓡 4) a).source :=
    mem_extChartAt_source a
  have hwa : coverPoint n (S.atlas.charts q).chart w ∈ (extChartAt (𝓡 4) a).source := by
    rw [transitionPoint_base]
    exact hza
  let X := fun i : Fin 4 => nativeFixedChartField a i
  have h1 := actual_cover_coordinate_sum S hS q T hT a X w hwa (fun _ => rfl)
    (fderiv ℝ F.change z.val v)
  have h2 := actual_cover_coordinate_sum S hS p T hT a X z hza (fun _ => rfl) v
  change actualCoverDirection (actualReferenceCoverCoefficients S hS q)
      (localLift S.bundle (S.atlas.charts q) T) (fderiv ℝ F.change z.val v) w.val = _
  rw [h1, h2, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul]
  have hg := congrArg (fun b : Model 4 => b i)
    (coverCoordinates_transition_derivative S p q F a z hz hza v)
  change gradientCoefficient (coverCoordinates S q a) (fderiv ℝ F.change z.val v) i w.val =
    gradientCoefficient (coverCoordinates S p a) v i z.val at hg
  rw [hg]
  change _ • localLift S.bundle (S.atlas.charts q)
      (fun y => S.nativeAdjoint.val T y (X i y)) (F.change z.val) = _
  rw [localLift_transition S p q F (fun y => S.nativeAdjoint.val T y (X i y)) z hz]

/-- The inhomogeneous connection transformation is forced by the same
original native derivative, tested on genuine smooth sections. -/
theorem coefficients_transition_off_axis (hS : S.GeometryConditions)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) (a : AdjointModel) :
    actualReferenceCoverCoefficients S hS q (F.change z.val) (fderiv ℝ F.change z.val v)
        (fibre S p q F z.val a) =
      fibre S p q F z.val (actualReferenceCoverCoefficients S hS p z.val v a) -
        fderiv ℝ (fibre S p q F) z.val v a := by
  obtain ⟨T, hT, hvalue⟩ := actual_localLift_value_exists S p z a
  have hn := nativeDirection_transition S p q F hS T hT z hz v
  unfold actualCoverDirection at hn
  rw [localLift_transition_derivative S p q F T hT z hz v,
    localLift_transition S p q F T z hz, map_add, hvalue] at hn
  apply (eq_sub_iff_add_eq).2
  apply add_left_cancel (a := fibre S p q F z.val
    (fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) z.val v))
  calc
    fibre S p q F z.val (fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) z.val v) +
        (actualReferenceCoverCoefficients S hS q (F.change z.val) (fderiv ℝ F.change z.val v)
            (fibre S p q F z.val a) + fderiv ℝ (fibre S p q F) z.val v a) =
        (fderiv ℝ (fibre S p q F) z.val v a +
          fibre S p q F z.val (fderiv ℝ (localLift S.bundle (S.atlas.charts p) T) z.val v)) +
          actualReferenceCoverCoefficients S hS q (F.change z.val) (fderiv ℝ F.change z.val v)
            (fibre S p q F z.val a) := by abel
    _ = _ := hn

/-- Full original overlap, including the branch axis. Smooth original
coefficients, the true arrow differential and the actual smooth fibre map
extend the proved regular-locus identity uniquely. -/
theorem coefficients_transition (hS : S.GeometryConditions)
    (z : Model 4) (hz : z ∈ F.change.source) (v : Model 4) (a : AdjointModel) :
    actualReferenceCoverCoefficients S hS q (F.change z) (fderiv ℝ F.change z v)
        (fibre S p q F z a) =
      fibre S p q F z (actualReferenceCoverCoefficients S hS p z v a) -
        fderiv ℝ (fibre S p q F) z v a := by
  have hBq := actualReferenceCoverCoefficients_smooth S hS q
  have hBp := (actualReferenceCoverCoefficients_smooth S hS p).mono F.source_subset
  have hE : ContDiffOn ℝ ∞ (fibre S p q F) F.change.source := F.linear_smooth
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ (F.change : Model 4 → Model 4)) F.change.source :=
    F.smooth.fderiv_of_isOpen F.change.open_source (by simp)
  have hDE : ContDiffOn ℝ ∞ (fderiv ℝ (fibre S p q F)) F.change.source :=
    hE.fderiv_of_isOpen F.change.open_source (by simp)
  have hL : ContinuousOn (fun y =>
      actualReferenceCoverCoefficients S hS q (F.change y) (fderiv ℝ F.change y v)
        (fibre S p q F y a)) F.change.source := by
    exact (((hBq.comp F.smooth (fun y hy => F.target_subset (F.change.map_source hy))).clm_apply
      (hDF.clm_apply contDiffOn_const)).clm_apply (hE.clm_apply contDiffOn_const)).continuousOn
  have hR : ContinuousOn (fun y =>
      fibre S p q F y (actualReferenceCoverCoefficients S hS p y v a) -
        fderiv ℝ (fibre S p q F) y v a) F.change.source :=
    ((hE.clm_apply ((hBp.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).sub
      ((hDE.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).continuousOn
  have he : EqOn (fun y =>
      actualReferenceCoverCoefficients S hS q (F.change y) (fderiv ℝ F.change y v)
        (fibre S p q F y a))
      (fun y => fibre S p q F y (actualReferenceCoverCoefficients S hS p y v a) -
        fderiv ℝ (fibre S p q F) y v a)
      (F.change.source ∩ OffAxisSource (G := S.completion) n (S.atlas.charts p).chart) :=
    fun y hy => coefficients_transition_off_axis S p q F hS ⟨y,hy.2⟩ hy.1 v a
  apply he.of_subset_closure hL hR (fun y hy => hy.1) ?_ hz
  intro y hy
  exact F.change.open_source.inter_closure ⟨hy,
    actualUniformizingSource_subset_closure_offAxis S.completion n (S.atlas.charts p).chart
      (F.source_subset hy)⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ReferenceArrow
