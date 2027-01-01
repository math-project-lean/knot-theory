import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalReferenceCalculus

/-!
The first jet of an original section in the transported baseline normal
frame. Both fiber transport and its reference connection are obtained
from the retained physical end maps and original connection conditions.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFirstJet
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslation NativeEndTranslationGeometry NativeEndPhysicalInverse NativeEndTranslationSlabs
open NativeEndParameterMetricTranslation NativeProductEndHilbertConnection NativeEndHilbertAlongMap
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient NativeCovariantCalculus
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus
open ActualTranslatedNormalReference ActualTranslatedNormalReferenceCalculus

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem actualEndParameter_endPoint
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    endParameter S.completion side anchor (ASDGeometry.endPoint S.completion side p hp) = p := by
  apply (actualOpenEnd_isOpenEmbedding S.completion side).injective
  exact endParameter_base S.completion side anchor _ ⟨p,rfl⟩

theorem actualEndBoundary_endPoint
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    endBoundary S.completion side anchor (ASDGeometry.endPoint S.completion side p hp) =
      ASDGeometry.endBoundaryPoint S.completion side p hp := by
  apply Subtype.ext
  change (endParameter S.completion side anchor (ASDGeometry.endPoint S.completion side p hp)).1 = p.1
  rw [actualEndParameter_endPoint]

/-- The original boundary projection is unchanged by the actual
physical translation, including the retained inverse end chart. -/
theorem actualPhysicalEndTranslation_boundary
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    endBoundary S.completion side (nativeEndPhysicalAnchor S.completion side anchor)
      (nativePhysicalEndTranslation S.completion side anchor c hc q) =
    endBoundary S.completion side (nativeEndPhysicalAnchor S.completion side anchor) q := by
  rw [nativePhysicalEndTranslation_apply,
    nativeEndBaseChart_symm_eq_parameter S.completion side anchor q hq]
  change endBoundary S.completion side (nativeEndPhysicalAnchor S.completion side anchor)
    (ASDGeometry.endPoint S.completion side
      (nativeEndShift c hc (nativeEndParameterLift S.completion side anchor q).val) _) = _
  rw [actualEndBoundary_endPoint,nativeEndShift_boundary]
  exact (endBoundary_eq S.completion side (nativeEndPhysicalAnchor S.completion side anchor) q hq).symm

/-- The reference action is transported by the derivative of the SAME
physical map. This is a consequence of boundary projection invariance,
not a new connection-invariance premise. -/
theorem actualPhysicalEndReferenceAction_translation
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (X : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualPhysicalEndReferenceAction S side (nativeEndPhysicalAnchor S.completion side anchor)
      (nativePhysicalEndTranslation S.completion side anchor c hc q)
      (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc) q X) =
    actualPhysicalEndReferenceAction S side (nativeEndPhysicalAnchor S.completion side anchor) q X := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := nativePhysicalEndTranslation S.completion side anchor c hc
  let b := endBoundary S.completion side (nativeEndPhysicalAnchor S.completion side anchor)
  have he : b ∘ f =ᶠ[𝓝 q] b := by
    filter_upwards [(physicalEndOpen S.completion side).isOpen.mem_nhds hq] with y hy
    exact actualPhysicalEndTranslation_boundary S side anchor c hc y hy
  have hf := (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc q hq).mdifferentiableAt (by simp)
  have hb := (endBoundary_contMDiffAt S.completion side
    (nativeEndPhysicalAnchor S.completion side anchor) (f q)
    (nativePhysicalEndTranslation_mem_end S.completion side anchor c hc q)).mdifferentiableAt (by simp)
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 3)
  rw [mfderiv_comp q hb hf] at hd
  have hdX := congrArg (fun L => L X) hd
  change mfderiv (𝓡 4) (𝓡 3) b (f q) (mfderiv (𝓡 4) (𝓡 4) f q X) =
    mfderiv (𝓡 4) (𝓡 3) b q X at hdX
  change SU2HilbertTrace.adjoint
      ⟨(S.boundary side).val (b (f q))
        (mfderiv (𝓡 4) (𝓡 3) b (f q) (mfderiv (𝓡 4) (𝓡 4) f q X)),_⟩ =
    SU2HilbertTrace.adjoint ⟨(S.boundary side).val (b q)
      (mfderiv (𝓡 4) (𝓡 3) b q X),_⟩
  have hbq : b (f q) = b q := he.eq_of_nhds
  apply congrArg SU2HilbertTrace.adjoint
  apply Subtype.ext
  change (S.boundary side).val (b (f q))
      (mfderiv (𝓡 4) (𝓡 3) b (f q) (mfderiv (𝓡 4) (𝓡 4) f q X)) =
    (S.boundary side).val (b q) (mfderiv (𝓡 4) (𝓡 3) b q X)
  rw [hdX,hbq]

/-- The retained original Hilbert coefficient of an original section,
composed with the genuine outward physical translation. -/
def actualTranslatedPhysicalEndHilbertSection
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (T : Section S.bundle)
    (q : ASDGeometry.Complement S.completion) : SU2HilbertTrace.HilbertSU2 :=
  nativeEndHilbertCoefficient S.bundle side
    (nativePhysicalEndTranslation S.completion side anchor c hc q)
    (T (nativePhysicalEndTranslation S.completion side anchor c hc q))

theorem actualTranslatedPhysicalEndHilbertSection_contMDiffAt
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (actualTranslatedPhysicalEndHilbertSection S side anchor c hc T) q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let f := nativePhysicalEndTranslation S.completion side anchor c hc
  have hf := nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc q hq
  exact nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side f
    (fun x => T (f x)) q (nativePhysicalEndTranslation_mem_end S.completion side anchor c hc q)
    ((hT (f q)).comp q hf)

/-- Translation of the original physical reference law, with the
untranslated original B-action and the actual translated derivative. -/
theorem actualTranslatedPhysicalEnd_reference_derivative (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    mvfderiv (𝓡 4) (actualTranslatedPhysicalEndHilbertSection S side anchor c hc T) q X +
      actualPhysicalEndReferenceAction S side (nativeEndPhysicalAnchor S.completion side anchor) q X
        (actualTranslatedPhysicalEndHilbertSection S side anchor c hc T q) =
    nativeEndHilbertCoefficient S.bundle side
      (nativePhysicalEndTranslation S.completion side anchor c hc q)
      (S.nativeAdjoint.val T (nativePhysicalEndTranslation S.completion side anchor c hc q)
        (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc) q X)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let f := nativePhysicalEndTranslation S.completion side anchor c hc
  have hfe := nativePhysicalEndTranslation_mem_end S.completion side anchor c hc q
  have hft : 1 < actualAttachedTime d (f q).val := by
    change 1 < actualAttachedTime d (nativePhysicalEndTranslation S.completion side anchor c hc q).val
    rw [nativePhysicalEndTranslation_time S.completion side anchor c hc q hq]
    exact lt_of_lt_of_le ht (le_add_of_nonneg_right hc)
  have hcoef : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) (f q) :=
    nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side id T (f q) hfe (hT (f q))
  have hf := (nativePhysicalEndTranslation_contMDiffAt S.completion side anchor c hc q hq).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply q (hcoef.mdifferentiableAt (by simp)) hf X
  change mvfderiv (𝓡 4) (actualTranslatedPhysicalEndHilbertSection S side anchor c hc T) q X =
    mvfderiv (𝓡 4) (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) (f q)
      (mfderiv (𝓡 4) (𝓡 4) f q X) at hchain
  have href := actualPhysicalEnd_reference_derivative S hS side
    (nativeEndPhysicalAnchor S.completion side anchor) T hT (f q) hfe hft
    (mfderiv (𝓡 4) (𝓡 4) f q X)
  rw [← hchain, actualPhysicalEndReferenceAction_translation S side anchor c hc q hq X] at href
  exact href.symm

/-- The SAME physical section in the transported baseline normal frame.
The base totalization is used only off its genuine normal chart source. -/
def actualTranslatedNormalSection
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle) (y : Model 4) : AdjointModel :=
  actualNormalEndGauge S side s y
    (actualTranslatedPhysicalEndHilbertSection S side anchor c hc T
      (coverBaseExtension S.bundle (S.atlas.charts s) q₀ y))

theorem actualTranslatedNormalSection_apply
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    actualTranslatedNormalSection S side anchor c hc q₀ s T z.val =
      actualTranslatedNormalFiberFrame S side anchor c hc s z hend
        (T (nativePhysicalEndTranslation S.completion side anchor c hc
          (coverPoint nu (S.atlas.charts s).chart z))) := by
  rw [actualTranslatedNormalFiberFrame_apply]
  unfold actualTranslatedNormalSection actualTranslatedPhysicalEndHilbertSection
  rw [coverBaseExtension_apply]

theorem actualTranslatedNormalSection_contDiffAt
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    ContDiffAt ℝ ∞ (actualTranslatedNormalSection S side anchor c hc q₀ s T) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hf := coverBaseExtension_contMDiffAt S.bundle (S.atlas.charts s) q₀ z
  have he : (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val).val ∈
      actualEndOpen S.completion side := by rw [coverBaseExtension_apply]; exact hend
  have hc := (actualTranslatedPhysicalEndHilbertSection_contMDiffAt S side anchor c hc T hT
    (coverBaseExtension S.bundle (S.atlas.charts s) q₀ z.val) he).comp z.val hf
  exact (actualNormalEndGauge_contDiffAt S side s z hend).clm_apply hc.contDiffAt

/-- The transported normal section has precisely the SAME fixed
referenceCoverCoefficients. The right side is the original physical
reference derivative along the derivative of the genuine translation. -/
theorem actualTranslatedNormalSection_reference_derivative (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    coverDirection (referenceCoverCoefficients S hS s)
      (actualTranslatedNormalSection S side anchor c hc q₀ s T) v z.val =
      actualTranslatedNormalFiberFrame S side anchor c hc s z hend
        (S.nativeAdjoint.val T
          (nativePhysicalEndTranslation S.completion side anchor c hc
            (coverPoint nu (S.atlas.charts s).chart z))
          (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
            (coverPoint nu (S.atlas.charts s).chart z)
            (coverTangent nu (S.atlas.charts s).chart z v))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let C := S.atlas.charts s
  let q := coverPoint nu C.chart z
  let f := coverBaseExtension S.bundle C q₀
  let g := actualTranslatedPhysicalEndHilbertSection S side anchor c hc T
  let k : Model 4 → SU2HilbertTrace.HilbertSU2 := g ∘ f
  have hf := coverBaseExtension_contMDiffAt S.bundle C q₀ z
  have hfz : f z.val = q := coverBaseExtension_apply S.bundle C q₀ z
  have hg := actualTranslatedPhysicalEndHilbertSection_contMDiffAt S side anchor c hc T hT q hend
  have hg' : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ g (f z.val) := by
    rw [hfz]
    exact hg
  have hk : ContDiffAt ℝ ∞ k z.val := (hg'.comp z.val hf).contDiffAt
  have hkz : k z.val = g q := congrArg g hfz
  have hchain := mvfderiv_comp_apply_of_eq z.val (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) hfz
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  change mvfderiv 𝓘(ℝ,Model 4) k z.val
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = _ at hchain
  rw [mvfderiv_eq_fderiv] at hchain
  change fderiv ℝ k z.val v = mvfderiv (𝓡 4) g q
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) at hchain
  rw [coverBaseExtension_mfderiv_apply S.bundle C q₀ z v] at hchain
  have href := actualTranslatedPhysicalEnd_reference_derivative S hS side anchor c hc T hT q hend ht
    (coverTangent nu C.chart z v)
  change mvfderiv (𝓡 4) g q (coverTangent nu C.chart z v) +
    actualPhysicalEndReferenceAction S side (nativeEndPhysicalAnchor S.completion side anchor)
      q (coverTangent nu C.chart z v) (g q) = _ at href
  rw [← hchain,← hkz] at href
  have hG := actualNormalEndGauge_reference_identity S hS side
    (nativeEndPhysicalAnchor S.completion side anchor) s z hend ht v (k z.val)
  rw [actualTranslatedNormalFiberFrame_apply]
  change fderiv ℝ (fun y => actualNormalEndGauge S side s y (k y)) z.val v +
    referenceCoverCoefficients S hS s z.val v (actualNormalEndGauge S side s z.val (k z.val)) = _
  rw [fderiv_clm_apply ((actualNormalEndGauge_contDiffAt S side s z hend).differentiableAt (by simp))
    (hk.differentiableAt (by simp))]
  change actualNormalEndGauge S side s z.val (fderiv ℝ k z.val v) +
      fderiv ℝ (actualNormalEndGauge S side s) z.val v (k z.val) +
      referenceCoverCoefficients S hS s z.val v (actualNormalEndGauge S side s z.val (k z.val)) = _
  rw [add_assoc,hG,← map_add,href]

theorem actualTranslatedNormalSection_norm
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    ‖actualTranslatedNormalSection S side anchor c hc q₀ s T z.val‖ =
      ‖T (nativePhysicalEndTranslation S.completion side anchor c hc
        (coverPoint nu (S.atlas.charts s).chart z))‖ := by
  rw [actualTranslatedNormalSection_apply S side anchor c hc q₀ s T z hend]
  exact (actualTranslatedNormalFiberFrame S side anchor c hc s z hend).norm_map _

/-- A pointwise first-jet bound with the retained normal connection
coefficient. Its lower-order coefficient has no shift parameter. -/
theorem actualTranslatedNormalSection_fderiv_norm_bound (hS : S.GeometryConditions)
    (side : Bool) (anchor : endSource (G := S.completion) side)
    (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
    (s : Completion.Surface d) (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ‖fderiv ℝ (actualTranslatedNormalSection S side anchor c hc q₀ s T) z.val v‖ ≤
      ‖S.nativeAdjoint.val T
        (nativePhysicalEndTranslation S.completion side anchor c hc
          (coverPoint nu (S.atlas.charts s).chart z))
        (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
          (coverPoint nu (S.atlas.charts s).chart z)
          (coverTangent nu (S.atlas.charts s).chart z v))‖ +
      ‖referenceCoverCoefficients S hS s z.val v‖ *
        ‖T (nativePhysicalEndTranslation S.completion side anchor c hc
          (coverPoint nu (S.atlas.charts s).chart z))‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let f := actualTranslatedNormalSection S side anchor c hc q₀ s T
  let B := referenceCoverCoefficients S hS s z.val v
  let D := S.nativeAdjoint.val T
    (nativePhysicalEndTranslation S.completion side anchor c hc (coverPoint nu (S.atlas.charts s).chart z))
    (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
      (coverPoint nu (S.atlas.charts s).chart z) (coverTangent nu (S.atlas.charts s).chart z v))
  let H := actualTranslatedNormalFiberFrame S side anchor c hc s z hend
  have hd : fderiv ℝ f z.val v + B (f z.val) = H D :=
    actualTranslatedNormalSection_reference_derivative S hS side anchor c hc q₀ s T hT z hend ht v
  have he : fderiv ℝ f z.val v = H D - B (f z.val) := by rw [← hd]; abel
  calc
    ‖fderiv ℝ f z.val v‖ = ‖H D - B (f z.val)‖ := congrArg norm he
    _ ≤ ‖H D‖ + ‖B (f z.val)‖ := norm_sub_le _ _
    _ ≤ ‖D‖ + ‖B‖ * ‖f z.val‖ := by
      rw [H.norm_map]
      exact add_le_add le_rfl (B.le_opNorm _)
    _ = _ := by rw [actualTranslatedNormalSection_norm S side anchor c hc q₀ s T z hend]

/-- A compact baseline normal patch fixes the first-jet lower-order
constant before every end, outward shift, section, point and direction.
The compact patch may meet the axis; the actual derivative identity is
used on its genuine off-axis end points. -/
theorem actualTranslatedNormalSection_compact_firstJet_bound (hS : S.GeometryConditions)
    (s : Completion.Surface d) (Q : Set (Model 4)) (hQ : IsCompact Q)
    (hQU : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ∃ C : ℝ, 0 < C ∧ ∀ (side : Bool) (anchor : endSource (G := S.completion) side)
      (c : ℝ) (hc : 0 ≤ c) (q₀ : ASDGeometry.Complement S.completion)
      (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      z.val ∈ Q →
      (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side →
      1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val →
      ∀ v : Model 4,
      ‖fderiv ℝ (actualTranslatedNormalSection S side anchor c hc q₀ s T) z.val v‖ ≤
        ‖S.nativeAdjoint.val T
          (nativePhysicalEndTranslation S.completion side anchor c hc
            (coverPoint nu (S.atlas.charts s).chart z))
          (mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
            (coverPoint nu (S.atlas.charts s).chart z)
            (coverTangent nu (S.atlas.charts s).chart z v))‖ +
        C * ‖v‖ * ‖T (nativePhysicalEndTranslation S.completion side anchor c hc
          (coverPoint nu (S.atlas.charts s).chart z))‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hB := (referenceCoverCoefficients_condition S hS s).1.continuousOn
  obtain ⟨M,hM⟩ := hQ.exists_bound_of_continuousOn (hB.mono hQU)
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro side anchor c hc q₀ T hT z hz hend ht v
  have hBv : ‖referenceCoverCoefficients S hS s z.val v‖ ≤ max 1 M * ‖v‖ := by
    exact ((referenceCoverCoefficients S hS s z.val).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ((hM z.val hz).trans (le_max_right _ _)) (norm_nonneg v))
  exact (actualTranslatedNormalSection_fderiv_norm_bound S hS side anchor c hc q₀ s T hT z hend ht v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hBv (norm_nonneg _)))

#print axioms actualPhysicalEndTranslation_boundary
#print axioms actualPhysicalEndReferenceAction_translation
#print axioms actualTranslatedPhysicalEnd_reference_derivative
#print axioms actualTranslatedNormalSection_contDiffAt
#print axioms actualTranslatedNormalSection_reference_derivative
#print axioms actualTranslatedNormalSection_fderiv_norm_bound
#print axioms actualTranslatedNormalSection_compact_firstJet_bound

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFirstJet
end
