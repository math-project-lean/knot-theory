import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalReference

/-!
Differential calculus for the literal original normal/end transition.
Every smoothness input below is supplied by the original smooth bundle
and original normal chart. No regularity of a transported frame is
introduced as a new contract premise.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalReferenceCalculus
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslation NativeEndTranslationGeometry NativeEndPhysicalInverse
open NativeProductEndAdjointFrame NativeProductEndHilbertConnection NativeEndHilbertAlongMap
open NativeOrbifoldBaseDifferential NativeTranslatedCoverGradient
open NativeOrbifoldLiftRegularity NativeCoverGradientRelation NativeCoverCoefficientCurvature
open NativeCovariantCalculus NativeCurvatureUniqueness
open ActualTranslatedNormalReference
open NativeProductEndHilbertSpatial

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual normal/end gauge is smooth on its genuine off-axis end
source. A finite family of original smooth sections gives a local frame;
its original end coefficient is invertible at the chosen point. -/
theorem actualNormalEndGauge_contDiffAt
    (side : Bool) (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side) :
    ContDiffAt ℝ ∞ (actualNormalEndGauge S side s) z.val := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let q := coverPoint nu C.chart z
  let H := actualPhysicalEndHilbertFrame S side q hend
  let b := Module.finBasis ℝ SU2HilbertTrace.HilbertSU2
  choose T hT hTq using fun i => smoothSection_value_exists (𝓡 4) AdjointModel
    (Fiber S.bundle) q (H.symm (b i))
  let f := coverBaseExtension S.bundle C q
  have hf := coverBaseExtension_contMDiffAt S.bundle C q z
  have hfz : f z.val = q := coverBaseExtension_apply S.bundle C q z
  have hfend : (f z.val).val ∈ actualEndOpen S.completion side := by rwa [hfz]
  let Q : Model 4 → SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2 :=
    fun y => b.constrL (fun i => nativeEndHilbertCoefficient S.bundle side (f y) (T i (f y)))
  let A : Model 4 → SU2HilbertTrace.HilbertSU2 →L[ℝ] AdjointModel :=
    fun y => b.constrL (fun i => localLift S.bundle C (T i) y)
  have hQcol (i) : ContDiffAt ℝ ∞
      (fun y => nativeEndHilbertCoefficient S.bundle side (f y) (T i (f y))) z.val := by
    exact (nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side f
      (fun y => T i (f y)) z.val hfend ((hT i (f z.val)).comp z.val hf)).contDiffAt
  have hAcol (i) : ContDiffAt ℝ ∞ (localLift S.bundle C (T i)) z.val :=
    (localLift_contDiffOn S.bundle S.adjoint C (T i) (hT i) z.val z.property).contDiffAt
      (C.offAxis_open.mem_nhds z.property)
  have hQ : ContDiffAt ℝ ∞ Q z.val := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    have heq : (fun y => Q y v) = fun y => ∑ i, b.equivFun v i •
        nativeEndHilbertCoefficient S.bundle side (f y) (T i (f y)) := by
      funext y
      exact b.constrL_apply _ v
    rw [heq]
    exact (ContDiffAt.sum fun i _ => (hQcol i).const_smul _).contDiffWithinAt
  have hA : ContDiffAt ℝ ∞ A z.val := by
    rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    have heq : (fun y => A y v) = fun y => ∑ i, b.equivFun v i •
        localLift S.bundle C (T i) y := by
      funext y
      exact b.constrL_apply _ v
    rw [heq]
    exact (ContDiffAt.sum fun i _ => (hAcol i).const_smul _).contDiffWithinAt
  have hQz : Q z.val = 1 := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change b.constrL _ (b i) = b i
    rw [b.constrL_basis, hfz, hTq i]
    change nativeEndHilbertCoefficient S.bundle side q (H.symm (b i)) = b i
    rw [← actualPhysicalEndHilbertFrame_apply S side q hend]
    exact H.apply_symm_apply _
  have hInv : ContDiffAt ℝ ∞ (fun y => Ring.inverse (Q y)) z.val := by
    have h0 : ContDiffAt ℝ ∞ (Ring.inverse :
        (SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2) →
        (SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2)) (Q z.val) := by
      rw [hQz]
      exact contDiffAt_ringInverse ℝ 1
    exact h0.comp z.val hQ
  have hunit : ∀ᶠ y in 𝓝 z.val, IsUnit (Q y) := by
    have h0 : IsUnit (Q z.val) := by rw [hQz]; exact isUnit_one
    exact hQ.continuousAt.eventually (Units.isOpen.mem_nhds h0)
  have hcomp : ∀ᶠ y in 𝓝 z.val,
      (actualNormalEndGauge S side s y).comp (Q y) = A y := by
    filter_upwards [C.offAxis_open.mem_nhds z.property,
      hf.continuousAt ((physicalEndOpen S.completion side).isOpen.mem_nhds hfend)]
      with y hy hye
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    change actualNormalEndGauge S side s y (b.constrL _ (b i)) = b.constrL _ (b i)
    rw [b.constrL_basis, b.constrL_basis]
    have hfy : f y = coverPoint nu C.chart ⟨y,hy⟩ :=
      coverBaseExtension_apply S.bundle C q ⟨y,hy⟩
    change (f y).val ∈ actualEndOpen S.completion side at hye
    rw [hfy] at hye ⊢
    exact actualNormalEndGauge_original_section S side s (T i) ⟨y,hy⟩ hye
  have hrec : ContDiffAt ℝ ∞ (fun y => (A y).comp (Ring.inverse (Q y))) z.val :=
    hA.clm_comp hInv
  apply hrec.congr_of_eventuallyEq
  filter_upwards [hunit,hcomp] with y hy he
  rw [← he, ContinuousLinearMap.comp_assoc]
  change actualNormalEndGauge S side s y =
    (actualNormalEndGauge S side s y).comp (Q y * Ring.inverse (Q y))
  rw [Ring.mul_inverse_cancel (Q y) hy]
  rfl

theorem actualEndHilbertSection_endParameter
    (side : Bool) (anchor : physicalEndOpen S.completion side) (T : Section S.bundle)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) :
    nativeProductEndHilbertSection S.bundle side T
      (endParameter S.completion side anchor q) =
        nativeEndHilbertCoefficient S.bundle side q (T q) := by
  rw [nativeProductEndHilbertSection_apply S.bundle side T _
    (endParameter_offAxis S.completion side anchor q hq),
    ← nativeEndHilbertCoefficient_product]
  exact congrArg (fun x => nativeEndHilbertCoefficient S.bundle side x (T x))
    (endPoint_endParameter S.completion side anchor q hq)

/-- The physical coefficient and original product coefficient are the
same function germ after the retained inverse end chart. -/
theorem actualEndHilbertSection_mvfderiv_endParameter
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side) (X : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    mvfderiv Completion.ambientEndModel (nativeProductEndHilbertSection S.bundle side T)
      (endParameter S.completion side anchor q)
      (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter S.completion side anchor) q X) =
      mvfderiv (𝓡 4) (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) q X := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have he : nativeProductEndHilbertSection S.bundle side T ∘
      endParameter S.completion side anchor =ᶠ[𝓝 q]
      (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) := by
    filter_upwards [(physicalEndOpen S.completion side).isOpen.mem_nhds hq] with x hx
    exact actualEndHilbertSection_endParameter S side anchor T x hx
  have hd : mvfderiv (𝓡 4)
      (nativeProductEndHilbertSection S.bundle side T ∘ endParameter S.completion side anchor) q =
      mvfderiv (𝓡 4) (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) q := by
    unfold mvfderiv
    rw [he.mfderiv_eq,he.eq_of_nhds]
    ext v
    rfl
  have hprod := (nativeProductEndHilbertSection_contMDiffAt S.bundle S.adjoint side T hT
    (endParameter S.completion side anchor q)
    (endParameter_offAxis S.completion side anchor q hq)).mdifferentiableAt (by simp)
  have hp := (endParameter_contMDiffAt S.completion side anchor q hq).mdifferentiableAt (by simp)
  rw [mvfderiv_comp q hprod hp] at hd
  exact congrArg (fun L => L X) hd

/-- The SAME original boundary action in physical end coordinates. -/
def actualPhysicalEndReferenceAction
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (X : TangentSpace (𝓡 4) q) :
    SU2HilbertTrace.HilbertSU2 →L[ℝ] SU2HilbertTrace.HilbertSU2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact SU2HilbertTrace.adjoint
    ⟨(S.boundary side).val (endBoundary S.completion side anchor q)
      (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X),
      (S.boundary side).property.1 _ _⟩

/-- The physical Hilbert coefficient satisfies the original reference
connection law, without an independently chosen product derivative. -/
theorem actualPhysicalEnd_reference_derivative (hS : S.GeometryConditions)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (T : Section S.bundle) (hT : SmoothSection S.bundle S.adjoint T)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val) (X : TangentSpace (𝓡 4) q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    nativeEndHilbertCoefficient S.bundle side q (S.nativeAdjoint.val T q X) =
      mvfderiv (𝓡 4) (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) q X +
      actualPhysicalEndReferenceAction S side anchor q X
        (nativeEndHilbertCoefficient S.bundle side q (T q)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hp : 1 < (endParameter S.completion side anchor q).2.val := by
    rw [endParameter_time S.completion side anchor q hq]
    exact ht
  have h := nativeProductEndHilbertConnection_product S.bundle S.adjoint S.reference
    S.nativeAdjoint S.boundary hS.ends side T hT (endParameter S.completion side anchor q)
    (endParameter_offAxis S.completion side anchor q hq) hp
    (mfderiv (𝓡 4) Completion.ambientEndModel (endParameter S.completion side anchor) q X)
  dsimp only at h
  rw [← nativeEndHilbertCoefficient_product, ← nativeEndHilbertCoefficient_product,
    endParameter_mfderiv_endVector S.completion side anchor q hq X,
    endPoint_endParameter S.completion side anchor q hq,
    actualEndHilbertSection_mvfderiv_endParameter S side anchor T hT q hq X,
    endBoundary_mfderiv_endSpatialVector S.completion side anchor q hq X,
    ← endBoundary_eq S.completion side anchor q hq] at h
  exact h

/-- The original normal reference coefficients are exactly the gauge
transform of the original end reference action. The gauge is the
literal retained fiber transition, and its derivative was supplied
above from original smooth sections. -/
theorem actualNormalEndGauge_reference_identity (hS : S.GeometryConditions)
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)
    (v : Model 4) (w : SU2HilbertTrace.HilbertSU2) :
    fderiv ℝ (actualNormalEndGauge S side s) z.val v w +
        referenceCoverCoefficients S hS s z.val v (actualNormalEndGauge S side s z.val w) =
      actualNormalEndGauge S side s z.val
        (actualPhysicalEndReferenceAction S side anchor
          (coverPoint nu (S.atlas.charts s).chart z)
          (coverTangent nu (S.atlas.charts s).chart z v) w) := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let C := S.atlas.charts s
  let q := coverPoint nu C.chart z
  let H := actualPhysicalEndHilbertFrame S side q hend
  obtain ⟨T,hT,hTq⟩ := smoothSection_value_exists (𝓡 4) AdjointModel (Fiber S.bundle) q (H.symm w)
  let f := coverBaseExtension S.bundle C q
  let h : Model 4 → SU2HilbertTrace.HilbertSU2 := fun y =>
    nativeEndHilbertCoefficient S.bundle side (f y) (T (f y))
  have hf := coverBaseExtension_contMDiffAt S.bundle C q z
  have hfz : f z.val = q := coverBaseExtension_apply S.bundle C q z
  have hcoef : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) q :=
    nativeEndHilbertCoefficient_along_contMDiffAt S.bundle S.adjoint side id T q hend (hT q)
  have hh : ContDiffAt ℝ ∞ h z.val := by
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
        (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) (f z.val) := by
      rw [hfz]
      exact hcoef
    exact (hc.comp z.val hf).contDiffAt
  have hw : h z.val = w := by
    change nativeEndHilbertCoefficient S.bundle side (f z.val) (T (f z.val)) = w
    rw [hfz,hTq,← actualPhysicalEndHilbertFrame_apply S side q hend]
    exact H.apply_symm_apply _
  have hgA (A : Fiber S.bundle q) :
      actualNormalEndGauge S side s z.val (nativeEndHilbertCoefficient S.bundle side q A) =
        C.fiberIsometry z A := by
    rw [actualNormalEndGauge_apply S side s z hend,
      ← actualPhysicalEndHilbertFrame_apply S side q hend]
    exact congrArg (C.fiberIsometry z) (H.symm_apply_apply A)
  have he : (fun y => actualNormalEndGauge S side s y (h y)) =ᶠ[𝓝 z.val]
      localLift S.bundle C T := by
    have hfend : (f z.val).val ∈ actualEndOpen S.completion side := by rwa [hfz]
    filter_upwards [C.offAxis_open.mem_nhds z.property,
      hf.continuousAt ((physicalEndOpen S.completion side).isOpen.mem_nhds hfend)]
      with y hy hye
    have hfy : f y = coverPoint nu C.chart ⟨y,hy⟩ :=
      coverBaseExtension_apply S.bundle C q ⟨y,hy⟩
    change (f y).val ∈ actualEndOpen S.completion side at hye
    change actualNormalEndGauge S side s y
      (nativeEndHilbertCoefficient S.bundle side (f y) (T (f y))) = _
    rw [hfy] at hye ⊢
    exact actualNormalEndGauge_original_section S side s T ⟨y,hy⟩ hye
  have hlocal : localLift S.bundle C T z.val = actualNormalEndGauge S side s z.val w := by
    rw [← he.eq_of_nhds,hw]
  have hgd : fderiv ℝ (localLift S.bundle C T) z.val v =
      actualNormalEndGauge S side s z.val (fderiv ℝ h z.val v) +
        fderiv ℝ (actualNormalEndGauge S side s) z.val v w := by
    rw [← he.fderiv_eq,
      fderiv_clm_apply ((actualNormalEndGauge_contDiffAt S side s z hend).differentiableAt (by simp))
        (hh.differentiableAt (by simp)),hw]
    rfl
  have hchain := mvfderiv_comp_apply_of_eq z.val (hcoef.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) hfz
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  change mvfderiv 𝓘(ℝ,Model 4) h z.val
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) = _ at hchain
  rw [mvfderiv_eq_fderiv] at hchain
  change fderiv ℝ h z.val v =
    mvfderiv (𝓡 4) (fun x => nativeEndHilbertCoefficient S.bundle side x (T x)) q
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) at hchain
  rw [coverBaseExtension_mfderiv_apply S.bundle C q z v] at hchain
  have href := actualPhysicalEnd_reference_derivative S hS side anchor T hT q hend ht
    (coverTangent nu C.chart z v)
  rw [← hchain] at href
  have hwq : nativeEndHilbertCoefficient S.bundle side q (T q) = w := by
    have hw' := hw
    change nativeEndHilbertCoefficient S.bundle side (f z.val) (T (f z.val)) = w at hw'
    rwa [hfz] at hw'
  rw [hwq] at href
  have hcov := coverDirection_localLift S.bundle C S.adjoint S.reference S.nativeAdjoint
    (referenceCoverCoefficients S hS s) (referenceCoverCoefficients_condition S hS s) T hT z v
  change fderiv ℝ (localLift S.bundle C T) z.val v +
    referenceCoverCoefficients S hS s z.val v (localLift S.bundle C T z.val) =
      C.fiberIsometry z (S.nativeAdjoint.val T q (coverTangent nu C.chart z v)) at hcov
  rw [hgd,hlocal,← hgA,href,map_add] at hcov
  exact add_left_cancel (by simpa only [add_assoc] using hcov)

#print axioms actualNormalEndGauge_contDiffAt
#print axioms actualPhysicalEnd_reference_derivative
#print axioms actualNormalEndGauge_reference_identity

end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalReferenceCalculus
end
