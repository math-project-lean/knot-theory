import KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame

/-! Literal compact-side incoming source orientation. Its original
increasing-time/angular frame has negative determinant. Reversing only the
first evaluation vector gives the positive frame used for the unchanged
original quotient-normal orientation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingSurfaceCollar001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching

open SourceOriginalSurfaceCollarFrame

def incomingSignedSurfaceTimeAngularFrame : Fin 2 → ℝ × ℝ := ![(0,-1),(1,0)]

variable {K : Representative} (d : ImmersedDisk K)

def originalNegativeIncomingSurfaceCollar (p : ℝ × negativeSeamTimeOpen d) : PuncturedSource d :=
  restrictedInnerSourceCollar d (Circle.exp p.1,negativeSeamToCollar d p.2)

theorem originalNegativeIncomingSurfaceCollar_smooth :
    ContMDiff SurfaceAngleTimeModel (𝓡∂ 2) ∞ (originalNegativeIncomingSurfaceCollar d) :=
  (restrictedInnerSourceCollar_smooth d).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk
      ((negativeSeamToCollar_contMDiff d).comp contMDiff_snd))

theorem originalNegativeIncomingSurfaceCollar_val (p : ℝ × negativeSeamTimeOpen d) :
    (originalNegativeIncomingSurfaceCollar d p : E2)=(punctureGeometry d).center + ((punctureGeometry d).radius-p.2.val) • circlePoint (Circle.exp p.1) := by
  change (innerSourceCollar d (Circle.exp p.1,
    globalCollarTimeInclusion d (negativeSeamToCollar d p.2)) : E2)=_
  rw [innerSourceCollar_val]
  change (punctureGeometry d).center +
    ((punctureGeometry d).radius + (-p.2.val)) • circlePoint (Circle.exp p.1) = _
  simp only [sub_eq_add_neg]

theorem originalNegativeIncomingSurfaceCollar_seam (p : ℝ × negativeSeamTimeOpen d) :
    innerSurfaceSeam d (Circle.exp p.1,negativeSeamToSeam d p.2)=
      surfaceCore d (originalNegativeIncomingSurfaceCollar d p) := by
  have ht : (negativeSeamToSeam d p.2).val ≤ 0 := p.2.property.2.le
  simp only [innerSurfaceSeam,dif_pos ht]
  rfl

private theorem originalIncomingPolarDerivative (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (punctureGeometry d).center +
      ((punctureGeometry d).radius-q.2) • circlePoint (Circle.exp q.1))
      ((-(ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight (circlePoint (Circle.exp p.1)) +
        ((punctureGeometry d).radius-p.2) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sourceAngularVelocity p.1))) p := by
  have ha := (circlePoint_exp_hasDerivAt p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have ht : HasFDerivAt (fun q : ℝ × ℝ => (punctureGeometry d).radius-q.2)
      (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_sub (punctureGeometry d).radius
  convert (ht.smul ha).const_add (punctureGeometry d).center using 1 <;>
    ext v i <;> simp

theorem originalNegativeIncomingSurfaceCollar_mvfderiv
    (p : ℝ × negativeSeamTimeOpen d) (v : ℝ × ℝ) :
    mvfderiv SurfaceAngleTimeModel
      (fun q => (originalNegativeIncomingSurfaceCollar d q : E2)) p v =
      (-v.2) • circlePoint (Circle.exp p.1) +
        ((punctureGeometry d).radius-p.2.val) • (v.1 • sourceAngularVelocity p.1) := by
  let F : ℝ × ℝ → E2 := fun q => (punctureGeometry d).center +
    ((punctureGeometry d).radius-q.2) • circlePoint (Circle.exp q.1)
  let j : ℝ × negativeSeamTimeOpen d → ℝ × ℝ := fun q => (q.1,q.2.val)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have he : (fun q => (originalNegativeIncomingSurfaceCollar d q : E2))=F ∘ j :=
    funext (originalNegativeIncomingSurfaceCollar_val d)
  have hF : MDifferentiableAt SurfaceAngleTimeModel 𝓘(ℝ,E2) F (j p) := by
    rw [SurfaceAngleTimeModel,← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (originalIncomingPolarDerivative d (j p)).differentiableAt.mdifferentiableAt
  rw [he,mvfderiv_comp_apply p hF
    ((hj p).mdifferentiableAt (by simp))]
  have hdj : mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v=v := by
    change mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel
      (Prod.map (id : ℝ → ℝ) (Subtype.val : negativeSeamTimeOpen d → ℝ)) p v=v
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((contMDiff_subtype_val (U := negativeSeamTimeOpen d) (n := ∞) p.2).mdifferentiableAt
        (by simp)),mfderiv_id]
    change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (Subtype.val : negativeSeamTimeOpen d → ℝ) p.2 v.2)=v
    rw [actualOpenTime_mfderiv_val]
    rfl
  rw [hdj,SurfaceAngleTimeModel,← modelWithCornersSelf_prod,chartedSpaceSelf_prod,
    mvfderiv_eq_fderiv,(originalIncomingPolarDerivative d (j p)).fderiv]
  rfl

theorem originalNegativeIncomingSurfaceCollar_positive_frame
    (p : ℝ × negativeSeamTimeOpen d) :
    PositiveSourceFrame d (originalNegativeIncomingSurfaceCollar d p)
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡∂ 2) (originalNegativeIncomingSurfaceCollar d) p
        (incomingSignedSurfaceTimeAngularFrame i)) := by
  have hs := (originalNegativeIncomingSurfaceCollar_smooth d p).mdifferentiableAt (by simp)
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞
      (Subtype.val : PuncturedSource d → E2) := puncturedSource_inclusion_smooth d
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
      (originalNegativeIncomingSurfaceCollar d p)
      (mfderiv SurfaceAngleTimeModel (𝓡∂ 2) (originalNegativeIncomingSurfaceCollar d) p
        (incomingSignedSurfaceTimeAngularFrame i)))
  simp only [← mvfderiv_comp_apply p ((hv _).mdifferentiableAt (by simp)) hs]
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv SurfaceAngleTimeModel
      (fun q => (originalNegativeIncomingSurfaceCollar d q : E2)) p
      (incomingSignedSurfaceTimeAngularFrame i))
  simp only [originalNegativeIncomingSurfaceCollar_mvfderiv]
  have hframe : (fun i => (-(incomingSignedSurfaceTimeAngularFrame i).2) • circlePoint (Circle.exp p.1) +
      ((punctureGeometry d).radius-p.2.val) • ((incomingSignedSurfaceTimeAngularFrame i).1 • sourceAngularVelocity p.1)) =
      ![circlePoint (Circle.exp p.1),((punctureGeometry d).radius-p.2.val) • sourceAngularVelocity p.1] := by
    funext i
    fin_cases i <;> simp [incomingSignedSurfaceTimeAngularFrame]
  rw [hframe]
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![circlePoint (Circle.exp p.1),((punctureGeometry d).radius-p.2.val) • sourceAngularVelocity p.1] = (punctureGeometry d).radius-p.2.val := by
    change sourceFrameDet (circlePoint (Circle.exp p.1))
      (((punctureGeometry d).radius-p.2.val) • sourceAngularVelocity p.1)=_
    exact source_radial_angular_det _ _
  rw [hdet]
  exact actualNegativeInner_radius_pos d p.2

theorem originalNegativeIncomingSurfaceCollar_original_orientation (G : Geometry d)
    (p : ℝ × negativeSeamTimeOpen d) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    0 < G.surfaceOrientation.topForm (surfaceCore d (originalNegativeIncomingSurfaceCollar d p))
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2)
        (surfaceCore d ∘ originalNegativeIncomingSurfaceCollar d) p (incomingSignedSurfaceTimeAngularFrame i)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  rw [mfderiv_comp p ((G.surfaceCore_smooth _).mdifferentiableAt (by simp))
    ((originalNegativeIncomingSurfaceCollar_smooth d p).mdifferentiableAt (by simp))]
  exact G.surfaceOrientation_core _ _ (originalNegativeIncomingSurfaceCollar_positive_frame d p)

#print axioms originalNegativeIncomingSurfaceCollar_original_orientation

end KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingSurfaceCollar001
