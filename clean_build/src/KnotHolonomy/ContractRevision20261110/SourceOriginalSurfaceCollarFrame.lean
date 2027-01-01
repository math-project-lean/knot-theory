import KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching

/-! The literal compact-side OUTGOING surface collar has positive
time-first/angular-second frame in the retained original source plane.
The same frame is read by the original G.surfaceOrientation. No surface
orientation or completion is selected anew. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching

abbrev SurfaceAngleTimeModel := (𝓘(ℝ,ℝ)).prod 𝓘(ℝ,ℝ)

def originalSurfaceTimeAngularFrame : Fin 2 → ℝ × ℝ := ![(0,1),(1,0)]

variable {K : Representative} (d : ImmersedDisk K)

def originalNegativeSurfaceCollar (p : ℝ × negativeSeamTimeOpen d) : PuncturedSource d :=
  restrictedOuterSourceCollar d (Circle.exp p.1,negativeSeamToCollar d p.2)

theorem originalNegativeSurfaceCollar_smooth :
    ContMDiff SurfaceAngleTimeModel (𝓡∂ 2) ∞ (originalNegativeSurfaceCollar d) :=
  (restrictedOuterSourceCollar_smooth d).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk
      ((negativeSeamToCollar_contMDiff d).comp contMDiff_snd))

theorem originalNegativeSurfaceCollar_val (p : ℝ × negativeSeamTimeOpen d) :
    (originalNegativeSurfaceCollar d p : E2)=(1+p.2.val) • circlePoint (Circle.exp p.1) := by
  change (outerSourceCollar d (Circle.exp p.1,
    globalCollarTimeInclusion d (negativeSeamToCollar d p.2)) : E2)=_
  rw [outerSourceCollar_val]
  change (1-(-p.2.val)) • circlePoint (Circle.exp p.1)=_
  rw [sub_neg_eq_add]

theorem originalNegativeSurfaceCollar_seam (p : ℝ × negativeSeamTimeOpen d) :
    outerSurfaceSeam d (Circle.exp p.1,negativeSeamToSeam d p.2)=
      surfaceCore d (originalNegativeSurfaceCollar d p) := by
  have ht : (negativeSeamToSeam d p.2).val ≤ 0 := p.2.property.2.le
  simp only [outerSurfaceSeam,dif_pos ht]
  rfl

private theorem originalPolarDerivative (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (1+q.2) • circlePoint (Circle.exp q.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (circlePoint (Circle.exp p.1)) +
        (1+p.2) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (sourceAngularVelocity p.1))) p := by
  have ha := (circlePoint_exp_hasDerivAt p.1).hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have ht : HasFDerivAt (fun q : ℝ × ℝ => 1+q.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_add 1
  convert ht.smul ha using 1 <;> ext v i <;> simp

theorem originalNegativeSurfaceCollar_mvfderiv
    (p : ℝ × negativeSeamTimeOpen d) (v : ℝ × ℝ) :
    mvfderiv SurfaceAngleTimeModel
      (fun q => (originalNegativeSurfaceCollar d q : E2)) p v =
      v.2 • circlePoint (Circle.exp p.1) +
        (1+p.2.val) • (v.1 • sourceAngularVelocity p.1) := by
  let F : ℝ × ℝ → E2 := fun q => (1+q.2) • circlePoint (Circle.exp q.1)
  let j : ℝ × negativeSeamTimeOpen d → ℝ × ℝ := fun q => (q.1,q.2.val)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have he : (fun q => (originalNegativeSurfaceCollar d q : E2))=F ∘ j :=
    funext (originalNegativeSurfaceCollar_val d)
  have hF : MDifferentiableAt SurfaceAngleTimeModel 𝓘(ℝ,E2) F (j p) := by
    rw [SurfaceAngleTimeModel,← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (originalPolarDerivative (j p)).differentiableAt.mdifferentiableAt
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
    mvfderiv_eq_fderiv,(originalPolarDerivative (j p)).fderiv]
  rfl

theorem originalNegativeSurfaceCollar_positive_frame
    (p : ℝ × negativeSeamTimeOpen d) :
    PositiveSourceFrame d (originalNegativeSurfaceCollar d p)
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡∂ 2) (originalNegativeSurfaceCollar d) p
        (originalSurfaceTimeAngularFrame i)) := by
  have hs := (originalNegativeSurfaceCollar_smooth d p).mdifferentiableAt (by simp)
  have hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E2) ∞
      (Subtype.val : PuncturedSource d → E2) := puncturedSource_inclusion_smooth d
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv (𝓡∂ 2) (Subtype.val : PuncturedSource d → E2)
      (originalNegativeSurfaceCollar d p)
      (mfderiv SurfaceAngleTimeModel (𝓡∂ 2) (originalNegativeSurfaceCollar d) p
        (originalSurfaceTimeAngularFrame i)))
  simp only [← mvfderiv_comp_apply p ((hv _).mdifferentiableAt (by simp)) hs]
  change 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
    (fun i => mvfderiv SurfaceAngleTimeModel
      (fun q => (originalNegativeSurfaceCollar d q : E2)) p
      (originalSurfaceTimeAngularFrame i))
  simp only [originalNegativeSurfaceCollar_mvfderiv]
  have hframe : (fun i => (originalSurfaceTimeAngularFrame i).2 • circlePoint (Circle.exp p.1) +
      (1+p.2.val) • ((originalSurfaceTimeAngularFrame i).1 • sourceAngularVelocity p.1)) =
      ![circlePoint (Circle.exp p.1),(1+p.2.val) • sourceAngularVelocity p.1] := by
    funext i
    fin_cases i <;> simp [originalSurfaceTimeAngularFrame]
  rw [hframe]
  have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![circlePoint (Circle.exp p.1),(1+p.2.val) • sourceAngularVelocity p.1] = 1+p.2.val := by
    change sourceFrameDet (circlePoint (Circle.exp p.1))
      ((1+p.2.val) • sourceAngularVelocity p.1)=_
    exact source_radial_angular_det _ _
  rw [hdet]
  exact actualNegativeOuter_radius_pos d p.2

theorem originalNegativeSurfaceCollar_original_orientation (G : Geometry d)
    (p : ℝ × negativeSeamTimeOpen d) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    0 < G.surfaceOrientation.topForm (surfaceCore d (originalNegativeSurfaceCollar d p))
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2)
        (surfaceCore d ∘ originalNegativeSurfaceCollar d) p (originalSurfaceTimeAngularFrame i)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  rw [mfderiv_comp p ((G.surfaceCore_smooth _).mdifferentiableAt (by simp))
    ((originalNegativeSurfaceCollar_smooth d p).mdifferentiableAt (by simp))]
  exact G.surfaceOrientation_core _ _ (originalNegativeSurfaceCollar_positive_frame d p)

end KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame
