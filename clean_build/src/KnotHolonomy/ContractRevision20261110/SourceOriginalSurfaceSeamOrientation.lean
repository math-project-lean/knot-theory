import KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame

/-! Positive time-first/angular-second surface orientation on the SAME
entire original outgoing seam, hence on its positive physical end.
The sign is fixed on the actual compact source collar and propagated
by nonvanishing of the genuine pulled-back original orientation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceSeamOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualOrientationFrameContinuity
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationConstancy
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open SourceOriginalSurfaceCollarFrame

theorem originalSurfaceTimeAngularFrame_independent :
    LinearIndependent ℝ originalSurfaceTimeAngularFrame := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg Prod.snd hc
  have h1 := congrArg Prod.fst hc
  have hc0 : c 0=0 := by simpa [Fin.sum_univ_two,originalSurfaceTimeAngularFrame] using h0
  have hc1 : c 1=0 := by simpa [Fin.sum_univ_two,originalSurfaceTimeAngularFrame] using h1
  fin_cases i
  · exact hc0
  · exact hc1

def originalSurfaceTimeAngularBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank originalSurfaceTimeAngularFrame_independent (by simp)

theorem originalSurfaceTimeAngularBasis_apply :
    (originalSurfaceTimeAngularBasis : Fin 2 → ℝ × ℝ)=originalSurfaceTimeAngularFrame := by
  simp only [originalSurfaceTimeAngularBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

variable {K : Representative} (d : ImmersedDisk K)

def originalOutgoingSurfaceAngleSeam (p : ℝ × SeamTime d) : Surface d :=
  outerSurfaceSeam d (Circle.exp p.1,p.2)

variable (G : Geometry d)

theorem originalOutgoingSurfaceAngleSeam_smooth :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff SurfaceAngleTimeModel (𝓡 2) ∞ (originalOutgoingSurfaceAngleSeam d) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact (G.outerSurfaceSeam_immersion.contMDiff).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

theorem originalOutgoingSurfaceAngleSeam_derivative_injective (p : ℝ × SeamTime d) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    Injective (mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d) p) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let j : ℝ × SeamTime d → Circle × SeamTime d := Prod.map Circle.exp id
  have hj : ContMDiff SurfaceAngleTimeModel surfaceEndModel ∞ j :=
    contMDiff_circleExp.prodMap contMDiff_id
  have hcircle : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hi : Injective (mfderiv SurfaceAngleTimeModel surfaceEndModel j p) := by
    intro v w h
    change (mfderiv SurfaceAngleTimeModel surfaceEndModel (Prod.map Circle.exp id) p) v =
      (mfderiv SurfaceAngleTimeModel surfaceEndModel (Prod.map Circle.exp id) p) w at h
    rw [mfderiv_prodMap ((hcircle p.1).mdifferentiableAt (by simp))
      mdifferentiableAt_id,mfderiv_id] at h
    have ht := congrArg Prod.snd h
    have ha := congrArg (fun z : (Model 1) × ℝ => circleNativeAngularForm (Circle.exp p.1) z.1) h
    have hr (v : ℝ) : circleNativeAngularForm (Circle.exp p.1)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp p.1 v)=v := by
      exact circleNativeAngularForm_linear_exp (ContinuousLinearMap.id ℝ ℝ) p.1 v
    change circleNativeAngularForm (Circle.exp p.1)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp p.1 v.1)=
      circleNativeAngularForm (Circle.exp p.1)
      (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp p.1 w.1) at ha
    rw [hr,hr] at ha
    exact Prod.ext ha ht
  have hs : Injective (mfderiv surfaceEndModel (𝓡 2) (outerSurfaceSeam d) (j p)) :=
    G.outerSurfaceSeam_immersion.mfderiv_injective (by simp) (j p)
  change Injective (mfderiv SurfaceAngleTimeModel (𝓡 2) (outerSurfaceSeam d ∘ j) p)
  rw [mfderiv_comp p ((G.outerSurfaceSeam_immersion.contMDiff _).mdifferentiableAt (by simp))
    ((hj p).mdifferentiableAt (by simp))]
  exact hs.comp hi

def originalSurfaceSeamOrientationCoefficient (p : ℝ × SeamTime d) : ℝ := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact G.surfaceOrientation.topForm (originalOutgoingSurfaceAngleSeam d p)
    (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d) p
      (originalSurfaceTimeAngularFrame i))

theorem originalSurfaceSeamOrientationCoefficient_ne_zero (p : ℝ × SeamTime d) :
    originalSurfaceSeamOrientationCoefficient d G p ≠ 0 := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let L := mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d) p
  let e := LinearMap.linearEquivOfInjective L.toLinearMap
    (originalOutgoingSurfaceAngleSeam_derivative_injective d G p)
    (show Module.finrank ℝ (ℝ × ℝ)=Module.finrank ℝ (Model 2) by simp [Model])
  let b := originalSurfaceTimeAngularBasis.map e
  let A := G.surfaceOrientation.topForm (originalOutgoingSurfaceAngleSeam d p)
  have hA : A ≠ 0 := G.surfaceOrientation.nonvanishing _
  have hne : A b ≠ 0 := by
    intro h
    have hz : A.toAlternatingMap=0 := (AlternatingMap.map_basis_eq_zero_iff b A.toAlternatingMap).mp h
    exact hA (ContinuousAlternatingMap.toAlternatingMap_injective hz)
  have he : (b : Fin 2 → Model 2)=fun i => L (originalSurfaceTimeAngularFrame i) := by
    funext i
    change e (originalSurfaceTimeAngularBasis i)=_
    rw [originalSurfaceTimeAngularBasis_apply]
    rfl
  change A (fun i => L (originalSurfaceTimeAngularFrame i)) ≠ 0
  rwa [he] at hne

theorem originalSurfaceSeamOrientationCoefficient_continuous (theta : ℝ) :
    Continuous (fun t : SeamTime d => originalSurfaceSeamOrientationCoefficient d G (theta,t)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold; letI := G.surfaceT2
  let F := originalOutgoingSurfaceAngleSeam d
  let f := fun t : SeamTime d => F (theta,t)
  let v := fun (t : SeamTime d) (i : Fin 2) =>
    mfderiv SurfaceAngleTimeModel (𝓡 2) F (theta,t) (originalSurfaceTimeAngularFrame i)
  have hF := originalOutgoingSurfaceAngleSeam_smooth d G
  have hf : Continuous f := hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hv (i : Fin 2) : Continuous
      (fun t : SeamTime d => (⟨f t,v t i⟩ : TangentBundle (𝓡 2) (Surface d))) := by
    have hc : Continuous (fun t : SeamTime d =>
        ((⟨theta,(originalSurfaceTimeAngularFrame i).1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ),
         (⟨t,(originalSurfaceTimeAngularFrame i).2⟩ : TangentBundle 𝓘(ℝ,ℝ) (SeamTime d)))) :=
      continuous_const.prodMk (actualOpenTime_constant_tangent_continuous (seamTimeOpen d) _)
    have hp := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
      (M := ℝ) (M' := SeamTime d) (n := ∞)).continuous.comp hc
    exact (hF.continuous_tangentMap (by simp)).comp hp
  rw [continuous_iff_continuousAt]
  intro t
  exact orientationFrame_continuousAt G.surfaceOrientation f t hf.continuousAt v
    (fun i => (hv i).continuousAt)

theorem originalSurfaceSeamOrientationSign_eq (theta : ℝ) (a b : SeamTime d) :
    nativeScalarOrientationSign (originalSurfaceSeamOrientationCoefficient d G (theta,a))=
      nativeScalarOrientationSign (originalSurfaceSeamOrientationCoefficient d G (theta,b)) := by
  letI : PreconnectedSpace (SeamTime d) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact scalarOrientationSign_eq_on_preconnected isPreconnected_univ
    (originalSurfaceSeamOrientationCoefficient_continuous d G theta).continuousOn
    (fun t _ => originalSurfaceSeamOrientationCoefficient_ne_zero d G (theta,t))
    (mem_univ a) (mem_univ b)

theorem originalSurfaceSeamOrientationCoefficient_negative_time_positive
    (theta : ℝ) (t : negativeSeamTimeOpen d) :
    0 < originalSurfaceSeamOrientationCoefficient d G (theta,negativeSeamToSeam d t) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let j : ℝ × negativeSeamTimeOpen d → ℝ × SeamTime d := Prod.map id (negativeSeamToSeam d)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_id.prodMap (negativeSeamToSeam_contMDiff d)
  have he : originalOutgoingSurfaceAngleSeam d ∘ j=
      surfaceCore d ∘ originalNegativeSurfaceCollar d := funext (originalNegativeSurfaceCollar_seam d)
  have hd (v : ℝ × ℝ) :
      mfderiv SurfaceAngleTimeModel (𝓡 2) (surfaceCore d ∘ originalNegativeSurfaceCollar d)
        (theta,t) v =
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d)
        (theta,negativeSeamToSeam d t) v := by
    rw [← he,mfderiv_comp (theta,t)
      ((originalOutgoingSurfaceAngleSeam_smooth d G _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))]
    have hdj : mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j (theta,t) v=v := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        ((negativeSeamToSeam_contMDiff d t).mdifferentiableAt (by simp)),mfderiv_id]
      change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (negativeSeamToSeam d) t v.2)=v
      rw [actualOpenTimeMap_mfderiv _ _ _ (negativeSeamToSeam_contMDiff d) (fun _ => rfl)]
      rfl
    change mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d)
      (theta,negativeSeamToSeam d t)
      (mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j (theta,t) v)=_
    rw [hdj]
  unfold originalSurfaceSeamOrientationCoefficient
  change 0 < G.surfaceOrientation.topForm
    (outerSurfaceSeam d (Circle.exp theta,negativeSeamToSeam d t)) _
  erw [originalNegativeSurfaceCollar_seam d (theta,t)]
  simp only [← hd]
  exact originalNegativeSurfaceCollar_original_orientation d G (theta,t)

theorem originalSurfaceSeamOrientationCoefficient_positive (theta : ℝ) (t : SeamTime d) :
    0 < originalSurfaceSeamOrientationCoefficient d G (theta,t) := by
  have hs := originalSurfaceSeamOrientationSign_eq d G theta t
    (negativeSeamToSeam d (actualNegativeSeamSeed d))
  have hp := originalSurfaceSeamOrientationCoefficient_negative_time_positive d G theta
    (actualNegativeSeamSeed d)
  by_contra h
  simp only [nativeScalarOrientationSign,if_neg h,if_pos hp] at hs
  norm_num at hs

def originalOutgoingSurfaceAngleEnd (p : ℝ × PositiveTime) : Surface d :=
  outerOpenSurfaceEnd d (Circle.exp p.1,p.2)

theorem originalOutgoingSurfaceAngleSeam_positive_time (p : ℝ × PositiveTime) :
    originalOutgoingSurfaceAngleSeam d (p.1,actualPositiveTimeToSeam d p.2)=
      originalOutgoingSurfaceAngleEnd d p := by
  have ht : ¬ (actualPositiveTimeToSeam d p.2).val ≤ 0 := not_le.mpr p.2.property
  simp only [originalOutgoingSurfaceAngleSeam,outerSurfaceSeam,dite_eq_right ht]
  rfl

theorem originalOutgoingSurfaceAngleEnd_orientation (p : ℝ × PositiveTime) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    0 < G.surfaceOrientation.topForm (originalOutgoingSurfaceAngleEnd d p)
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d) p
        (originalSurfaceTimeAngularFrame i)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let j : ℝ × PositiveTime → ℝ × SeamTime d := Prod.map id (actualPositiveTimeToSeam d)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_id.prodMap (actualPositiveTimeToSeam_contMDiff d)
  have he : originalOutgoingSurfaceAngleSeam d ∘ j=originalOutgoingSurfaceAngleEnd d :=
    funext (originalOutgoingSurfaceAngleSeam_positive_time d)
  have hd (v : ℝ × ℝ) :
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d) p v=
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d) (j p) v := by
    rw [← he,mfderiv_comp p
      ((originalOutgoingSurfaceAngleSeam_smooth d G _).mdifferentiableAt (by simp))
      ((hj p).mdifferentiableAt (by simp))]
    have hdj : mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v=v := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        ((actualPositiveTimeToSeam_contMDiff d p.2).mdifferentiableAt (by simp)),mfderiv_id]
      change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (actualPositiveTimeToSeam d) p.2 v.2)=v
      rw [actualOpenTimeMap_mfderiv _ _ _ (actualPositiveTimeToSeam_contMDiff d) (fun _ => rfl)]
      rfl
    change mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleSeam d) (j p)
      (mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v)=_
    rw [hdj]
  have hp := originalSurfaceSeamOrientationCoefficient_positive d G p.1 (j p).2
  unfold originalSurfaceSeamOrientationCoefficient at hp
  erw [originalOutgoingSurfaceAngleSeam_positive_time d p] at hp
  simp only [hd]
  exact hp

end KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceSeamOrientation
