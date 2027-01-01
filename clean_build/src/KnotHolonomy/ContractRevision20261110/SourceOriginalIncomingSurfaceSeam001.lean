import KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingSurfaceCollar001

/-! The positive (-time,angular) evaluation frame on the SAME original
incoming surface seam. The increasing-time frame remains negative. The
actual source collar fixes the sign, and immersion/nonvanishing propagates
it to the original positive-time incoming end. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingSurfaceSeam001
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
open SourceOriginalSurfaceCollarFrame SourceOriginalIncomingSurfaceCollar001

theorem incomingSignedSurfaceTimeAngularFrame_independent :
    LinearIndependent ℝ incomingSignedSurfaceTimeAngularFrame := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrArg Prod.snd hc
  have h1 := congrArg Prod.fst hc
  have hc0 : c 0=0 := by simpa [Fin.sum_univ_two,incomingSignedSurfaceTimeAngularFrame] using h0
  have hc1 : c 1=0 := by simpa [Fin.sum_univ_two,incomingSignedSurfaceTimeAngularFrame] using h1
  fin_cases i
  · exact hc0
  · exact hc1

def incomingSignedSurfaceTimeAngularBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank incomingSignedSurfaceTimeAngularFrame_independent (by simp)

theorem incomingSignedSurfaceTimeAngularBasis_apply :
    (incomingSignedSurfaceTimeAngularBasis : Fin 2 → ℝ × ℝ)=incomingSignedSurfaceTimeAngularFrame := by
  simp only [incomingSignedSurfaceTimeAngularBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

variable {K : Representative} (d : ImmersedDisk K)

def originalIncomingSurfaceAngleSeam (p : ℝ × SeamTime d) : Surface d :=
  innerSurfaceSeam d (Circle.exp p.1,p.2)

variable (G : Geometry d)

theorem originalIncomingSurfaceAngleSeam_smooth :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff SurfaceAngleTimeModel (𝓡 2) ∞ (originalIncomingSurfaceAngleSeam d) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact (G.innerSurfaceSeam_immersion.contMDiff).comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

theorem originalIncomingSurfaceAngleSeam_derivative_injective (p : ℝ × SeamTime d) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    Injective (mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d) p) := by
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
  have hs : Injective (mfderiv surfaceEndModel (𝓡 2) (innerSurfaceSeam d) (j p)) :=
    G.innerSurfaceSeam_immersion.mfderiv_injective (by simp) (j p)
  change Injective (mfderiv SurfaceAngleTimeModel (𝓡 2) (innerSurfaceSeam d ∘ j) p)
  rw [mfderiv_comp p ((G.innerSurfaceSeam_immersion.contMDiff _).mdifferentiableAt (by simp))
    ((hj p).mdifferentiableAt (by simp))]
  exact hs.comp hi

def incomingSignedSurfaceSeamOrientationCoefficient (p : ℝ × SeamTime d) : ℝ := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact G.surfaceOrientation.topForm (originalIncomingSurfaceAngleSeam d p)
    (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d) p
      (incomingSignedSurfaceTimeAngularFrame i))

theorem incomingSignedSurfaceSeamOrientationCoefficient_ne_zero (p : ℝ × SeamTime d) :
    incomingSignedSurfaceSeamOrientationCoefficient d G p ≠ 0 := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let L := mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d) p
  let e := LinearMap.linearEquivOfInjective L.toLinearMap
    (originalIncomingSurfaceAngleSeam_derivative_injective d G p)
    (show Module.finrank ℝ (ℝ × ℝ)=Module.finrank ℝ (Model 2) by simp [Model])
  let b := incomingSignedSurfaceTimeAngularBasis.map e
  let A := G.surfaceOrientation.topForm (originalIncomingSurfaceAngleSeam d p)
  have hA : A ≠ 0 := G.surfaceOrientation.nonvanishing _
  have hne : A b ≠ 0 := by
    intro h
    have hz : A.toAlternatingMap=0 := (AlternatingMap.map_basis_eq_zero_iff b A.toAlternatingMap).mp h
    exact hA (ContinuousAlternatingMap.toAlternatingMap_injective hz)
  have he : (b : Fin 2 → Model 2)=fun i => L (incomingSignedSurfaceTimeAngularFrame i) := by
    funext i
    change e (incomingSignedSurfaceTimeAngularBasis i)=_
    rw [incomingSignedSurfaceTimeAngularBasis_apply]
    rfl
  change A (fun i => L (incomingSignedSurfaceTimeAngularFrame i)) ≠ 0
  rwa [he] at hne

theorem incomingSignedSurfaceSeamOrientationCoefficient_continuous (theta : ℝ) :
    Continuous (fun t : SeamTime d => incomingSignedSurfaceSeamOrientationCoefficient d G (theta,t)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold; letI := G.surfaceT2
  let F := originalIncomingSurfaceAngleSeam d
  let f := fun t : SeamTime d => F (theta,t)
  let v := fun (t : SeamTime d) (i : Fin 2) =>
    mfderiv SurfaceAngleTimeModel (𝓡 2) F (theta,t) (incomingSignedSurfaceTimeAngularFrame i)
  have hF := originalIncomingSurfaceAngleSeam_smooth d G
  have hf : Continuous f := hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hv (i : Fin 2) : Continuous
      (fun t : SeamTime d => (⟨f t,v t i⟩ : TangentBundle (𝓡 2) (Surface d))) := by
    have hc : Continuous (fun t : SeamTime d =>
        ((⟨theta,(incomingSignedSurfaceTimeAngularFrame i).1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ),
         (⟨t,(incomingSignedSurfaceTimeAngularFrame i).2⟩ : TangentBundle 𝓘(ℝ,ℝ) (SeamTime d)))) :=
      continuous_const.prodMk (actualOpenTime_constant_tangent_continuous (seamTimeOpen d) _)
    have hp := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
      (M := ℝ) (M' := SeamTime d) (n := ∞)).continuous.comp hc
    exact (hF.continuous_tangentMap (by simp)).comp hp
  rw [continuous_iff_continuousAt]
  intro t
  exact orientationFrame_continuousAt G.surfaceOrientation f t hf.continuousAt v
    (fun i => (hv i).continuousAt)

theorem incomingSignedSurfaceSeamOrientationSign_eq (theta : ℝ) (a b : SeamTime d) :
    nativeScalarOrientationSign (incomingSignedSurfaceSeamOrientationCoefficient d G (theta,a))=
      nativeScalarOrientationSign (incomingSignedSurfaceSeamOrientationCoefficient d G (theta,b)) := by
  letI : PreconnectedSpace (SeamTime d) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact scalarOrientationSign_eq_on_preconnected isPreconnected_univ
    (incomingSignedSurfaceSeamOrientationCoefficient_continuous d G theta).continuousOn
    (fun t _ => incomingSignedSurfaceSeamOrientationCoefficient_ne_zero d G (theta,t))
    (mem_univ a) (mem_univ b)

theorem incomingSignedSurfaceSeamOrientationCoefficient_negative_time_positive
    (theta : ℝ) (t : negativeSeamTimeOpen d) :
    0 < incomingSignedSurfaceSeamOrientationCoefficient d G (theta,negativeSeamToSeam d t) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let j : ℝ × negativeSeamTimeOpen d → ℝ × SeamTime d := Prod.map id (negativeSeamToSeam d)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_id.prodMap (negativeSeamToSeam_contMDiff d)
  have he : originalIncomingSurfaceAngleSeam d ∘ j=
      surfaceCore d ∘ originalNegativeIncomingSurfaceCollar d := funext (originalNegativeIncomingSurfaceCollar_seam d)
  have hd (v : ℝ × ℝ) :
      mfderiv SurfaceAngleTimeModel (𝓡 2) (surfaceCore d ∘ originalNegativeIncomingSurfaceCollar d)
        (theta,t) v =
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d)
        (theta,negativeSeamToSeam d t) v := by
    rw [← he,mfderiv_comp (theta,t)
      ((originalIncomingSurfaceAngleSeam_smooth d G _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))]
    have hdj : mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j (theta,t) v=v := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        ((negativeSeamToSeam_contMDiff d t).mdifferentiableAt (by simp)),mfderiv_id]
      change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (negativeSeamToSeam d) t v.2)=v
      rw [actualOpenTimeMap_mfderiv _ _ _ (negativeSeamToSeam_contMDiff d) (fun _ => rfl)]
      rfl
    change mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d)
      (theta,negativeSeamToSeam d t)
      (mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j (theta,t) v)=_
    rw [hdj]
  unfold incomingSignedSurfaceSeamOrientationCoefficient
  change 0 < G.surfaceOrientation.topForm
    (innerSurfaceSeam d (Circle.exp theta,negativeSeamToSeam d t)) _
  erw [originalNegativeIncomingSurfaceCollar_seam d (theta,t)]
  simp only [← hd]
  exact originalNegativeIncomingSurfaceCollar_original_orientation d G (theta,t)

theorem incomingSignedSurfaceSeamOrientationCoefficient_positive (theta : ℝ) (t : SeamTime d) :
    0 < incomingSignedSurfaceSeamOrientationCoefficient d G (theta,t) := by
  have hs := incomingSignedSurfaceSeamOrientationSign_eq d G theta t
    (negativeSeamToSeam d (actualNegativeSeamSeed d))
  have hp := incomingSignedSurfaceSeamOrientationCoefficient_negative_time_positive d G theta
    (actualNegativeSeamSeed d)
  by_contra h
  simp only [nativeScalarOrientationSign,if_neg h,if_pos hp] at hs
  norm_num at hs

def originalIncomingSurfaceAngleEnd (p : ℝ × PositiveTime) : Surface d :=
  innerOpenSurfaceEnd d (Circle.exp p.1,p.2)

theorem originalIncomingSurfaceAngleSeam_positive_time (p : ℝ × PositiveTime) :
    originalIncomingSurfaceAngleSeam d (p.1,actualPositiveTimeToSeam d p.2)=
      originalIncomingSurfaceAngleEnd d p := by
  have ht : ¬ (actualPositiveTimeToSeam d p.2).val ≤ 0 := not_le.mpr p.2.property
  simp only [originalIncomingSurfaceAngleSeam,innerSurfaceSeam,dite_eq_right ht]
  rfl

theorem originalIncomingSurfaceAngleEnd_orientation (p : ℝ × PositiveTime) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    0 < G.surfaceOrientation.topForm (originalIncomingSurfaceAngleEnd d p)
      (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleEnd d) p
        (incomingSignedSurfaceTimeAngularFrame i)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let j : ℝ × PositiveTime → ℝ × SeamTime d := Prod.map id (actualPositiveTimeToSeam d)
  have hj : ContMDiff SurfaceAngleTimeModel SurfaceAngleTimeModel ∞ j :=
    contMDiff_id.prodMap (actualPositiveTimeToSeam_contMDiff d)
  have he : originalIncomingSurfaceAngleSeam d ∘ j=originalIncomingSurfaceAngleEnd d :=
    funext (originalIncomingSurfaceAngleSeam_positive_time d)
  have hd (v : ℝ × ℝ) :
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleEnd d) p v=
      mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d) (j p) v := by
    rw [← he,mfderiv_comp p
      ((originalIncomingSurfaceAngleSeam_smooth d G _).mdifferentiableAt (by simp))
      ((hj p).mdifferentiableAt (by simp))]
    have hdj : mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v=v := by
      rw [mfderiv_prodMap mdifferentiableAt_id
        ((actualPositiveTimeToSeam_contMDiff d p.2).mdifferentiableAt (by simp)),mfderiv_id]
      change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (actualPositiveTimeToSeam d) p.2 v.2)=v
      rw [actualOpenTimeMap_mfderiv _ _ _ (actualPositiveTimeToSeam_contMDiff d) (fun _ => rfl)]
      rfl
    change mfderiv SurfaceAngleTimeModel (𝓡 2) (originalIncomingSurfaceAngleSeam d) (j p)
      (mfderiv SurfaceAngleTimeModel SurfaceAngleTimeModel j p v)=_
    rw [hdj]
  have hp := incomingSignedSurfaceSeamOrientationCoefficient_positive d G p.1 (j p).2
  unfold incomingSignedSurfaceSeamOrientationCoefficient at hp
  erw [originalIncomingSurfaceAngleSeam_positive_time d p] at hp
  simp only [hd]
  exact hp

#print axioms originalIncomingSurfaceAngleEnd_orientation

end KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingSurfaceSeam001
