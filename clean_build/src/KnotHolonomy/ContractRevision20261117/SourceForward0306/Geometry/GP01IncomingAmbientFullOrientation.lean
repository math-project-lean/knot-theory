import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPositive
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ActualEndOrientationPropagation
open KnotHolonomy.ContractRevision20261027.NativeActualSignedSheetCoreOrientation
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualCollarFrameVolume
open KnotHolonomy.ContractRevision20261029.ActualAmbientC2CoreOrientation
open KnotHolonomy.ContractRevision20261029.ActualOrientationFrameContinuity
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationConstancy
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalOrientation
local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4=3+1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩


local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
variable {K : Representative} (d : ImmersedDisk K)

theorem originalIncomingSphereTimeFrame_negative_reference_negative
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : V4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : negativeSeamTimeOpen d) :
    globalReferenceFourVolume d (actualNegativeCoreCollar d false (theta,t))
      (fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d false) (theta,t)
        (originalSphereTimeFrame v i)) < 0 := by
  rw [actualNegativeCoreCollar_reference_pullback]
  let r := (punctureGeometry d).radius - t.val
  let L := fderiv ℝ (punctureGeometry d).chart (r • (theta : V4))
  have hf : (fun i => mvfderiv ambientEndModel
      (globalBlowdown d ∘ actualNegativeCoreCollar d false) (theta,t)
        (originalSphereTimeFrame v i)) =
      L ∘ Fin.cons (-(theta : V4)) (fun i => r • sphereAmbientTangent theta (v i)) := by
    funext i
    rw [actualNegativeInner_blowdown_mvfderiv]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [originalSphereTimeFrame,r,L,Function.comp_apply]
  rw [hf,physicalFourVolume_map]
  have hvol := physicalFourVolume_radial_spatial_smul (theta : V4)
    (fun i => sphereAmbientTangent theta (v i)) (-1) r
  simp only [neg_one_smul] at hvol
  rw [hvol]
  have hL : 0 < L.toLinearMap.det :=
    (punctureGeometry d).positive _ (actualNegativeInner_radial_mem_chart d theta t)
  have hr : 0 < r := actualNegativeInner_radius_pos d t
  exact mul_neg_of_pos_of_neg hL (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (pow_pos hr 3)) hvolume)
variable (G : Geometry d)

def originalIncomingAmbientSeamFrameCoefficient (theta : UnitS3) (v : Fin 3 → Model 3) (t : SeamTime d) : ℝ :=
  actualSeamOrientation G false (theta,t) (originalSphereTimeFrame v)

theorem originalIncomingAmbientSeamFrameCoefficient_ne_zero
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : SeamTime d) :
    originalIncomingAmbientSeamFrameCoefficient d G theta v t ≠ 0 := by
  have h := nativeTopForm_basis_ne_zero (originalSphereTimeBasis d theta v hvolume)
    (actualSeamOrientation G false (theta,t)) (actualSeamOrientation_ne_zero G false (theta,t))
  rw [originalSphereTimeBasis_apply] at h
  exact h

theorem originalIncomingAmbientSeamFrameCoefficient_continuous
    (theta : UnitS3) (v : Fin 3 → Model 3) :
    Continuous (originalIncomingAmbientSeamFrameCoefficient d G theta v) := by
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  let f := fun t : SeamTime d => actualSeamMap (d := d) false (theta,t)
  let w := fun (t : SeamTime d) (i : Fin 4) =>
    mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false) (theta,t)
      (originalSphereTimeFrame v i)
  have hf : Continuous f :=
    (actualSeamMap_contMDiff G false).continuous.comp (continuous_const.prodMk continuous_id)
  have hw (i : Fin 4) : Continuous
      (fun t : SeamTime d => (⟨f t,w t i⟩ : TangentBundle (𝓡 4) (Ambient d))) :=
    ((actualSeamMap_contMDiff G false).continuous_tangentMap (by simp)).comp
      (actualSphereOpenTime_constant_tangent_continuous (seamTimeOpen d) theta
        (originalSphereTimeFrame v i))
  rw [continuous_iff_continuousAt]
  intro t
  exact orientationFrame_continuousAt G.ambientOrientation f t hf.continuousAt w
    (fun i => (hw i).continuousAt)

theorem originalIncomingAmbientSeamFrameCoefficient_negative_negative
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : negativeSeamTimeOpen d) :
    originalIncomingAmbientSeamFrameCoefficient d G theta v (negativeSeamToSeam d t) < 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let j := Prod.map (id : UnitS3 → UnitS3) (negativeSeamToSeam d)
  have hj : ContMDiff ambientEndModel ambientEndModel ∞ j :=
    contMDiff_id.prodMap (negativeSeamToSeam_contMDiff d)
  have he : actualSeamMap (d := d) false ∘ j=ambientCore d ∘ actualNegativeCoreCollar d false :=
    funext (actualNegativeCoreCollar_seam d false)
  have hd (u : Model 3 × ℝ) :
      mfderiv ambientEndModel (𝓡 4) (ambientCore d ∘ actualNegativeCoreCollar d false) (theta,t) u=
      mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false)
        (theta,negativeSeamToSeam d t) u := by
    rw [← he,mfderiv_comp (theta,t)
      ((actualSeamMap_contMDiff G false _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))]
    change mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false) _
      (mfderiv ambientEndModel ambientEndModel j (theta,t) u)=_
    rw [actualSphereOpenTimeMap_mfderiv _ _ _ (negativeSeamToSeam_contMDiff d) (fun _ => rfl)]
    rfl
  change G.ambientOrientation.topForm
    (actualSeamMap (d := d) false (theta,negativeSeamToSeam d t))
    (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false)
      (theta,negativeSeamToSeam d t) (originalSphereTimeFrame v i)) < 0
  have hv : (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false)
      (theta,negativeSeamToSeam d t) (originalSphereTimeFrame v i))=
      (fun i => mfderiv ambientEndModel (𝓡 4) (ambientCore d ∘ actualNegativeCoreCollar d false)
        (theta,t) (originalSphereTimeFrame v i)) := funext (fun i => (hd _).symm)
  rw [hv]
  erw [actualNegativeCoreCollar_seam d false (theta,t)]
  rw [mfderiv_comp (theta,t) ((G.ambientCore_smooth _).mdifferentiableAt (by simp))
    ((actualNegativeCoreCollar_contMDiff d false _).mdifferentiableAt (by simp))]
  let q := actualNegativeCoreCollar d false (theta,t)
  let w := fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d false)
    (theta,t) (originalSphereTimeFrame v i)
  let A := (G.ambientOrientation.topForm (ambientCore d q)).compContinuousLinearMap
    (mfderiv (𝓡∂ 4) (𝓡 4) (ambientCore d) q)
  have hA : ∀ w' : Fin 4 → TangentSpace (𝓡∂ 4) q,
      0 < globalReferenceFourVolume d q w' → 0 < A w' := by
    intro w' hw
    exact G.ambientOrientation_core q w' (originalPositiveAmbientFrame_of_reference d q w' hw)
  have hn : globalReferenceFourVolume d q w < 0 :=
    originalIncomingSphereTimeFrame_negative_reference_negative d theta v hvolume t
  have hp := fourForm_ratio_pos_of_positive A (globalReferenceFourVolume d q) hA w hn.ne
  rcases div_pos_iff.mp hp with h | h
  · linarith [h.2]
  · exact h.1

theorem originalIncomingAmbientSeamFrameCoefficient_negative
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : SeamTime d) :
    originalIncomingAmbientSeamFrameCoefficient d G theta v t < 0 := by
  letI : PreconnectedSpace (SeamTime d) := Subtype.preconnectedSpace isPreconnected_Ioi
  have hs := scalarOrientationSign_eq_on_preconnected isPreconnected_univ
    (originalIncomingAmbientSeamFrameCoefficient_continuous d G theta v).continuousOn
    (fun t _ => originalIncomingAmbientSeamFrameCoefficient_ne_zero d G theta v hvolume t)
    (mem_univ t) (mem_univ (negativeSeamToSeam d (actualNegativeSeamSeed d)))
  have hp := originalIncomingAmbientSeamFrameCoefficient_negative_negative d G theta v hvolume
    (actualNegativeSeamSeed d)
  by_contra h
  have hne := originalIncomingAmbientSeamFrameCoefficient_ne_zero d G theta v hvolume t
  have hpos : 0 < originalIncomingAmbientSeamFrameCoefficient d G theta v t :=
    lt_of_le_of_ne (le_of_not_gt h) hne.symm
  simp only [nativeScalarOrientationSign,if_pos hpos,if_neg (not_lt_of_gt hp)] at hs
  norm_num at hs

theorem originalIncomingAmbient_frame_negative
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    G.ambientOrientation.topForm (ASDGeometry.openEndMap (d := d) false (theta,t))
      (fun i => mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) false)
        (theta,t) (originalSphereTimeFrame v i)) < 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let j := Prod.map (id : UnitS3 → UnitS3) (actualPositiveTimeToSeam d)
  have hj : ContMDiff ambientEndModel ambientEndModel ∞ j :=
    contMDiff_id.prodMap (actualPositiveTimeToSeam_contMDiff d)
  have he : actualSeamMap (d := d) false ∘ j=ASDGeometry.openEndMap (d := d) false :=
    funext (actualSeamMap_positive d false)
  have hd (u : Model 3 × ℝ) :
      mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) false) (theta,t) u=
      mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false)
        (theta,actualPositiveTimeToSeam d t) u := by
    rw [← he,mfderiv_comp (theta,t)
      ((actualSeamMap_contMDiff G false _).mdifferentiableAt (by simp))
      ((hj _).mdifferentiableAt (by simp))]
    change mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false) _
      (mfderiv ambientEndModel ambientEndModel j (theta,t) u)=_
    rw [actualSphereOpenTimeMap_mfderiv _ _ _ (actualPositiveTimeToSeam_contMDiff d) (fun _ => rfl)]
    rfl
  have hp := originalIncomingAmbientSeamFrameCoefficient_negative d G theta v hvolume (j (theta,t)).2
  change G.ambientOrientation.topForm (actualSeamMap (d := d) false (j (theta,t)))
    (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false) (j (theta,t))
      (originalSphereTimeFrame v i)) < 0 at hp
  erw [actualSeamMap_positive d false (theta,t)] at hp
  simp only [hd]
  exact hp

#print axioms originalIncomingSphereTimeFrame_negative_reference_negative
#print axioms originalIncomingAmbient_frame_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
