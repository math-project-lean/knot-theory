import KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation

/-! Original incoming side=false axis orientation. The actual increasing-time
frame has negative ambient volume. The displayed evaluation frame reverses
only its first vector, so the actual original normal frame remains unchanged.
The sign is computed on the literal negative collar, including the axis, then
propagated along the same original seam. No new orientation is selected. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingAxisOrientation001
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
open SourceOriginalAxisAmbientOrientation
local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4=3+1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

def incomingSignedSphereTimeFrame (v : Fin 3 → Model 3) : Fin 4 → Model 3 × ℝ :=
  Fin.cons (0,-1) (fun i => (v i,0))

variable {K : Representative} (d : ImmersedDisk K)

theorem incomingSignedSphereTimeFrame_negative_reference_positive
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : negativeSeamTimeOpen d) :
    0 < globalReferenceFourVolume d (actualNegativeCoreCollar d false (theta,t))
      (fun i => mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d false) (theta,t)
        (incomingSignedSphereTimeFrame v i)) := by
  rw [actualNegativeCoreCollar_reference_pullback]
  let J := fderiv ℝ (punctureGeometry d).chart
    (((punctureGeometry d).radius-t.val) • (theta : KnotHolonomy.Dots.SharedGeometry.E4))
  have hf : (fun i => mvfderiv ambientEndModel
      (globalBlowdown d ∘ actualNegativeCoreCollar d false) (theta,t)
        (incomingSignedSphereTimeFrame v i)) =
      J ∘ Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
        (fun i => ((punctureGeometry d).radius-t.val) • sphereAmbientTangent theta (v i)) := by
    funext i
    rw [actualNegativeInner_blowdown_mvfderiv]
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [incomingSignedSphereTimeFrame, J]
  rw [hf, physicalFourVolume_map]
  have hh := physicalFourVolume_radial_spatial_smul (theta : KnotHolonomy.Dots.SharedGeometry.E4)
    (fun i => sphereAmbientTangent theta (v i)) 1 ((punctureGeometry d).radius-t.val)
  simp only [one_smul,one_mul] at hh
  rw [hh]
  exact mul_pos ((punctureGeometry d).positive _ (actualNegativeInner_radial_mem_chart d theta t))
    (mul_pos (pow_pos (actualNegativeInner_radius_pos d t) 3) hvolume)

include d in
theorem incomingSignedSphereTimeFrame_independent
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) :
    LinearIndependent ℝ (incomingSignedSphereTimeFrame v) := by
  let t := actualNegativeSeamSeed d
  let q := actualNegativeCoreCollar d false (theta,t)
  let J := mfderiv ambientEndModel (𝓡∂ 4) (actualNegativeCoreCollar d false) (theta,t)
  let A := (globalReferenceFourVolume d q).compContinuousLinearMap J
  have hp : 0 < A (incomingSignedSphereTimeFrame v) :=
    incomingSignedSphereTimeFrame_negative_reference_positive d theta v hvolume t
  by_contra h
  exact hp.ne' (A.toAlternatingMap.map_linearDependent _ h)

def incomingSignedSphereTimeBasis (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) : Module.Basis (Fin 4) ℝ (Model 3 × ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank (incomingSignedSphereTimeFrame_independent d theta v hvolume)
    (by simp [Model])

theorem incomingSignedSphereTimeBasis_apply (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) :
    (incomingSignedSphereTimeBasis d theta v hvolume : Fin 4 → Model 3 × ℝ)=incomingSignedSphereTimeFrame v := by
  simp only [incomingSignedSphereTimeBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

variable (G : Geometry d)

def incomingSignedAmbientSeamFrameCoefficient (theta : UnitS3) (v : Fin 3 → Model 3) (t : SeamTime d) : ℝ :=
  actualSeamOrientation G false (theta,t) (incomingSignedSphereTimeFrame v)

theorem incomingSignedAmbientSeamFrameCoefficient_ne_zero
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : SeamTime d) :
    incomingSignedAmbientSeamFrameCoefficient d G theta v t ≠ 0 := by
  have h := nativeTopForm_basis_ne_zero (incomingSignedSphereTimeBasis d theta v hvolume)
    (actualSeamOrientation G false (theta,t)) (actualSeamOrientation_ne_zero G false (theta,t))
  rw [incomingSignedSphereTimeBasis_apply] at h
  exact h

theorem incomingSignedAmbientSeamFrameCoefficient_continuous
    (theta : UnitS3) (v : Fin 3 → Model 3) :
    Continuous (incomingSignedAmbientSeamFrameCoefficient d G theta v) := by
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  let f := fun t : SeamTime d => actualSeamMap (d := d) false (theta,t)
  let w := fun (t : SeamTime d) (i : Fin 4) =>
    mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false) (theta,t)
      (incomingSignedSphereTimeFrame v i)
  have hf : Continuous f :=
    (actualSeamMap_contMDiff G false).continuous.comp (continuous_const.prodMk continuous_id)
  have hw (i : Fin 4) : Continuous
      (fun t : SeamTime d => (⟨f t,w t i⟩ : TangentBundle (𝓡 4) (Ambient d))) :=
    ((actualSeamMap_contMDiff G false).continuous_tangentMap (by simp)).comp
      (actualSphereOpenTime_constant_tangent_continuous (seamTimeOpen d) theta
        (incomingSignedSphereTimeFrame v i))
  rw [continuous_iff_continuousAt]
  intro t
  exact orientationFrame_continuousAt G.ambientOrientation f t hf.continuousAt w
    (fun i => (hw i).continuousAt)

theorem incomingSignedAmbientSeamFrameCoefficient_negative_positive
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : negativeSeamTimeOpen d) :
    0 < incomingSignedAmbientSeamFrameCoefficient d G theta v (negativeSeamToSeam d t) := by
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
  change 0 < G.ambientOrientation.topForm
    (actualSeamMap (d := d) false (theta,negativeSeamToSeam d t))
    (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false)
      (theta,negativeSeamToSeam d t) (incomingSignedSphereTimeFrame v i))
  have hv : (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false)
      (theta,negativeSeamToSeam d t) (incomingSignedSphereTimeFrame v i))=
      (fun i => mfderiv ambientEndModel (𝓡 4) (ambientCore d ∘ actualNegativeCoreCollar d false)
        (theta,t) (incomingSignedSphereTimeFrame v i)) := funext (fun i => (hd _).symm)
  rw [hv]
  erw [actualNegativeCoreCollar_seam d false (theta,t)]
  rw [mfderiv_comp (theta,t) ((G.ambientCore_smooth _).mdifferentiableAt (by simp))
    ((actualNegativeCoreCollar_contMDiff d false _).mdifferentiableAt (by simp))]
  exact G.ambientOrientation_core _ _ (originalPositiveAmbientFrame_of_reference d _ _
    (incomingSignedSphereTimeFrame_negative_reference_positive d theta v hvolume t))

theorem incomingSignedAmbientSeamFrameCoefficient_positive
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : SeamTime d) :
    0 < incomingSignedAmbientSeamFrameCoefficient d G theta v t := by
  letI : PreconnectedSpace (SeamTime d) := Subtype.preconnectedSpace isPreconnected_Ioi
  have hs := scalarOrientationSign_eq_on_preconnected isPreconnected_univ
    (incomingSignedAmbientSeamFrameCoefficient_continuous d G theta v).continuousOn
    (fun t _ => incomingSignedAmbientSeamFrameCoefficient_ne_zero d G theta v hvolume t)
    (mem_univ t) (mem_univ (negativeSeamToSeam d (actualNegativeSeamSeed d)))
  have hp := incomingSignedAmbientSeamFrameCoefficient_negative_positive d G theta v hvolume
    (actualNegativeSeamSeed d)
  by_contra h
  simp only [nativeScalarOrientationSign,if_neg h,if_pos hp] at hs
  norm_num at hs

theorem originalIncomingAmbient_signed_frame_positive
    (theta : UnitS3) (v : Fin 3 → Model 3)
    (hvolume : 0 < physicalFourVolume (Fin.cons (theta : KnotHolonomy.Dots.SharedGeometry.E4)
      (fun i => sphereAmbientTangent theta (v i)))) (t : PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    0 < G.ambientOrientation.topForm (ASDGeometry.openEndMap (d := d) false (theta,t))
      (fun i => mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) false)
        (theta,t) (incomingSignedSphereTimeFrame v i)) := by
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
  have hp := incomingSignedAmbientSeamFrameCoefficient_positive d G theta v hvolume (j (theta,t)).2
  change 0 < G.ambientOrientation.topForm (actualSeamMap (d := d) false (j (theta,t)))
    (fun i => mfderiv ambientEndModel (𝓡 4) (actualSeamMap (d := d) false) (j (theta,t))
      (incomingSignedSphereTimeFrame v i)) at hp
  erw [actualSeamMap_positive d false (theta,t)] at hp
  simp only [hd]
  exact hp

theorem originalIncomingAxis_signed_frame_positive (s : Circle) (t : PositiveTime) :
    letI := G.ambientCharts; letI := G.ambientManifold
    0 < G.ambientOrientation.topForm (ASDGeometry.openEndMap (d := d) false (unknotRepresentative s,t))
      (fun i => mfderiv ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) false)
        (unknotRepresentative s,t) (incomingSignedSphereTimeFrame (originalKnotSphereFrame unknotRepresentative s) i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact originalIncomingAmbient_signed_frame_positive d G (unknotRepresentative s) (originalKnotSphereFrame unknotRepresentative s)
    (originalKnotSphereFrame_volume_positive unknotRepresentative s) t

#print axioms incomingSignedSphereTimeFrame_negative_reference_positive
#print axioms originalIncomingAxis_signed_frame_positive

end KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingAxisOrientation001
