import KnotHolonomy.ContractRevision20261110.SourceOriginalEndTubeFrame
import KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceSeamOrientation

/-! The same original end parameter has positive physical four-frame
and positive time/angular surface two-frame.  Its positive exponential
time contributes the literal factor z 1 to BOTH evaluations. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalEndTubeOrientations
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.Family.KnotTubeMap
open SourceOriginalAxisAmbientOrientation SourceOriginalEndTubeFrame
open SourceOriginalSurfaceCollarFrame SourceOriginalSurfaceSeamOrientation

variable {K : Representative} (d : ImmersedDisk K)

def originalOutgoingTubeParameter (z : Model 2) (hz : 0<z 1) :
    EndTubeVariables → Ambient d :=
  openEndMap (d := d) true ∘ originalEndTubeParameter (K := K) true z hz

variable (G : Geometry d)

theorem originalOutgoingTubeParameter_smooth (z : Model 2) (hz : 0<z 1) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 4) ∞ (originalOutgoingTubeParameter d z hz) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact (actualOpenEnd_isImmersion G true).contMDiff.comp
    (originalEndTubeParameter_contMDiff true z hz)

theorem originalOutgoingTubeParameter_fourFrame_positive (z : Model 2) (hz : 0<z 1) :
    letI := G.ambientCharts; letI := G.ambientManifold
    0 < G.ambientOrientation.topForm (originalOutgoingTubeParameter d z hz (z,0))
      (fun i => mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 4)
        (originalOutgoingTubeParameter d z hz) (z,0) (originalEndTimeAngularNormalFrame i)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let p : UnitS3 × PositiveTime := (K (Circle.exp (z 0)),⟨z 1,hz⟩)
  let J : Model 3 × ℝ →L[ℝ] Model 4 :=
    mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) true) p
  let f := originalKnotSphereFrame K (Circle.exp (z 0))
  have hp : originalEndTubeParameter (K := K) true z hz (z,0)=p := by
    simpa only [endKnot,Bool.true_eq,ite_true] using
      originalEndTubeParameter_zero (K := K) true z hz
  have hframe : (fun i => mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 4)
        (originalOutgoingTubeParameter d z hz) (z,0) (originalEndTimeAngularNormalFrame i))=
      Fin.cons (z 1 • J (0,1)) (fun i => J (f i,0)) := by
    have hD := mfderiv_comp (z,(0 : Model 2))
      (f := originalEndTubeParameter (K := K) true z hz)
      (g := openEndMap (d := d) true)
      (((actualOpenEnd_isImmersion G true).contMDiff
        (originalEndTubeParameter (K := K) true z hz (z,0))).mdifferentiableAt (by simp))
      ((originalEndTubeParameter_contMDiff (K := K) true z hz (z,0)).mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 4) (originalOutgoingTubeParameter d z hz) (z,0)=_ at hD
    rw [hp] at hD
    funext i
    rw [hD]
    change J (mfderiv 𝓘(ℝ,EndTubeVariables) ambientEndModel
      (originalEndTubeParameter (K := K) true z hz) (z,0)
      (originalEndTimeAngularNormalFrame i))=_
    rw [congrFun (originalEndTubeParameter_frame (K := K) z hz) i]
    fin_cases i
    · simpa [Fin.cons] using! map_smul J (z 1) ((0 : Model 3),1)
    all_goals rfl
  rw [hframe]
  have hpoint : originalOutgoingTubeParameter d z hz (z,0)=openEndMap (d := d) true p :=
    congrArg (openEndMap (d := d) true) hp
  rw [hpoint]
  let A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ :=
    G.ambientOrientation.topForm (openEndMap (d := d) true p)
  change 0 < A (Matrix.vecCons (z 1 • J (0,1)) (fun i => J (f i,0)))
  rw [A.vecCons_smul,smul_eq_mul]
  apply mul_pos hz
  have hpos := originalOutgoingAxis_ambient_frame_positive d G (Circle.exp (z 0)) ⟨z 1,hz⟩
  have hf : (fun i => mfderiv ambientEndModel (𝓡 4) (openEndMap (d := d) true) p
      (originalSphereTimeFrame (originalKnotSphereFrame K (Circle.exp (z 0))) i))=
      Matrix.vecCons (J (0,1)) (fun i => J (f i,0)) := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at hpos
  exact hpos

def originalEndAngleTime (z : Model 2) (hz : 0<z 1) (u : Model 2) : ℝ × PositiveTime :=
  (u 0,originalEndPositiveTime z hz (u,0))

theorem originalEndAngleTime_smooth (z : Model 2) (hz : 0<z 1) :
    ContMDiff 𝓘(ℝ,Model 2) SurfaceAngleTimeModel ∞ (originalEndAngleTime z hz) := by
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.prodMk
    ((originalEndPositiveTime_smooth z hz).comp
      (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).contMDiff)

theorem originalEndAngleTime_zero (z : Model 2) (hz : 0<z 1) :
    originalEndAngleTime z hz z=(z 0,(⟨z 1,hz⟩ : PositiveTime)) := by
  rw [originalEndAngleTime,originalEndPositiveTime_zero]

theorem originalEndAngleTime_derivative (z : Model 2) (hz : 0<z 1) (v : Model 2) :
    mfderiv 𝓘(ℝ,Model 2) SurfaceAngleTimeModel (originalEndAngleTime z hz) z v=
      (v 0,z 1*v 1) := by
  let T : Model 2 → PositiveTime := fun u => originalEndPositiveTime z hz (u,0)
  have hT : ContMDiff 𝓘(ℝ,Model 2) 𝓘(ℝ,ℝ) ∞ T :=
    (originalEndPositiveTime_smooth z hz).comp
      (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).contMDiff
  have hproj : ContMDiff 𝓘(ℝ,Model 2) 𝓘(ℝ,ℝ) ∞
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff
  have hinl : ContMDiff 𝓘(ℝ,Model 2) 𝓘(ℝ,EndTubeVariables) ∞
      (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)) :=
    (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).contMDiff
  change mfderiv 𝓘(ℝ,Model 2) SurfaceAngleTimeModel
    (fun u => ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u,T u)) z v=_
  rw [mfderiv_prodMk
    ((hproj z).mdifferentiableAt (by simp))
    ((hT z).mdifferentiableAt (by simp))]
  apply Prod.ext
  · rw [mfderiv_eq_fderiv,(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]
    rfl
  · change mfderiv 𝓘(ℝ,Model 2) 𝓘(ℝ,ℝ)
      (originalEndPositiveTime z hz ∘ ContinuousLinearMap.inl ℝ (Model 2) (Model 2)) z v=_
    rw [mfderiv_comp z
      ((originalEndPositiveTime_smooth z hz _).mdifferentiableAt (by simp))
      ((hinl z).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,(ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).hasFDerivAt.fderiv]
    exact originalEndPositiveTime_derivative z hz (v,0)

def originalOutgoingSurfaceParameter (z : Model 2) (hz : 0<z 1) : Model 2 → Surface d :=
  originalOutgoingSurfaceAngleEnd d ∘ originalEndAngleTime z hz

theorem originalOutgoingSurfaceAngleEnd_smooth :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff SurfaceAngleTimeModel (𝓡 2) ∞ (originalOutgoingSurfaceAngleEnd d) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact G.outerOpenSurfaceEnd_immersion.contMDiff.comp
    ((contMDiff_circleExp.comp contMDiff_fst).prodMk contMDiff_snd)

theorem originalOutgoingSurfaceParameter_smooth (z : Model 2) (hz : 0<z 1) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ContMDiff 𝓘(ℝ,Model 2) (𝓡 2) ∞ (originalOutgoingSurfaceParameter d z hz) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  exact (originalOutgoingSurfaceAngleEnd_smooth d G).comp
    (originalEndAngleTime_smooth z hz)

theorem originalOutgoingSurfaceParameter_ambient (z : Model 2) (hz : 0<z 1) (u : Model 2) :
    surfaceMap d (originalOutgoingSurfaceParameter d z hz u)=
      originalOutgoingTubeParameter d z hz (u,0) := by
  change surfaceMap d (actualOpenSurfaceEnd d true
      (Circle.exp (u 0),originalEndPositiveTime z hz (u,0)))=
    openEndMap (d := d) true
      (tubeMap K (Circle.exp (u 0),0),originalEndPositiveTime z hz (u,0))
  rw [actualOpenSurfaceEnd_ambient,tubeMap_zero]
  rfl

theorem originalOutgoingSurfaceParameter_zero (z : Model 2) (hz : 0<z 1) :
    originalOutgoingSurfaceParameter d z hz z=surfaceEndPoint (d := d) true z := by
  rw [originalOutgoingSurfaceParameter,Function.comp_apply,originalEndAngleTime_zero]
  simp only [originalOutgoingSurfaceAngleEnd,surfaceEndPoint,ite_true,
    outerOpenSurfaceEnd,positiveTimeToEndTime,max_eq_left hz.le]

theorem originalOutgoingTubeParameter_zero (z : Model 2) (hz : 0<z 1) :
    originalOutgoingTubeParameter d z hz (z,0)=originalEndTube (d := d) true z 0 := by
  rw [← originalOutgoingSurfaceParameter_ambient,originalOutgoingSurfaceParameter_zero]
  simp only [surfaceEndPoint,originalEndTube,ite_true,tubeMap_zero,surfaceMap_outerEnd]

theorem originalOutgoingSurfaceParameter_twoFrame_positive (z : Model 2) (hz : 0<z 1) :
    letI := G.surfaceCharts; letI := G.surfaceManifold
    0 < G.surfaceOrientation.topForm (originalOutgoingSurfaceParameter d z hz z)
      (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (originalOutgoingSurfaceParameter d z hz) z
        (![EuclideanSpace.basisFun (Fin 2) ℝ 1,EuclideanSpace.basisFun (Fin 2) ℝ 0] i)) := by
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let p : ℝ × PositiveTime := (z 0,⟨z 1,hz⟩)
  let J : ℝ × ℝ →L[ℝ] Model 2 :=
    mfderiv SurfaceAngleTimeModel (𝓡 2) (originalOutgoingSurfaceAngleEnd d) p
  have hd : mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (originalOutgoingSurfaceParameter d z hz) z=
      J.comp (mfderiv 𝓘(ℝ,Model 2) SurfaceAngleTimeModel (originalEndAngleTime z hz) z) := by
    change mfderiv 𝓘(ℝ,Model 2) (𝓡 2)
      (originalOutgoingSurfaceAngleEnd d ∘ originalEndAngleTime z hz) z=_
    rw [mfderiv_comp z
      ((originalOutgoingSurfaceAngleEnd_smooth d G _).mdifferentiableAt (by simp))
      ((originalEndAngleTime_smooth z hz z).mdifferentiableAt (by simp)),originalEndAngleTime_zero]
  have hframe : (fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (originalOutgoingSurfaceParameter d z hz) z
      (![EuclideanSpace.basisFun (Fin 2) ℝ 1,EuclideanSpace.basisFun (Fin 2) ℝ 0] i))=
      ![z 1 • J (0,1),J (1,0)] := by
    funext i
    rw [hd]
    change J (mfderiv 𝓘(ℝ,Model 2) SurfaceAngleTimeModel (originalEndAngleTime z hz) z _)=_
    rw [originalEndAngleTime_derivative]
    fin_cases i
    · simpa [EuclideanSpace.basisFun_apply] using! map_smul J (z 1) ((0 : ℝ),1)
    · simp [EuclideanSpace.basisFun_apply]
  rw [hframe]
  have hpoint : originalOutgoingSurfaceParameter d z hz z=originalOutgoingSurfaceAngleEnd d p :=
    congrArg (originalOutgoingSurfaceAngleEnd d) (originalEndAngleTime_zero z hz)
  rw [hpoint]
  let A : Model 2 [⋀^Fin 2]→L[ℝ] ℝ :=
    G.surfaceOrientation.topForm (originalOutgoingSurfaceAngleEnd d p)
  change 0 < A ![z 1 • J (0,1),J (1,0)]
  rw [A.vecCons_smul,smul_eq_mul]
  apply mul_pos hz
  have hpos := originalOutgoingSurfaceAngleEnd_orientation d G p
  have hf : (fun i => mfderiv SurfaceAngleTimeModel (𝓡 2)
      (originalOutgoingSurfaceAngleEnd d) p (originalSurfaceTimeAngularFrame i))=
      ![J (0,1),J (1,0)] := by
    funext i
    fin_cases i <;> rfl
  rw [hf] at hpos
  exact hpos

end KnotHolonomy.ContractRevision20261110.SourceOriginalEndTubeOrientations
