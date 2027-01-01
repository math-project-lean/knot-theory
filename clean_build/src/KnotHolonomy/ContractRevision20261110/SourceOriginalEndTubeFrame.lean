import KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
import KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock

/-! Literal differential of the original end tube.  The time factor is
the original positive time z 1, and the angular direction is the actual
derivative of Circle.exp.  No new frame, sign, or normal-plane datum is
supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalEndTubeFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open SourceOriginalAxisAmbientOrientation

theorem originalCircleExp_angularDirection (theta : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp theta 1 =
      DiagramReparametrization.angularDirection (Circle.exp theta) := by
  have hc : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have ha : HasFDerivAt (fun s : ℝ => theta+s) (ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa only [id_eq] using! (hasFDerivAt_id (0 : ℝ)).const_add theta
  have he : DiagramReparametrization.angularCurve (Circle.exp theta)=
      Circle.exp ∘ (fun s : ℝ => theta+s) := by
    funext s
    exact (Circle.exp_add theta s).symm
  have hleft : DiagramReparametrization.angularDirection (Circle.exp theta)=
      mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (Circle.exp ∘ (fun s : ℝ => theta+s)) 0 1 := by
    exact congrArg (fun f : ℝ → Circle => mfderiv 𝓘(ℝ,ℝ) (𝓡 1) f 0 1) he
  have hd := mfderiv_comp (0 : ℝ) ((hc _).mdifferentiableAt (by simp))
    ha.differentiableAt.mdifferentiableAt
  have hstep : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => theta+s) 0 1=1 := by
    rw [mfderiv_eq_fderiv,ha.fderiv]
    rfl
  have hright : mfderiv 𝓘(ℝ,ℝ) (𝓡 1)
      (Circle.exp ∘ (fun s : ℝ => theta+s)) 0 1=
      mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp theta 1 := by
    calc
      _ = mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp (theta+0)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => theta+s) 0 1) :=
        congrArg (fun L : ℝ →L[ℝ] Model 1 => L 1) hd
      _ = mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp (theta+0) 1 :=
        congrArg (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp (theta+0)) hstep
      _ = _ := by
        let f : ℝ → Model 1 := fun t => mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp t 1
        change f (theta+0)=f theta
        exact congrArg f (add_zero theta)
  exact (hleft.trans hright).symm

def originalEndPhaseProjection : EndTubeVariables →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (Model 2) (Model 2))

def originalEndTimeProjection : EndTubeVariables →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
    (ContinuousLinearMap.fst ℝ (Model 2) (Model 2))

def originalEndPositiveTime (z : Model 2) (hz : 0<z 1)
    (w : EndTubeVariables) : PositiveTime :=
  actualPositiveExponentialTime ⟨z 1,hz⟩ (w.1 1-z 1)

theorem originalEndPositiveTime_smooth (z : Model 2) (hz : 0<z 1) :
    ContMDiff 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) ∞ (originalEndPositiveTime z hz) := by
  exact (actualPositiveExponentialTime_contMDiff ⟨z 1,hz⟩).comp
    (originalEndTimeProjection.contDiff.sub contDiff_const).contMDiff

theorem originalEndPositiveTime_zero (z : Model 2) (hz : 0<z 1) :
    originalEndPositiveTime z hz (z,0)=⟨z 1,hz⟩ := by
  simp only [originalEndPositiveTime,sub_self,actualPositiveExponentialTime_zero]

theorem originalEndPositiveTime_derivative (z : Model 2) (hz : 0<z 1)
    (v : EndTubeVariables) :
    mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) (originalEndPositiveTime z hz) (z,0) v=
      z 1 * v.1 1 := by
  let T := originalEndPositiveTime z hz
  let l := originalEndTimeProjection
  have hd : HasFDerivAt (fun w : EndTubeVariables => (T w).val)
      ((z 1) • l) (z,0) := by
    change HasFDerivAt (fun w : EndTubeVariables => z 1*Real.exp (l w-z 1))
      ((z 1) • l) (z,0)
    have h : HasFDerivAt (fun w : EndTubeVariables => z 1*Real.exp (l w-z 1))
        ((z 1) • (Real.exp (l (z,0)-z 1) • l)) (z,0) :=
      ((l.hasFDerivAt.sub_const (z 1)).exp).const_mul (z 1)
    simpa only [show l (z,0)-z 1=0 from sub_self _,Real.exp_zero,one_smul] using h
  have hchain := mfderiv_comp (z,(0 : Model 2))
    (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := positiveTimeOpen) (n := ∞))
      (T (z,0))).mdifferentiableAt (by simp))
    ((originalEndPositiveTime_smooth z hz (z,0)).mdifferentiableAt (by simp))
  have h := congrArg (fun L => L v) hchain
  change mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ)
      (fun w => (T w).val) (z,0) v=
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : PositiveTime → ℝ) (T (z,0))
      (mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) T (z,0) v) at h
  rw [actualOpenTime_mfderiv_val,mfderiv_eq_fderiv,hd.fderiv] at h
  exact h.symm

def originalEndAngleNormal (w : EndTubeVariables) : Source :=
  (Circle.exp (w.1 0),w.2)

theorem originalEndAngleNormal_smooth :
    ContMDiff 𝓘(ℝ,EndTubeVariables) sourceModel ∞ originalEndAngleNormal := by
  exact (contMDiff_circleExp.comp originalEndPhaseProjection.contMDiff).prodMk
    (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).contMDiff

theorem originalEndAngleNormal_derivative (z : Model 2) (v : EndTubeVariables) :
    mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel originalEndAngleNormal (z,0) v=
      (v.1 0 • DiagramReparametrization.angularDirection (Circle.exp (z 0)),v.2) := by
  have hc : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have hphase : ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 1) ∞
      (fun w : EndTubeVariables => Circle.exp (w.1 0)) :=
    hc.comp originalEndPhaseProjection.contMDiff
  have hn : ContMDiff 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 2) ∞
      (fun w : EndTubeVariables => w.2) :=
    (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).contMDiff
  have hl : ContMDiff 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,ℝ) ∞ originalEndPhaseProjection :=
    originalEndPhaseProjection.contMDiff
  change mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel
    (fun w : EndTubeVariables => (Circle.exp (w.1 0),w.2)) (z,0) v=_
  rw [mfderiv_prodMk
    ((hphase (z,0)).mdifferentiableAt (by simp)) ((hn (z,0)).mdifferentiableAt (by simp))]
  apply Prod.ext
  · change mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 1)
      (Circle.exp ∘ originalEndPhaseProjection) (z,0) v=_
    rw [mfderiv_comp (z,(0 : Model 2)) ((hc _).mdifferentiableAt (by simp))
      ((hl _).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
      originalEndPhaseProjection.hasFDerivAt.fderiv]
    change mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp (z 0) (v.1 0)=_
    rw [← originalCircleExp_angularDirection]
    simpa only [smul_eq_mul,mul_one] using!
      map_smul (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) Circle.exp (z 0)) (v.1 0) (1 : ℝ)
  · change mfderiv 𝓘(ℝ,EndTubeVariables) 𝓘(ℝ,Model 2)
      (ContinuousLinearMap.snd ℝ (Model 2) (Model 2)) (z,0) v=v.2
    rw [mfderiv_eq_fderiv,(ContinuousLinearMap.snd ℝ (Model 2) (Model 2)).hasFDerivAt.fderiv]
    rfl

theorem originalEndTubeParameter_derivative {K : Representative}
    (side : Bool) (z : Model 2) (hz : 0<z 1) (v : EndTubeVariables) :
    mfderiv 𝓘(ℝ,EndTubeVariables) ambientEndModel
      (originalEndTubeParameter (K := K) side z hz) (z,0) v=
      (mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side))
        (Circle.exp (z 0),0)
        (v.1 0 • DiagramReparametrization.angularDirection (Circle.exp (z 0)),v.2),
       z 1 * v.1 1) := by
  let X := tubeMap (endKnot (K := K) side) ∘ originalEndAngleNormal
  let T := originalEndPositiveTime z hz
  have hX : ContMDiff 𝓘(ℝ,EndTubeVariables) (𝓡 3) ∞ X :=
    (tubeMap_contMDiff (endKnot (K := K) side)).comp originalEndAngleNormal_smooth
  change mfderiv 𝓘(ℝ,EndTubeVariables) ambientEndModel
    (fun w => (X w,T w)) (z,0) v=_
  rw [mfderiv_prodMk ((hX (z,0)).mdifferentiableAt (by simp))
    ((originalEndPositiveTime_smooth z hz (z,0)).mdifferentiableAt (by simp))]
  apply Prod.ext
  · rw [mfderiv_comp (z,(0 : Model 2))
      ((tubeMap_contMDiff (endKnot (K := K) side) _).mdifferentiableAt (by simp))
      ((originalEndAngleNormal_smooth (z,0)).mdifferentiableAt (by simp))]
    change mfderiv sourceModel (𝓡 3) (tubeMap (endKnot (K := K) side)) _
      (mfderiv 𝓘(ℝ,EndTubeVariables) sourceModel originalEndAngleNormal (z,0) v)=_
    rw [originalEndAngleNormal_derivative]
    rfl
  · exact originalEndPositiveTime_derivative z hz v

theorem originalEndTubeParameter_zero {K : Representative}
    (side : Bool) (z : Model 2) (hz : 0<z 1) :
    originalEndTubeParameter (K := K) side z hz (z,0)=
      (endKnot (K := K) side (Circle.exp (z 0)),(⟨z 1,hz⟩ : PositiveTime)) := by
  simp only [originalEndTubeParameter,tubeMap_zero,sub_self,
    actualPositiveExponentialTime_zero]

def originalEndTimeAngularNormalFrame : Fin 4 → EndTubeVariables :=
  ![(EuclideanSpace.basisFun (Fin 2) ℝ 1,0),
    (EuclideanSpace.basisFun (Fin 2) ℝ 0,0),
    (0,EuclideanSpace.basisFun (Fin 2) ℝ 0),
    (0,EuclideanSpace.basisFun (Fin 2) ℝ 1)]

theorem originalEndTubeParameter_frame {K : Representative}
    (z : Model 2) (hz : 0<z 1) :
    (fun i => mfderiv 𝓘(ℝ,EndTubeVariables) ambientEndModel
      (originalEndTubeParameter (K := K) true z hz) (z,0)
      (originalEndTimeAngularNormalFrame i))=
      Fin.cons (z 1 • (0,1))
        (fun i => (originalKnotSphereFrame K (Circle.exp (z 0)) i,0)) := by
  let J : (Model 1 × Model 2) →L[ℝ] Model 3 :=
    mfderiv sourceModel (𝓡 3) (tubeMap K) (Circle.exp (z 0),0)
  funext i
  rw [originalEndTubeParameter_derivative]
  fin_cases i <;>
    simp [originalEndTimeAngularNormalFrame,originalKnotSphereFrame,endKnot,
      Fin.cons,EuclideanSpace.basisFun_apply,← Prod.zero_eq_mk]
  all_goals first | rfl | exact Prod.ext J.map_zero rfl

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

theorem originalEndTubeChartMap_normal_derivative
    (C : AdaptedNormalChart G) (side : Bool) (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d := d) side z 0∈C.chart.target) (v : Model 2) :
    endNormalTransitionInFrame G C (originalEndTube (d := d)) side z v=
      normalProjection (fderiv ℝ (originalEndTubeChartMap G C side z hz) (z,0) (0,v)) := by
  let F := originalEndTubeChartMap G C side z hz
  have hfd : DifferentiableAt ℝ F (z,0) :=
    (originalEndTubeChartMap_contDiffAt G C side z hz hp).differentiableAt (by simp)
  have hcomp := hfd.hasFDerivAt.comp (0 : Model 2)
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) z (0 : Model 2))
  have he : (fun v : Model 2 => F (z,v))=
      (fun v : Model 2 => C.chart.symm (originalEndTube side z v)) :=
    funext (originalEndTubeChartMap_fiber G C side z hz)
  change HasFDerivAt (fun v : Model 2 => F (z,v))
    ((fderiv ℝ F (z,0)).comp (ContinuousLinearMap.inr ℝ (Model 2) (Model 2))) 0 at hcomp
  rw [he] at hcomp
  unfold endNormalTransitionInFrame
  rw [hcomp.fderiv]
  rfl

end KnotHolonomy.ContractRevision20261110.SourceOriginalEndTubeFrame
