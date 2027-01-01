import KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingEndTube001
import KnotHolonomy.ContractRevision20261110.PositiveQuotientNormalDeterminant

/-! Positive normal determinant for the SAME original side=false tube.
The actual incoming ambient and surface increasing-time orientations are
both negative. Their (-time,angular) evaluation frames are proved positive,
so the unchanged original positive-normal convention gives determinant +.
No original normal frame, target, or Input hypothesis is replaced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Bundle Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingNormalOrientation001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndTubeDerivative
open KnotHolonomy.ContractRevision20261031.ActualOriginalEndNormalBlock
open SourceOriginalEndTubeFrame SourceOriginalIncomingEndTube001

variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)

theorem originalIncomingNormalTransition_positive
    (C : AdaptedNormalChart G) (hC : PositiveNormalChartCondition G C)
    (z : Model 2) (hz : 0<z 1)
    (hp : originalEndTube (d := d) false z 0∈C.chart.target) :
    let N := endNormalTransitionInFrame G C (originalEndTube (d := d)) false z
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    0 < (N (e 0)) 0 * (N (e 1)) 1 - (N (e 0)) 1 * (N (e 1)) 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let H := originalIncomingTubeParameter d z hz
  let P := originalIncomingSurfaceParameter d z hz
  let F := originalEndTubeChartMap G C false z hz
  let w0 : EndTubeVariables := (z,0)
  let D := fderiv ℝ F w0
  let J : Model 4 →L[ℝ] Model 4 := mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (F w0)
  let B : Model 4 [⋀^Fin 4]→L[ℝ] ℝ := G.ambientOrientation.topForm (H w0)
  let A : Model 4 [⋀^Fin 4]→L[ℝ] ℝ :=
    B.compContinuousLinearMap J
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let a := D (-e 1,0)
  let b := D (e 0,0)
  let v := D (0,e 0)
  let w := D (0,e 1)
  have hH := originalIncomingTubeParameter_smooth d G z hz
  have hP := originalIncomingSurfaceParameter_smooth d G z hz
  have hpH : H w0∈C.chart.target := by
    change originalIncomingTubeParameter d z hz (z,0)∈C.chart.target
    rwa [originalIncomingTubeParameter_zero]
  have hF : ContDiffAt ℝ ∞ F w0 := originalEndTubeChartMap_contDiffAt G C false z hz hp
  have hpush (u : EndTubeVariables) :
      J (D u)=mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 4) H w0 u := by
    have hnear : ∀ᶠ y in 𝓝 w0, H y∈C.chart.target :=
      hH.continuous.continuousAt.eventually (C.chart.open_target.mem_nhds hpH)
    have he : C.chart ∘ F =ᶠ[𝓝 w0] H := by
      filter_upwards [hnear] with y hy
      exact C.chart.right_inv hy
    have hc := (C.smooth.contMDiffAt
      (C.chart.open_source.mem_nhds (C.chart.map_target hpH))).mdifferentiableAt (by simp)
    have hd := he.mfderiv_eq (I := 𝓘(ℝ,EndTubeVariables)) (I' := 𝓡 4)
    rw [mfderiv_comp w0 hc (hF.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
    exact congrArg (fun L => L u) hd
  have haxis (u : Model 2) : surfaceMap d (P u)=H (u,0) :=
    originalIncomingSurfaceParameter_ambient d z hz u
  have haxisD (u : Model 2) :
      mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 4) H w0 (u,0)=
        mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) (P z)
          (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) P z u) := by
    have he : surfaceMap d ∘ P=H ∘ ContinuousLinearMap.inl ℝ (Model 2) (Model 2) :=
      funext haxis
    let diffAtZ : (Model 2 → Ambient d) → (Model 2 →L[ℝ] Model 4) :=
      fun f => mfderiv 𝓘(ℝ,Model 2) (𝓡 4) f z
    have hd := congrArg diffAtZ he
    change mfderiv 𝓘(ℝ,Model 2) (𝓡 4) (surfaceMap d ∘ P) z=
      mfderiv 𝓘(ℝ,Model 2) (𝓡 4)
        (H ∘ ContinuousLinearMap.inl ℝ (Model 2) (Model 2)) z at hd
    have hinl : ContMDiff 𝓘(ℝ,Model 2) 𝓘(ℝ,EndTubeVariables) ∞
        (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)) :=
      (ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).contMDiff
    rw [mfderiv_comp z ((G.surfaceEmbedding.contMDiff _).mdifferentiableAt (by simp))
      ((hP z).mdifferentiableAt (by simp)),
      mfderiv_comp z ((hH w0).mdifferentiableAt (by simp))
      ((hinl z).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,(ContinuousLinearMap.inl ℝ (Model 2) (Model 2)).hasFDerivAt.fderiv] at hd
    exact (congrArg (fun L => L u) hd).symm
  have hpP : surfaceMap d (P z)∈C.chart.target := by
    rw [haxis]
    exact hpH
  have hnormal (i : Fin 2) :
      J (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val+2,by omega⟩)=chartNormalFrame G C (P z) i := by
    change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (C.chart.symm (H w0)) _=
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (C.chart.symm (surfaceMap d (P z))) _
    rw [haxis]
  have href : 0 < A ![a,b,EuclideanSpace.basisFun (Fin 4) ℝ 2,
      EuclideanSpace.basisFun (Fin 4) ℝ 3] := by
    let V : Fin 2 → Model 2 := fun i => mfderiv 𝓘(ℝ,Model 2) (𝓡 2) P z (![-e 1,e 0] i)
    have hV : 0 < G.surfaceOrientation.topForm (P z) V :=
      originalIncomingSurfaceParameter_twoFrame_positive d G z hz
    have hc := hC (P z) hpP V hV
    have he : (fun i => J (![a,b,EuclideanSpace.basisFun (Fin 4) ℝ 2,
        EuclideanSpace.basisFun (Fin 4) ℝ 3] i))=
        ![mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) (P z) (V 0),
          mfderiv (𝓡 2) (𝓡 4) (surfaceMap d) (P z) (V 1),
          chartNormalFrame G C (P z) 0,chartNormalFrame G C (P z) 1] := by
      funext i
      fin_cases i
      · exact (hpush (-e 1,0)).trans (haxisD (-e 1))
      · exact (hpush (e 0,0)).trans (haxisD (e 0))
      · exact hnormal 0
      · exact hnormal 1
    change 0 < B (fun i => J (![a,b,EuclideanSpace.basisFun (Fin 4) ℝ 2,
      EuclideanSpace.basisFun (Fin 4) ℝ 3] i))
    rw [he]
    have hB : B=G.ambientOrientation.topForm (surfaceMap d (P z)) := by
      let Q : Ambient d → Model 4 [⋀^Fin 4]→L[ℝ] ℝ :=
        fun q => G.ambientOrientation.topForm q
      change Q (H w0)=Q (surfaceMap d (P z))
      exact congrArg Q (haxis z).symm
    rw [hB]
    exact hc
  have hphysical : 0 < A ![a,b,v,w] := by
    have he : (fun i => J (![a,b,v,w] i))=
        (fun i => mfderiv 𝓘(ℝ,EndTubeVariables) (𝓡 4) H w0
          (incomingSignedEndTimeAngularNormalFrame i)) := by
      funext i
      fin_cases i <;> exact hpush _
    change 0 < B (fun i => J (![a,b,v,w] i))
    rw [he]
    exact originalIncomingTubeParameter_fourFrame_positive d G z hz
  have hzero (u : Model 2) : normalProjection (D (u,0))=0 :=
    originalEndTubeChartMap_axis_derivative G C false z hz hp u
  have ha2 : a 2=0 := by
    simpa [a,normalProjection,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
      using congrArg (fun q : Model 2 => q 0) (hzero (-e 1))
  have ha3 : a 3=0 := by
    simpa [a,normalProjection,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
      using congrArg (fun q : Model 2 => q 1) (hzero (-e 1))
  have hb2 : b 2=0 := by
    simpa [b,normalProjection,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
      using congrArg (fun q : Model 2 => q 0) (hzero (e 0))
  have hb3 : b 3=0 := by
    simpa [b,normalProjection,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
      using congrArg (fun q : Model 2 => q 1) (hzero (e 0))
  have hdet := PositiveQuotientNormalDeterminant.normal_block_positive
    A a b v w ha2 ha3 hb2 hb3 href hphysical
  dsimp only
  rw [originalEndTubeChartMap_normal_derivative G C false z hz hp,
      originalEndTubeChartMap_normal_derivative G C false z hz hp]
  simpa [v,w,e,normalProjection,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    using hdet

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem actualOriginalIncomingEndNormalTransition_positive
    (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint (d := d) false z)
    let N := endNormalTransitionInFrame S.completion C (originalEndTube (d := d)) false z
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    0 < (N (e 0)) 0 * (N (e 1)) 1 - (N (e 0)) 1 * (N (e 1)) 0 := by
  let C := S.metricData.normalCharts (surfaceEndPoint (d := d) false z)
  apply originalIncomingNormalTransition_positive S.completion C
    (hPositive.1 (surfaceEndPoint (d := d) false z)) z hz
  have he : originalEndTube (d := d) false z 0=surfaceMap d (surfaceEndPoint (d := d) false z) := by
    simp only [originalEndTube,surfaceEndPoint,Bool.false_eq_true,ite_false,
      KnotHolonomy.Family.KnotTubeMap.tubeMap_zero,surfaceMap_innerEnd]
  rw [he]
  exact hS.metric.2.1.1 (surfaceEndPoint (d := d) false z)

#print axioms actualOriginalIncomingEndNormalTransition_positive

end KnotHolonomy.ContractRevision20261110.SourceOriginalIncomingNormalOrientation001
