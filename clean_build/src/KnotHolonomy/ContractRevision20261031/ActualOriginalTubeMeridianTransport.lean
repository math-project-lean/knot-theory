import KnotHolonomy.ContractRevision20261031.ActualOriginalEndPuncturedChart

/-!
The nonlinear circle is the SAME original tube circle. Its actual chart
coordinates enter a small punctured product box internally. The original
normal winding theorem and the bounded chart homotopy produce a literal
path in the original boundary complement carrying this meridian to the
coordinate-positive normal meridian or its inverse. Actual S, charts,
end retraction and moving basepoints are retained. No orientation,
meridian class, period or character is an input. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval

namespace KnotHolonomy.ContractRevision20261031.ActualOriginalTubeMeridianTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup
open ActualOriginalEndTubeDerivative ActualOriginalEndNormalWinding
open ActualOriginalEndPuncturedChart FixedPuncturedProductWinding

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

private theorem originalEndTube_openEnd (side : Bool) (z : Model 2) (hz : 0<z 1)
    (v : Model 2) :
    openEndMap (d:=d) side
      (tubeMap (endKnot (K:=K) side) (Circle.exp (z 0),v),⟨z 1,hz⟩)=
      originalEndTube (d:=d) side z v := by
  have ht : Completion.positiveTimeToEndTime (⟨z 1,hz⟩ : Completion.PositiveTime)=
      (⟨max (z 1) 0,by
        change (0 : ℝ) ≤ max (z 1) 0
        exact le_max_right _ _⟩ : Completion.EndTime) := by
    apply Subtype.ext
    exact (max_eq_left (le_of_lt hz)).symm
  cases side <;> simp only [openEndMap,endKnot,originalEndTube,
    Bool.false_eq_true,ite_false,ite_true,Completion.outerOpenEnd,Completion.innerOpenEnd,ht]

/-- The original end inverse recovers the SAME fixed tube point and time;
there is no normal-model or boundary identification hypothesis. -/
theorem physicalEndBoundary_originalTube (side : Bool) (z : Model 2) (hz : 0<z 1)
    (v : Model 2) (q : physicalEndOpen G side)
    (hq : q.val.val=originalEndTube (d:=d) side z v) :
    (physicalEndBoundary G side q).val=tubeMap (endKnot (K:=K) side) (Circle.exp (z 0),v) := by
  let u : UnitS3 × Completion.PositiveTime :=
    (tubeMap (endKnot (K:=K) side) (Circle.exp (z 0),v),⟨z 1,hz⟩)
  have hu : openEndMap (d:=d) side u=originalEndTube (d:=d) side z v :=
    originalEndTube_openEnd side z hz v
  have he : physicalEndParameter G side q=u :=
    (actualOpenEnd_isOpenEmbedding G side).injective
      ((physicalEndParameter_base G side q).trans (hq.trans hu.symm))
  change (physicalEndParameter G side q).1=_
  rw [he]

include G in
private theorem originalEndTube_continuous (side : Bool) (z : Model 2) (hz : 0<z 1) :
    Continuous (originalEndTube (d:=d) side z) := by
  have hc : Continuous (fun v : Model 2 => openEndMap (d:=d) side
      (tubeMap (endKnot (K:=K) side) (Circle.exp (z 0),v),⟨z 1,hz⟩)) :=
    (actualOpenEnd_isOpenEmbedding G side).continuous.comp
      (((tubeMap_contMDiff (endKnot (K:=K) side)).continuous.comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const)
  exact hc.congr (fun v => originalEndTube_openEnd side z hz v)

def originalEndTubeProduct (C : AdaptedNormalChart G) (side : Bool) (z : Model 2)
    (w : ℂ) : Model 2 × ℂ :=
  normalBaseComplexSplit
    (C.chart.symm (originalEndTube side z (Complex.orthonormalBasisOneI.repr w)))

theorem originalEndTubeProduct_normal (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (w : ℂ) :
    (originalEndTubeProduct G C side z w).2=originalEndNormalComplexMap G C side z w := by
  rw [originalEndTubeProduct,normalBaseComplexSplit_apply]
  rfl

/-- Only the original axis germ is used. The whole product coordinate map
has the actual tube/chart smoothness needed to select a small circle. -/
theorem originalEndTubeProduct_contDiffAt (C : AdaptedNormalChart G) (side : Bool)
    (z : Model 2) (hz : 0<z 1) (hp : originalEndTube (d:=d) side z 0∈C.chart.target) :
    ContDiffAt ℝ ∞ (originalEndTubeProduct G C side z) 0 := by
  let E := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hfull := originalEndTubeChartMap_contDiffAt G C side z hz hp
  have harg : ContDiffAt ℝ ∞ (fun w : ℂ => (z,E w)) 0 :=
    (contDiff_const.prodMk E.contDiff).contDiffAt
  have hfull' : ContDiffAt ℝ ∞ (originalEndTubeChartMap G C side z hz) (z,E 0) := by
    simpa only [map_zero] using hfull
  have hcomp := hfull'.comp 0 harg
  have he : (fun w : ℂ => originalEndTubeChartMap G C side z hz (z,E w))=
      (fun w : ℂ => C.chart.symm (originalEndTube side z (E w))) :=
    funext (fun w => originalEndTubeChartMap_fiber G C side z hz (E w))
  change ContDiffAt ℝ ∞ (fun w : ℂ => originalEndTubeChartMap G C side z hz (z,E w)) 0 at hcomp
  rw [he] at hcomp
  exact normalBaseComplexSplit.contDiff.contDiffAt.comp 0 hcomp

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- Internally selected small original tube circles are genuine meridians
in the same end. Their original boundary values are literal, and a path
in that original boundary transports the genuine class to a normal
positive generator or its inverse. Every radius and chart restriction is
supplied before the circle parameter; no sign is fixed. -/
theorem exists_actualOriginalTube_normalMeridian_transport (side : Bool)
    (z : Model 2) (hz : 0<z 1) :
    let C := S.metricData.normalCharts (surfaceEndPoint side z)
    let b := baseCoordinates (C.chart.symm (originalEndTube (d:=d) side z 0))
    ∃ R : ℝ, 0<R ∧ ∃ hb : EndProductBox S.completion C side b R,
      ∃ delta : ℝ, 0<delta ∧ ∀ r : ℝ, 0<r → r<delta →
        ∃ f : C(Circle,PuncturedProductBall b R),
          (∀ w : Circle, (f w).val=originalEndTubeProduct S.completion C side z (r • (w : ℂ))) ∧
          (∀ w : Circle, (actualEndProductChart S.completion C side b R hb (f w)).val=
            tubeMap (endKnot (K:=K) side) (Circle.exp (z 0),r • circleCoordinates w)) ∧
          ∀ (rho : ℝ) (hrho : 0<rho) (hrhoR : rho<R),
            ∃ p : Path (actualEndProductChart S.completion C side b R hb (f 1))
                (actualEndProductChart S.completion C side b R hb
                  (puncturedProductSection b R rho hrho hrhoR 1)),
              FundamentalGroup.fundamentalGroupMulEquivOfPath p
                  (FundamentalGroup.map ((actualEndProductChart S.completion C side b R hb).comp f)
                    1 positiveClass)=
                FundamentalGroup.map ((actualEndProductChart S.completion C side b R hb).comp
                  (puncturedProductSection b R rho hrho hrhoR)) 1 positiveClass ∨
              FundamentalGroup.fundamentalGroupMulEquivOfPath p
                  (FundamentalGroup.map ((actualEndProductChart S.completion C side b R hb).comp f)
                    1 positiveClass)=
                (FundamentalGroup.map ((actualEndProductChart S.completion C side b R hb).comp
                  (puncturedProductSection b R rho hrho hrhoR)) 1 positiveClass)⁻¹ := by
  let G := S.completion
  let C := S.metricData.normalCharts (surfaceEndPoint side z)
  let b := baseCoordinates (C.chart.symm (originalEndTube (d:=d) side z 0))
  let F := originalEndTubeProduct G C side z
  let fn := originalEndNormalComplexMap G C side z
  let J := originalEndNormalComplexDerivative G C side z
  have hezero : originalEndTube (d:=d) side z 0=Completion.surfaceMap d (surfaceEndPoint side z) := by
    cases side <;> simp only [surfaceEndPoint,originalEndTube,Bool.false_eq_true,ite_false,ite_true,
      tubeMap_zero,Completion.surfaceMap_innerEnd,Completion.surfaceMap_outerEnd]
  have hp : originalEndTube (d:=d) side z 0∈C.chart.target := by
    rw [hezero]
    exact hS.metric.2.1.1 (surfaceEndPoint side z)
  obtain ⟨R,hR,hb⟩ := exists_actualOriginalEndProduct_radius S hS side z hz
  obtain ⟨hJ,Rw,hRw,hcw,hew,hwinding⟩ := exists_actualOriginalEndNormal_winding S hS side z hz
  have hF : ContDiffAt ℝ ∞ F 0 := originalEndTubeProduct_contDiffAt G C side z hz hp
  have hf0 : fn 0=0 := (originalEndNormalComplexMap_data G C side z hz hp).1
  have hF0 : F 0=(b,0) := by
    apply Prod.ext
    · change (originalEndTubeProduct G C side z 0).1 = b
      rw [originalEndTubeProduct,normalBaseComplexSplit_apply]
      change baseCoordinates (C.chart.symm
        (originalEndTube side z (Complex.orthonormalBasisOneI.repr 0)))=b
      rw [map_zero]
    · rw [originalEndTubeProduct_normal]
      exact hf0
  let O : Set (Model 2 × ℂ) := {p | ‖p.1-b‖<R ∧ ‖p.2‖<R}
  have hO : IsOpen O := (isOpen_lt ((continuous_fst.sub continuous_const).norm)
    continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const)
  have hFmem : F 0∈O := by rw [hF0]; exact ⟨by simpa using hR,by simpa using hR⟩
  have hnearF : ∀ᶠ w in 𝓝 (0 : ℂ), F w∈O := hF.continuousAt.eventually (hO.mem_nhds hFmem)
  have hTube : Continuous (fun w : ℂ => originalEndTube (d:=d) side z
      (Complex.orthonormalBasisOneI.repr w)) :=
    (originalEndTube_continuous G side z hz).comp Complex.orthonormalBasisOneI.repr.continuous
  have hnearC : ∀ᶠ w in 𝓝 (0 : ℂ), originalEndTube (d:=d) side z
      (Complex.orthonormalBasisOneI.repr w)∈C.chart.target :=
    hTube.continuousAt.eventually (C.chart.open_target.mem_nhds (by simpa only [map_zero] using hp))
  obtain ⟨Rb,hRb,hbnear⟩ := Metric.mem_nhds_iff.mp (hnearF.and hnearC)
  obtain ⟨V,hV,hFc⟩ := hF.contDiffOn (m:=0) (by simp) (by simp)
  obtain ⟨Rc,hRc,hRcV⟩ := Metric.mem_nhds_iff.mp hV
  let delta := min Rw (min Rb Rc)
  have hd : 0<delta := lt_min hRw (lt_min hRb hRc)
  refine ⟨R,hR,hb,delta,hd,?_⟩
  intro r hr hrd
  have hrw : r<Rw := hrd.trans_le (min_le_left _ _)
  have hrb : r<Rb := (hrd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hrc : r<Rc := (hrd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  have hbound (w : Circle) : F (r • (w : ℂ))∈O ∧
      originalEndTube (d:=d) side z
        (Complex.orthonormalBasisOneI.repr (r • (w : ℂ)))∈C.chart.target :=
    hbnear (by simpa [Metric.mem_ball,norm_smul,Real.norm_eq_abs,abs_of_pos hr] using hrb)
  have hFcirc : Continuous (fun w : Circle => F (r • (w : ℂ))) :=
    hFc.continuousOn.comp_continuous (by fun_prop)
      (fun w => hRcV (by simpa [Metric.mem_ball,norm_smul,Real.norm_eq_abs,abs_of_pos hr] using hrc))
  let f : C(Circle,PuncturedProductBall b R) := {
    toFun := fun w => ⟨F (r • (w : ℂ)),(hbound w).1.1,(hbound w).1.2,by
      rw [originalEndTubeProduct_normal]
      exact (derivativeCircleMap fn J hJ Rw r hr hrw hcw hew w).property⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact hFcirc }
  have hn : (puncturedProductNormal b R).comp f=derivativeCircleMap fn J hJ Rw r hr hrw hcw hew := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    exact originalEndTubeProduct_normal G C side z (r • (w : ℂ))
  have hw : FundamentalGroup.mapOfEq (basedDirectionMap ((puncturedProductNormal b R).comp f))
        (basedDirectionMap_one _) positiveClass=positiveClass ∨
      FundamentalGroup.mapOfEq (basedDirectionMap ((puncturedProductNormal b R).comp f))
        (basedDirectionMap_one _) positiveClass=positiveClass⁻¹ := by
    simp only [hn]
    exact (hwinding r hr hrw).2
  refine ⟨f,fun _ => rfl,?_,?_⟩
  · intro w
    apply physicalEndBoundary_originalTube G side z hz (r • circleCoordinates w)
    change C.chart (normalBaseComplexSplit.symm (F (r • (w : ℂ))))=
      originalEndTube (d:=d) side z (r • circleCoordinates w)
    change C.chart (normalBaseComplexSplit.symm
      (normalBaseComplexSplit (C.chart.symm (originalEndTube side z
        (Complex.orthonormalBasisOneI.repr (r • (w : ℂ)))))))=_
    rw [normalBaseComplexSplit.symm_apply_apply,C.chart.right_inv (hbound w).2,map_smul]
    rfl
  · intro rho hrho hrhoR
    exact puncturedProduct_winding_transport b R rho hrho hrhoR
      (actualEndProductChart G C side b R hb) f hw

#print axioms physicalEndBoundary_originalTube
#print axioms originalEndTubeProduct_contDiffAt
#print axioms exists_actualOriginalTube_normalMeridian_transport
end KnotHolonomy.ContractRevision20261031.ActualOriginalTubeMeridianTransport
end
