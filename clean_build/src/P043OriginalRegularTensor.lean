import P043RotationOrdinarySmooth

/-! Full-rank pullback of the literal original physical tensor through an
arbitrary actual smooth original point map. Its coefficient frame is the
unchanged global original frame; the proof uses the genuine manifold
derivative and finite native chart contractions. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.P043OriginalRegularTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeGlobalChartFields
open P026Ordinary P026OrdinaryCurvature
universe u
variable {K : Representative} {d : ImmersedDisk K}
  {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d n omega) {r : ℕ}
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable (T : CovariantTensor S.bundle r)
  (hT : CovariantSobolev.SmoothTensor AdjointModel T)
  (P : Model 4→Complement S.completion)
def value (z : Model 4) : NativeOrdered 4 r AdjointModel := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (actualOriginalFrame S.bundle (P z)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    ((T (P z)).compContinuousLinearMap (fun _=>mfderiv (𝓡 4) (𝓡 4) P z))

def coordinates (p : Complement S.completion) : Model 4→Model 4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (extChartAt (𝓡 4) p) ∘ P

def pointSmooth (U : Set (Model 4)) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U

variable (U : Set (Model 4)) (hU : IsOpen U) (hP : pointSmooth S P U)

include hU hP in
theorem coordinates_smooth (p : Complement S.completion) (z : Model 4) (hz : z∈U) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source → ContDiffAt ℝ ∞ (coordinates S P p) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U at hP
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (extChartAt (𝓡 4) p) (P z) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)
  exact (hc.comp z (hP.contMDiffAt (hU.mem_nhds hz))).contDiffAt

include hU hP in
theorem tangent_sum (p : Complement S.completion) (z : Model 4) (hz : z∈U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    P z∈(extChartAt (𝓡 4) p).source →
    mfderiv (𝓡 4) (𝓡 4) P z v = ∑ i : Fin 4,
      (fderiv ℝ (coordinates S P p) z v) i • nativeFixedChartField p i (P z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hp
  change ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U at hP
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) (extChartAt (𝓡 4) p) (P z) :=
    (contMDiffAt_extChartAt' (n:=∞) (by simpa only [extChartAt_source] using hp)).mdifferentiableAt (by simp)
  have hd := mvfderiv_comp_apply z hc
    ((hP.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v)
  change mvfderiv 𝓘(ℝ,Model 4) (coordinates S P p) z
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) z).symm v)=_ at hd
  rw [mvfderiv_eq_fderiv] at hd
  have hd' : fderiv ℝ (coordinates S P p) z v=
      mvfderiv (𝓡 4) (extChartAt (𝓡 4) p) (P z)
        (mfderiv (𝓡 4) (𝓡 4) P z v) := hd
  calc
    mfderiv (𝓡 4) (𝓡 4) P z v=
        ∑ i : Fin 4, (mvfderiv (𝓡 4) (extChartAt (𝓡 4) p) (P z)
          (mfderiv (𝓡 4) (𝓡 4) P z v)) i • nativeFixedChartField p i (P z) :=
      tangent_eq_sum_fixedChartFields p (P z) hp (mfderiv (𝓡 4) (𝓡 4) P z v)
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun c : ℝ=>c • nativeFixedChartField p i (P z))
        (congrArg (fun a : Model 4=>a i) hd').symm

include hU hP in
theorem ordered_fixed_chart_expansion
    (p : Complement S.completion) (z : E4)
    (hz : z ∈ U) (v : Fin r → E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    P z ∈ (extChartAt (𝓡 4) p).source →
    value S T P z v =
      ∑ index : Fin r → Fin 4,
        (∏ j, (fderiv ℝ (coordinates S P p) z (v j)) (index j)) •
          actualOriginalCoordinates S.bundle
            (fun y => T y
              (fun j => nativeFixedChartField p (index j) y))
            (P z) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hp
  change (actualOriginalFrame S.bundle (P z)).symm (T (P z) (fun j=>mfderiv (𝓡 4) (𝓡 4) P z (v j))) = _
  have he : (fun j => mfderiv (𝓡 4) (𝓡 4) (P) z (v j)) =
      (fun j => ∑ i : Fin 4,
        (fderiv ℝ (coordinates S P p) z (v j)) i •
          nativeFixedChartField p i (P z)) := by
    funext j
    exact tangent_sum S P U hU hP p z hz (v j) hp
  rw [he, ContinuousMultilinearMap.map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro index _
  rw [ContinuousMultilinearMap.map_smul_univ, map_smul]
  rfl

include hT hU hP in
theorem ordered_apply_smoothAt (z : E4)
    (hz : z ∈ U) (v : Fin r → E4) :
    ContDiffAt ℝ ∞ (fun y => value S T P y v) z := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  change ContMDiffOn (𝓡 4) (𝓡 4) ∞ P U at hP
  let p := P z
  have hPat := hP.contMDiffAt (hU.mem_nhds hz)
  have hp : p ∈ (extChartAt (𝓡 4) p).source := mem_extChartAt_source p
  have hcoord := coordinates_smooth S P U hU hP p z hz hp
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (coordinates S P p)) z :=
    hcoord.fderiv_right (by simp)
  have hcomponent (index : Fin r → Fin 4) :
      ContDiffAt ℝ ∞
        (fun y => actualOriginalCoordinates S.bundle
          (fun b => T b
            (fun j => nativeFixedChartField p (index j) b)) (P y)) z := by
    have hT := nativeSmoothTensor_fixedChart_contraction_contMDiffAt AdjointModel
      (T) (hT) p p
      (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hp) index
    have hc := actualOriginalCoordinates_contMDiffAt S.bundle S.adjoint
      (fun b => T b
        (fun j => nativeFixedChartField p (index j) b)) p hT
    exact (hc.comp z hPat).contDiffAt
  have hsum : ContDiffAt ℝ ∞
      (fun y => ∑ index : Fin r → Fin 4,
        (∏ j, (fderiv ℝ (coordinates S P p) y (v j)) (index j)) •
          actualOriginalCoordinates S.bundle
            (fun b => T b
              (fun j => nativeFixedChartField p (index j) b)) (P y)) z := by
    apply ContDiffAt.sum
    intro index _
    apply ContDiffAt.fun_smul _ (hcomponent index)
    apply contDiffAt_prod
    intro j _
    exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) (index j)).contDiff.contDiffAt.comp z
      (hd.clm_apply contDiffAt_const)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz,
    hPat.continuousAt.eventually (extChartAt_source_mem_nhds (I := 𝓡 4) p)] with y hy hpy
  exact ordered_fixed_chart_expansion S T P U hU hP p y hy v hpy

include hT hU hP in
theorem ordered_smooth :
    ContDiffOn ℝ ∞ (value S T P) (U) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro z hz
  have h := (KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor r).contDiff.contDiffAt.comp z
    (contDiffAt_pi.mpr (fun index : Fin r → Fin 4 =>
      ordered_apply_smoothAt S T hT P U hU hP z hz
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j))))
  have he : (fun y => KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor r
      (fun index => value S T P y
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) =
      value S T P := by
    funext y
    exact KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor_reconstruct r _
  change ContDiffAt ℝ ∞ (fun y =>
    KnotHolonomy.P036OriginalMetricJetBudget.nativeReconstructor r
      (fun index => value S T P y
        (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)))) z at h
  rw [he] at h
  exact h.contDiffWithinAt

#print axioms ordered_smooth
end KnotHolonomy.P043OriginalRegularTensor
