import P040DG03NormalLog
import P040DG03ExpDerivative

universe uRaw36

/-! In the same native exponential tube the normal logarithm has the
actual tangent derivative of its second endpoint at the diagonal. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GC01 GC02 GC03 GC04 GC05 GC06 GC07 DG01 DG02 DG07 PD07Reentry1056
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local instance normalLogDerivAtlas : ChartedSpace DoubleCoordinates (ActualAuxiliaryDouble x d n hn) :=
  (actualGC01Data x d n hn).atlas
local instance normalLogDerivManifold : IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn) :=
  originalDoubleManifold x d n hn
local instance normalLogDerivCompact : CompactSpace (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_compact x d n hn
local instance normalLogDerivT2 : T2Space (ActualAuxiliaryDouble x d n hn) :=
  actualAuxiliaryDouble_hausdorff x d n hn
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
variable (G : OriginalNormalFiberGeometry x d n hn (originalTube x d n hn raw))

theorem originalNormalLog_hasFDerivAt (p : doubleTop x d n hn)
    (L : E4 →L[ℝ] DoubleCoordinates)
    (hγ : HasMFDerivAt 𝓘(ℝ,E4) DoubleModel
      (originalNormalPoint x d n hn p (G.radius p)) 0 L) :
    HasFDerivAt (originalNormalLog x d n hn raw G p) L 0 := by
  let D := originalExponentialPair x d n hn raw
  let γ := originalNormalPoint x d n hn p (G.radius p)
  let l : C(E4,DoubleCoordinates) := originalNormalLog x d n hn raw G p
  have γ0 : γ 0 = p := congrArg Prod.snd (originalNormalFiber_zero x d n hn G p)
  have l0 : l 0 = 0 := originalNormalLog_zero x d n hn raw G p
  obtain ⟨e,ep,hE⟩ := actual_exp_normal_derivative D
    (originalTubeMetric x d n hn raw).metric_smooth
    (originalTubeMetric x d n hn raw).metric_symm
    (originalTubeMetric x d n hn raw).metric_pos ⟨p,mem_univ _⟩
  let A : DoubleCoordinates →L[ℝ] Coord 4 := mfderiv DoubleModel 𝓘(ℝ,Coord 4) e.chart p
  let K : Coord 4 →L[ℝ] DoubleCoordinates := mfderiv 𝓘(ℝ,Coord 4) DoubleModel e.chart.symm (e.chart p)
  have hA := (e.smooth.contMDiffAt (e.chart.open_source.mem_nhds ep)).mdifferentiableAt (by simp)
  have hK := (e.inverse.contMDiffAt (e.chart.open_target.mem_nhds (e.chart.map_source ep))).mdifferentiableAt (by simp)
  have hKA : Function.LeftInverse K A := by
    have h := mfderiv_comp p hK hA
    have eq : (e.chart.symm ∘ (e.chart : doubleTop x d n hn → Coord 4)) =ᶠ[𝓝 p] id :=
      e.chart.eventually_left_inverse ep
    rw [eq.mfderiv_eq,mfderiv_id] at h
    intro v
    exact (congrArg (fun F => F v) h).symm
  let t : E4 → Phase 4 := fun v => (e.chart p,A (l v))
  have tc : Continuous t := continuous_const.prodMk (A.continuous.comp l.continuous)
  have t0 : t 0 = (e.chart p,0) := by simp only [t,l0,map_zero]
  have tchart (v : E4) : t v =
      intrinsicTangentChart e ((D.pair (originalNormalNativePoint x d n hn raw G p v)).val) := by
    rw [←originalNormalLog_total]
    rfl
  let expCoord : Phase 4 → Phase 4 := fun z => (e.chart.prod e.chart) (D.exp ((intrinsicTangentChart e).symm z))
  have hcomp : expCoord ∘ t =ᶠ[𝓝 (0:E4)] (fun v => (e.chart p,e.chart (γ v))) := by
    filter_upwards [] with v
    change expCoord (t v) = _
    dsimp only [expCoord]
    rw [tchart]
    have hs : (D.pair (originalNormalNativePoint x d n hn raw G p v)).val ∈
        (intrinsicTangentChart e).source := by
      have hp : (D.pair (originalNormalNativePoint x d n hn raw G p v)).val.proj ∈ e.chart.source := by
        rw [originalNormalLog_base]
        exact ep
      simpa [intrinsicTangentChart] using hp
    rw [(intrinsicTangentChart e).left_inv hs,D.exp_eq,D.pair.symm_apply_apply,
      originalNormalNativePoint_val]
    rfl
  have hcoord : HasFDerivAt (fun v => e.chart (γ v)) (A.comp L) 0 := by
    have hh : HasMFDerivAt DoubleModel 𝓘(ℝ,Coord 4) e.chart (γ 0) A := by
      rw [γ0]
      exact hA.hasMFDerivAt
    exact (hh.comp 0 hγ).hasFDerivAt
  have hboth : HasFDerivAt (fun v => (e.chart p,e.chart (γ v)))
      ((0:E4 →L[ℝ] Coord 4).prod (A.comp L)) 0 :=
    (hasFDerivAt_const (e.chart p) (0:E4)).prodMk hcoord
  have hE' : HasFDerivAt expCoord (diagonalLinear 4).toContinuousLinearMap (t 0) := by
    rw [t0]
    exact hE
  have ht := HasFDerivAt.of_comp_of_leftInverse
    (f'symm := (diagonalLinear 4).symm.toContinuousLinearMap) tc.continuousAt hE' hboth hcomp (diagonalLinear 4).symm_apply_apply
  have hsnd := (hasFDerivAt_snd (𝕜:=ℝ)).comp 0 ht
  have hsnd' : HasFDerivAt (fun v => A (l v)) (A.comp L) 0 := by
    have heq : (ContinuousLinearMap.snd ℝ (Coord 4) (Coord 4)).comp
        ((diagonalLinear 4).symm.toContinuousLinearMap.comp
          ((0:E4 →L[ℝ] Coord 4).prod (A.comp L))) = A.comp L := by
      apply ContinuousLinearMap.ext
      intro v
      change A (L v) - 0 = A (L v)
      simp
    rw [heq] at hsnd
    exact hsnd
  exact HasFDerivAt.of_comp_of_isEmbedding l.continuous.continuousAt A.hasFDerivAt
    (Topology.IsEmbedding.of_leftInverse hKA K.continuous A.continuous) hsnd' Filter.EventuallyEq.rfl

#print axioms originalNormalLog_hasFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG03
