import P040OriginalXNormalLog
import P040DG03ExpDerivative

universe uRaw36

/-! The same original-X normal fibre and its actual DG02 logarithm. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8000
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110 SourceEndpointContracts
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open GC02 GC03 GC04 GC05 GC06 GC07 DG01 DG02 DG07 P040DG03
attribute [local instance] GP031045V2.quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "XX" => ActualTwoCapAttachment x d raw.completion
local notation "I4" => 𝓘(ℝ,E4)
local instance : ChartedSpace E4 XX := (actualGP02 x d n raw).ordinaryCharts
local instance : IsManifold I4 ∞ XX := (actualGP02 x d n raw).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n raw).hausdorff
local instance : CompactSpace XX := (actualGP02 x d n raw).compact

variable (e : originalXTop x d n raw → OpenPartialHomeomorph (originalXTop x d n raw) E4)
variable (ec : ∀ p, p ∈ (e p).source)
variable (G : NormalFiberGeometry (originalXTop x d n raw) e (originalXTube x d n raw))

include ec in
theorem originalXNormalLog_hasFDerivAt (p : originalXTop x d n raw)
    (L : E4 →L[ℝ] E4)
    (hγ : HasMFDerivAt 𝓘(ℝ,E4) I4
      (normalPoint (originalXTop x d n raw) e p (G.radius p)) 0 L) :
    HasFDerivAt (originalXNormalLog x d n raw e G p) L 0 := by
  let D := originalXExponentialPair x d n raw
  let γ := normalPoint (originalXTop x d n raw) e p (G.radius p)
  let l : C(E4,E4) := originalXNormalLog x d n raw e G p
  have γ0 : γ 0 = p := congrArg Prod.snd (normalFiber_zero (originalXTop x d n raw) e ec G p)
  have l0 : l 0 = 0 := originalXNormalLog_zero x d n raw e ec G p
  obtain ⟨w,ep,hE⟩ := actual_exp_normal_derivative D
    (originalXMetric x d n raw).metric_smooth
    (originalXMetric x d n raw).metric_symm
    (originalXMetric x d n raw).metric_pos ⟨p,mem_univ _⟩
  let A : E4 →L[ℝ] Coord 4 := mfderiv I4 𝓘(ℝ,Coord 4) w.chart p
  let K : Coord 4 →L[ℝ] E4 := mfderiv 𝓘(ℝ,Coord 4) I4 w.chart.symm (w.chart p)
  have hA := (w.smooth.contMDiffAt (w.chart.open_source.mem_nhds ep)).mdifferentiableAt (by simp)
  have hK := (w.inverse.contMDiffAt (w.chart.open_target.mem_nhds (w.chart.map_source ep))).mdifferentiableAt (by simp)
  have hKA : Function.LeftInverse K A := by
    have h := mfderiv_comp p hK hA
    have eq : (w.chart.symm ∘ (w.chart : originalXTop x d n raw → Coord 4)) =ᶠ[𝓝 p] id :=
      w.chart.eventually_left_inverse ep
    rw [eq.mfderiv_eq,mfderiv_id] at h
    intro v
    exact (congrArg (fun F => F v) h).symm
  let t : E4 → Phase 4 := fun v => (w.chart p,A (l v))
  have tc : Continuous t := continuous_const.prodMk (A.continuous.comp l.continuous)
  have t0 : t 0 = (w.chart p,0) := by simp only [t,l0,map_zero]
  have tchart (v : E4) : t v =
      intrinsicTangentChart w ((D.pair (originalXNormalNativePoint x d n raw e G p v)).val) := by
    rw [←originalXNormalLog_total]
    rfl
  let expCoord : Phase 4 → Phase 4 := fun z => (w.chart.prod w.chart) (D.exp ((intrinsicTangentChart w).symm z))
  have hcomp : expCoord ∘ t =ᶠ[𝓝 (0:E4)] (fun v => (w.chart p,w.chart (γ v))) := by
    filter_upwards [] with v
    change expCoord (t v) = _
    dsimp only [expCoord]
    rw [tchart]
    have hs : (D.pair (originalXNormalNativePoint x d n raw e G p v)).val ∈
        (intrinsicTangentChart w).source := by
      have hp : (D.pair (originalXNormalNativePoint x d n raw e G p v)).val.proj ∈ w.chart.source := by
        rw [originalXNormalLog_base]
        exact ep
      simpa [intrinsicTangentChart] using hp
    rw [(intrinsicTangentChart w).left_inv hs,D.exp_eq,D.pair.symm_apply_apply,
      originalXNormalNativePoint_val]
    rfl
  have hcoord : HasFDerivAt (fun v => w.chart (γ v)) (A.comp L) 0 := by
    have hh : HasMFDerivAt I4 𝓘(ℝ,Coord 4) w.chart (γ 0) A := by
      rw [γ0]
      exact hA.hasMFDerivAt
    exact (hh.comp 0 hγ).hasFDerivAt
  have hboth : HasFDerivAt (fun v => (w.chart p,w.chart (γ v)))
      ((0:E4 →L[ℝ] Coord 4).prod (A.comp L)) 0 :=
    (hasFDerivAt_const (w.chart p) (0:E4)).prodMk hcoord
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

#print axioms originalXNormalLog_hasFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
