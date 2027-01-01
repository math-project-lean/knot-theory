import KnotHolonomy.ContractRevision20261031.ActualNormalMeridianRegularBound
import KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus

/-!
The original end matrix is the SAME ambient connection potential minus the
original angular residue. A smooth ambient section with constant retained
end-frame germ is constructed internally. The original normalReference
law is applied to its actual complement restriction; the original ends law
is applied to the same section. Covariant germ locality reads the regular
term as the already smooth original B-minus-flat-frame potential.

The original rank-one residue i(2P-id), its sign, and the actual end frame
are retained. No identification with +H, boundary normal form, numerical
holonomy, or replacement connection is assumed. SOURCE_ONLY until native
and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold Bundle BigOperators

namespace KnotHolonomy.ContractRevision20261031.ActualBoundaryNormalEndPotential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDConfiguration
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndFrameRegularity NativeEndParameterGeometry NativeEndReferenceCalculus
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027
open NativeActualAmbientLocalConnectionForm NativeActualAmbientReferenceNecessity
open NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261029.ActualComplementNormalResidue
open ActualNormalMeridianRegularBound

universe u
variable {K : Representative} {d : ImmersedDisk K}
  (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- The retained ambient frame contains every actual point of its own end. -/
theorem originalAmbientEndFrame_mem (side : Bool) (q : ASDGeometry.Complement G)
    (hq : q.val ∈ actualEndOpen G side) :
    q.val ∈ (originalAmbientEndFrame G E side).baseSet := by
  change q ∈ (endTrivialization E side).baseSet
  exact endOpen_mem_endTrivialization E side q hq

/-- Literal equality of the ambient retained coordinate and its original
complement end coefficient, on the actual frame domain. -/
theorem originalAmbientEndFrame_coefficient (side : Bool)
    (q : ASDGeometry.Complement G)
    (hq : q.val ∈ (originalAmbientEndFrame G E side).baseSet) (v : E.Fiber q) :
    (originalAmbientEndFrame G E side).continuousLinearMapAt ℝ q.val v =
      endCoefficient E side q v := by
  letI := G.ambientCharts
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (originalAmbientEndFrame G E side) hq v]
  cases side <;> rfl

/-- The genuine residue in the retained ambient frame, including at the
surface axis. It is not replaced by a prescribed diagonal matrix. -/
def originalAmbientEndResidueColumn (R : NormalReduction E) (side : Bool)
    (q : R.neighborhood) (v : SU2Model) : SU2Model :=
  (originalAmbientEndFrame G E side).continuousLinearMapAt ℝ q.val
    (residueAction E R q ((originalAmbientEndFrame G E side).symmL ℂ q.val v))

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)

include hS in
/-- The same original boundary matrix action, with a fixed actual potential
in place of a radius-dependent section choice. All section data are internal. -/
theorem actualBoundaryNormalEnd_potential_readback
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1 < actualAttachedTime d q.val)
    (hN : q.val ∈ S.normalReduction.neighborhood)
    (X : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) (v : SU2Model) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    WithLp.toLp 2 (fun i => ∑ j : Fin 2,
      ((S.boundary side).val (endBoundary S.completion side anchor q)
        (mfderiv (𝓡 4) (𝓡 3) (endBoundary S.completion side anchor) q X)) i j * v j) =
      actualAmbientChartPotential S.completion S.bundle
        (originalAmbientEndFrame S.completion S.bundle side)
        S.ambientReference q.val v
          (mfderiv (𝓡 4) (𝓡 4)
            (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q X) -
      (omega*S.angularForm q X) • originalAmbientEndResidueColumn
        S.completion S.bundle S.normalReduction side ⟨q.val,hN⟩ v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := ambient_sigmaCompact S.completion
  letI := ambient_normal S.completion
  let e := originalAmbientEndFrame S.completion S.bundle side
  have hqe : q.val ∈ e.baseSet := originalAmbientEndFrame_mem S.completion S.bundle side q hq
  obtain ⟨sigma,hsigma,hgerm⟩ := actualFrameSection_globalGerm S.bundle.bundle e q.val hqe v
  let s : Section S.bundle := fun p => sigma p.val
  have hs : SmoothSection S.bundle s := by
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun p : ASDGeometry.Complement S.completion =>
        (TotalSpace.mk' SU2Model p (sigma p.val) : TotalSpace SU2Model S.bundle.Fiber))
    apply contMDiffOn_univ.mp
    simpa only [Set.mem_univ,Set.setOf_true] using
      ambientSection_restrict_smoothOn S.completion S.bundle univ isOpen_univ
        sigma hsigma.contMDiffOn
  have hsv : ∀ᶠ p in 𝓝 q, endCoefficient S.bundle side p (s p) = v := by
    filter_upwards [continuous_subtype_val.continuousAt hgerm,
      continuous_subtype_val.continuousAt (e.open_baseSet.mem_nhds hqe)] with p hp hpe
    rw [← originalAmbientEndFrame_coefficient S.completion S.bundle side p hpe]
    change e.continuousLinearMapAt ℝ p.val (sigma p.val) = v
    rw [hp,show e.symmL ℂ p.val v = e.symmL ℝ p.val v by
      rw [e.symmL_apply hpe,e.symmL_apply hpe]]
    exact e.continuousLinearMapAt_symmL hpe v
  have hD : mvfderiv (𝓡 4)
      (fun p => endCoefficient S.bundle side p (s p)) q X = 0 := by
    have hsvEq : (fun p => endCoefficient S.bundle side p (s p)) =ᶠ[𝓝 q]
        (fun _ : ASDGeometry.Complement S.completion => v) := hsv
    have hd : mvfderiv (𝓡 4) (fun p => endCoefficient S.bundle side p (s p)) q =
        mvfderiv (𝓡 4) (fun _ : ASDGeometry.Complement S.completion => v) q := by
      unfold mvfderiv
      rw [hsvEq.mfderiv_eq]
      ext w
      rfl
    rw [hd,mvfderiv_const]
    rfl
  have hend := originalEndReference_physical S.bundle S.boundary S.reference hS.ends
    side anchor s hs q hq ht X
  rw [hD,zero_add,hsv.self_of_nhds] at hend
  have hder := S.ambientReference.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hsigma.contMDiffAt.mdifferentiableAt (by simp))
    (((actualFrameSection_smoothOn S.bundle.bundle e v).contMDiffAt
      (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)) Filter.univ_mem hgerm
  have hn := hS.normalReference sigma hsigma q X
  simp only [dif_pos hN] at hn
  have hcoord := congrArg (e.continuousLinearMapAt ℝ q.val) hn
  rw [map_sub,map_smul] at hcoord
  rw [originalAmbientEndFrame_coefficient S.completion S.bundle side q hqe,
    hend,hder,hgerm.self_of_nhds] at hcoord
  rw [← actualAmbientChartPotential_frame S.completion S.bundle e
    S.ambientReference q.val hqe v] at hcoord
  exact hcoord

#print axioms originalAmbientEndFrame_mem
#print axioms originalAmbientEndFrame_coefficient
#print axioms actualBoundaryNormalEnd_potential_readback
end KnotHolonomy.ContractRevision20261031.ActualBoundaryNormalEndPotential
end
