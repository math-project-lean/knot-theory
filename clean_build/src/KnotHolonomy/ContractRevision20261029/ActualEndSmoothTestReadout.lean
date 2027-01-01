import KnotHolonomy.ContractRevision20261029.ActualProductEndSignedHessian
import KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout

/-! Genuine smooth compact end tests from the SAME physical test tensor.
The support hypotheses below concern only the test tensor, never the rough
maximal-domain unknown. The constant scalar sign can be chosen as the actual
orientation on one of its internally proved constant neighborhoods. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeProductEndSmoothOneForm NativeProductEndInverse
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeEndHilbertAlongMap
open NativeEndParameterGeometry NativeEndTranslation
open KnotHolonomy.ContractRevision20261021.ActualProductEndOneFormReadout
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (nu : ℕ) (z₀ : Circle)

/-- The original readout with only its scalar/time coordinate multiplied
by c. Spatial coordinates and their actual frames are unchanged. -/
def actualEndSignedTestReadout (c : ℝ) (side : Bool) (a : CovariantTensor E 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
      Completion.PositiveTime) : RealForm :=
  let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
  let v := actualOneFormCoordinates G nu z₀ side (p.1.val,p.2) hp E
    (oneFormLinear a (nativeProductEndPoint G side p))
  WithLp.toLp 2 (Fin.cases (c • v 0) (fun i => v i.succ))

theorem actualEndSignedTestReadout_zero (c : ℝ) (side : Bool)
    (a : CovariantTensor E 1)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
      Completion.PositiveTime) (ha : a (nativeProductEndPoint G side p) = 0) :
    actualEndSignedTestReadout E nu z₀ c side a p = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hl : oneFormLinear a (nativeProductEndPoint G side p) = 0 := by
    ext v
    rw [oneFormLinear_apply,ha]
    rfl
  apply PiLp.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change c • nativeProductEndHilbertFrame E side (p.1.val,p.2) _
      (oneFormLinear a (nativeProductEndPoint G side p) _) = 0
    rw [hl]
    simp
  · change nativeProductEndHilbertFrame E side (p.1.val,p.2) _
      (oneFormLinear a (nativeProductEndPoint G side p) _) = 0
    rw [hl]
    simp

/-- Compactness is supplied from an actual compact physical test support
inside this same original end, by the retained inverse end map. -/
theorem actualEndSignedTestReadout_hasCompactSupport (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (C : Set (ASDGeometry.Complement G)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen G side)
    (hsupp : ∀ q, q ∉ C → a q = 0) :
    HasCompactSupport (actualEndSignedTestReadout E nu z₀ c side a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have himg : IsCompact (nativeProductEndParameter G side anchor '' C) :=
    hC.image_of_continuousOn (fun q hq =>
      (nativeProductEndParameter_contMDiffAt G side anchor q (hCend hq)).continuousAt.continuousWithinAt)
  apply himg.of_isClosed_subset isClosed_closure
  apply closure_minimal _ himg.isClosed
  intro p hp
  have hn : nativeProductEndPoint G side p ∈ C := by
    by_contra hnot
    exact hp (actualEndSignedTestReadout_zero E nu z₀ c side a p
      (hsupp _ hnot))
  exact ⟨nativeProductEndPoint G side p,hn,nativeProductEndParameter_point G side anchor p⟩

variable (J : ASDAdjoint.Geometry E) (D : ASDGeometry.MetricData G)
  (hD : ASDGeometry.MetricConditions G nu D)

include hD in
theorem actualEndSignedTestReadout_contMDiff (c : ℝ) (side : Bool)
    (anchor : physicalEndOpen G side) (a : CovariantTensor E 1)
    (ha : letI := G.ambientCharts; letI := G.ambientManifold
      letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
      SmoothTensor AdjointModel a) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ,RealForm) ∞
      (actualEndSignedTestReadout E nu z₀ c side a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have hcoord (i : Fin 4) : ContMDiff Completion.ambientEndModel
      𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
          Completion.PositiveTime =>
        actualOneFormCoordinates G nu z₀ side (p.1.val,p.2)
          ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property) E
          (oneFormLinear a (nativeProductEndPoint G side p)) i) := by
    intro p
    let f := nativeProductEndPoint G side
    let e := actualParallelEndFrame G nu z₀ side anchor i
    have hf := nativeProductEndPoint_contMDiff G side p
    have he := actualParallelEndFrame_contMDiffAt G nu z₀ side anchor D hD i (f p)
      ⟨(p.1.val,p.2),rfl⟩
    have hc := nativeEndTensorCoefficient_along_contMDiffAt E J side a f
      (fun _ r => e (f r)) p ⟨(p.1.val,p.2),rfl⟩ ha hf
      (fun _ => he.comp p hf)
    apply hc.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro r
    have hp := (nativeOpenEnd_offAxis_iff G side (r.1.val,r.2)).mpr r.1.property
    change nativeProductEndHilbertFrame E side (r.1.val,r.2) hp
      (oneFormLinear a (f r) (actualProductEndFrame G nu z₀ side (r.1.val,r.2) hp i)) =
      nativeEndHilbertCoefficient E side (f r) (a (f r) (fun _ => e (f r)))
    have hv := actualParallelEndFrame_atPoint G nu z₀ side anchor r i
    rw [show e (f r) = actualProductEndFrame G nu z₀ side (r.1.val,r.2) hp i from hv]
    exact (congrArg (nativeProductEndHilbertFrame E side (r.1.val,r.2) hp)
      (oneFormLinear_apply a (f r) _)).trans
      (nativeEndHilbertCoefficient_product E side (r.1.val,r.2) hp _).symm
  have hconst : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞
      (fun _ : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side) ×
        Completion.PositiveTime => c) := contMDiff_const
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => SU2HilbertTrace.HilbertSU2)).symm.toContinuousLinearMap.contMDiff.comp
  apply contMDiff_pi_space.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hconst.smul (hcoord 0)
  · exact hcoord j.succ

#print axioms actualEndSignedTestReadout_hasCompactSupport
#print axioms actualEndSignedTestReadout_contMDiff
end KnotHolonomy.ContractRevision20261029.ActualEndSmoothTestReadout
end
