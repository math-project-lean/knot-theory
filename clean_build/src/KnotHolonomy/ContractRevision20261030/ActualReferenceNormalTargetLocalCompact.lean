import KnotHolonomy.ContractRevision20261030.ActualReferenceNormalTargetLocalH1
import KnotHolonomy.ContractRevision20261030.ActualH0CompactCoefficientMaps
import KnotHolonomy.ContractRevision20261030.ActualBoundaryLocalGraphRellich

/-!
SOURCE_ONLY: not elaborated or kernel checked.

The only compact-map direction needed for the actual annihilator. On
any complete subspace mapped boundedly into the SAME genuine target,
the actual original-core annihilator gives the local scalar compact
maps of its original rank-zero and rank-two H0 readouts. The actual
adjoint kernel supplies that annihilator condition by its already
proved core criterion; this is not a new final input obligation.

No global H1 norm, maximal-domain equality, or physical measure
replacement occurs. The existing same-value closed-graph/Rellich
receiver and original bounded cutoff maps are reused directly.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceNormalTargetLocalCompact
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeFourierRegularity NativeRellich
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029 ActualCanonicalCoverCutoff
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualAuxiliaryTargetZeroOrder
open ActualAuxiliaryTargetH0Linear ActualReferenceCorePhysicalPairing
open ActualReferenceNormalTargetLocalH1 ActualH0CompactCoefficientMaps ActualBoundaryLocalGraphRellich

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

include hS hphi in
theorem actualReferenceAnnihilatorNormal_local_compact_maps
    (q0 : ASDGeometry.Complement S.completion)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (V : X →L[ℝ] actualAuxiliaryTarget S)
    (hV : ∀ x, actualReferenceCoreOutputAnnihilator S D0 (V x)) :
    ActualH0NormalLocalCompact S hS 0 ((actualLowerTargetScalarH0Map S).comp V) ∧
      ActualH0NormalLocalCompact S hS 2 ((actualLowerTargetTwoH0Map S).comp V) := by
  have hlocal (s : Completion.Surface disk) (z0 : Model 4)
      (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
    exists_actualReferenceAnnihilatorNormalTargetLocalH1 S hS hphi q0 s z0
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
      (ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart)
      (fun _ hz => hz) hz0
  constructor
  · intro s z0 hz0
    obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := hlocal s z0 hz0
    refine ⟨Q,hQ,hzQ,hQU,?_⟩
    intro index out C hC hCQ
    obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
    exact exists_sameCutoffCompactMap
      (fun x : X => canonicalCoverScalarCoefficient S hS s 0 0
        (actualLowerTargetScalarH0 S (V x)) 0 index out)
      Q (fun x => (hgain D0 hD0 (V x) (hV x)).1 index out)
      psi hpsi hc hsub
      ((actualCoverCutoffMap S hS q0 s 0 0 0 index out psi hpsi hc (hsub.trans hQU)).comp
        ((actualLowerTargetScalarH0Map S).comp V))
      (fun x => actualCoverCutoffMap_ae S hS q0 s 0 0 0 index out psi hpsi hc
        (hsub.trans hQU) (actualLowerTargetScalarH0 S (V x))) C hC hone
  · intro s z0 hz0
    obtain ⟨Q,hQ,hzQ,hQU,hgain⟩ := hlocal s z0 hz0
    refine ⟨Q,hQ,hzQ,hQU,?_⟩
    intro index out C hC hCQ
    obtain ⟨psi,hpsi,hc,hsub,hone,_⟩ := nativeCompactCutoff_exists C Q hC hQ hCQ
    exact exists_sameCutoffCompactMap
      (fun x : X => canonicalCoverScalarCoefficient S hS s 2 0
        (actualLowerTargetTwoH0 S (V x)) 0 index out)
      Q (fun x => (hgain D0 hD0 (V x) (hV x)).2 index out)
      psi hpsi hc hsub
      ((actualCoverCutoffMap S hS q0 s 2 0 0 index out psi hpsi hc (hsub.trans hQU)).comp
        ((actualLowerTargetTwoH0Map S).comp V))
      (fun x => actualCoverCutoffMap_ae S hS q0 s 2 0 0 index out psi hpsi hc
        (hsub.trans hQU) (actualLowerTargetTwoH0 S (V x))) C hC hone

#print axioms actualReferenceAnnihilatorNormal_local_compact_maps
end KnotHolonomy.ContractRevision20261030.ActualReferenceNormalTargetLocalCompact
end
