import KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalGreen
import KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition

/-! The ordinary local Green identity on an actual ambient neighborhood.
Compact support on the complement is derived from the original compact
ambient support, whose ordinary neighborhood lies off the singular set.
The neighborhood is chosen before both boundary fields and all cutoffs. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryAmbientGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeCovariantCalculus NativeFredholm PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalGreen
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem exists_actualOrdinaryTwoMaximal_ambientGreen
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ W : Set (Completion.Ambient disk), IsOpen W ∧ q.val ∈ W ∧
      W ⊆ S.completion.complementOpen ∧
      W ⊆ (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) ''
        actualPhysicalTailSet S side ∧
      ∀ (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (f : Completion.Ambient disk → ℝ), AmbientOrbifoldSmooth S.bundle S.atlas f →
          HasCompactSupport f → tsupport f ⊆ W →
          Integrable (fun x => f x.val *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime x)
            S.measure ∧
          Integrable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
            (fun x => f x.val)) S.measure ∧
          (∫ x, f x.val *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime x
              ∂S.measure) =
            -(∫ x, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
              (fun x => f x.val) x ∂S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨U,hU,hqU,hUc,hUtail,hlocal⟩ :=
    exists_actualOrdinaryTwoMaximal_physicalGreen S hS circle0 side anchor q hqtail
  let V := (extChartAt (𝓡 4) q).source ∩ (extChartAt (𝓡 4) q) ⁻¹' U
  let W := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk) '' V
  have hV : IsOpen V := (continuousOn_extChartAt (I := 𝓡 4) q).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := 𝓡 4) q) hU
  have hW : IsOpen W := S.completion.complementOpen.isOpen.isOpenMap_subtype_val V hV
  have hVsub : V ⊆ (extChartAt (𝓡 4) q).symm '' U := by
    intro x hx
    exact ⟨extChartAt (𝓡 4) q x,hx.2,(extChartAt (𝓡 4) q).left_inv hx.1⟩
  refine ⟨W,hW,⟨q,⟨mem_extChartAt_source q,hqU⟩,rfl⟩,?_,?_,?_⟩
  · rintro p ⟨x,hx,rfl⟩
    exact x.property
  · rintro p ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := hVsub hx
    exact ⟨x,he ▸ hUtail z hz,rfl⟩
  · intro u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi f hf hcf hsf
    have hpre := tsupport_comp_subset_preimage f
      (f := (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient disk))
      continuous_subtype_val
    have hcompact : IsCompact ((Subtype.val : ASDGeometry.Complement S.completion →
        Completion.Ambient disk) ⁻¹' tsupport f) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcf
        (fun p hp => by obtain ⟨x,hx,he⟩ := hsf hp; exact ⟨x,he⟩)
    have hcphys : HasCompactSupport (fun x : ASDGeometry.Complement S.completion => f x.val) :=
      hcompact.of_isClosed_subset (isClosed_tsupport _) hpre
    have hsphys : tsupport (fun x : ASDGeometry.Complement S.completion => f x.val) ⊆
        (extChartAt (𝓡 4) q).symm '' U := by
      intro x hx
      obtain ⟨z,hz,he⟩ := hsf (hpre hx)
      have he' : z=x := Subtype.val_injective he
      exact hVsub (he' ▸ hz)
    exact hlocal u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi
      (fun x => f x.val) (hf.1.comp (actualComplement_inclusion_contMDiff S.completion)) hcphys hsphys

#print axioms exists_actualOrdinaryTwoMaximal_ambientGreen
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryAmbientGreen
end
