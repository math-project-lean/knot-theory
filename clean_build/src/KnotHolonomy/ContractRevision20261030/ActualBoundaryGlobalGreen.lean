import KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail
import KnotHolonomy.ContractRevision20261030.ActualFinitePhysicalGreenGluing
import KnotHolonomy.ContractRevision20261030.ActualNormalAmbientGreen
import KnotHolonomy.ContractRevision20261030.ActualOrdinaryAmbientGreen

/-!
ACTUAL normal and ordinary Green callers glued on the SAME original
ambient compact end band and integrated with the SAME physical measure.
All local neighborhoods are chosen from the original geometry before
either maximal pair or any scalar test is supplied.  The finite family
is obtained from the already constructed actual orbifold partition.

No unproved Green, domain equality, gap, regularity or compactness premise
is added.  This file can be counted only after its actual normal/ordinary
imports and its own matching kernel-on receipt have passed.
SOURCE ONLY until a matching kernel-on verification receipt is available.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryGlobalGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
open KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail
open KnotHolonomy.ContractRevision20261030.ActualFiniteOrbifoldPartition
open KnotHolonomy.ContractRevision20261030.ActualFinitePhysicalGreenGluing
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
open KnotHolonomy.ContractRevision20261030.ActualNormalAmbientGreen
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryAmbientGreen

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The literal common conclusion of the already proved local callers.
This is a bookkeeping predicate, constructed below for actual points. -/
def ActualAmbientGreenPatch (W : Set (Completion.Ambient disk)) : Prop :=
  ∀ (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
    (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
    (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
    (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
    tsupport chi ⊆ Ioi (1 : ℝ) →
    ∀ f : Completion.Ambient disk → ℝ, AmbientOrbifoldSmooth S.bundle S.atlas f →
      HasCompactSupport f → tsupport f ⊆ W →
      Integrable (fun q => f q.val * actualBoundaryPhysicalGreenDifference S circle0 side anchor
        u w v y chi chiTime chi chiTime q) S.measure ∧
      Integrable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
        (fun q => f q.val)) S.measure ∧
      (∫ q, f q.val * actualBoundaryPhysicalGreenDifference S circle0 side anchor
        u w v y chi chiTime chi chiTime q ∂S.measure) =
      -(∫ q, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
        (fun q => f q.val) q ∂S.measure)

/-- Axis and ordinary points of the SAME ambient end tail both possess
the SAME common physical Green conclusion.  Geometry is chosen first. -/
theorem exists_actualAmbientTwoMaximalGreenPatch
    (p : Completion.Ambient disk) (hp : p ∈ actualAmbientEndTail S.completion side) :
    ∃ W : Set (Completion.Ambient disk), IsOpen W ∧ p ∈ W ∧
      ActualAmbientGreenPatch S hS circle0 side anchor W := by
  by_cases haxis : p ∈ range (Completion.surfaceMap disk)
  · obtain ⟨s, rfl⟩ := haxis
    exact exists_actualNormalTwoMaximal_ambientGreen S hS circle0 side anchor s hp
  · let q : ASDGeometry.Complement S.completion := ⟨p,haxis⟩
    have hq : q ∈ actualPhysicalTailSet S side :=
      (mem_actualAmbientEndTail_iff S side q).mp hp
    obtain ⟨W,hW,hqW,_,_,hlocal⟩ :=
      exists_actualOrdinaryTwoMaximal_ambientGreen S hS circle0 side anchor q hq
    exact ⟨W,hW,hqW,hlocal⟩

/-- The actual maximal Green difference has zero integral in S.measure.
The only hypotheses are the original two maximal graph pairs and the
original compact time cutoff data.  All spatial localization is supplied
by the actual geometry and actual normal/ordinary local Green results. -/
theorem actualBoundaryTwoMaximal_globalGreen
    (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hcchi : HasCompactSupport chi)
    (huw : (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hvy : (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
      (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph)
    (hschi : tsupport chi ⊆ Ioi (1 : ℝ)) :
    (∫ q, actualBoundaryPhysicalGreenDifference S circle0 side anchor
      u w v y chi chiTime chi chiTime q ∂S.measure) = 0 := by
  classical
  letI := S.completion.ambientT2
  obtain ⟨C,hC,hcontain,hCtail,_⟩ :=
    exists_actualCompactCutoffAmbientEndBand S side chi hcchi hschi
  have hchoose (p : Completion.Ambient disk) :
      ∃ W : Set (Completion.Ambient disk), IsOpen W ∧ p ∈ W ∧
        (p ∈ C → ActualAmbientGreenPatch S hS circle0 side anchor W) ∧
        (p ∉ C → W ⊆ Cᶜ) := by
    by_cases hp : p ∈ C
    · obtain ⟨W,hW,hpW,hlocal⟩ :=
        exists_actualAmbientTwoMaximalGreenPatch S hS circle0 side anchor p (hCtail hp)
      exact ⟨W,hW,hpW,fun _ => hlocal,fun hn => (hn hp).elim⟩
    · exact ⟨Cᶜ,hC.isClosed.isOpen_compl,hp,fun hn => (hp hn).elim,fun _ => Subset.rfl⟩
  choose U hUopen hUmem hUpatch hUoff using hchoose
  have hUnhds (p : Completion.Ambient disk) : U p ∈ 𝓝 p :=
    (hUopen p).mem_nhds (hUmem p)
  obtain ⟨ι,c,rho,I,V,hV,hCV,hmeet,hsub,hcompact,hsmooth,hone⟩ :=
    exists_actualFiniteOrbifoldPartition S.bundle S.atlas U hUnhds C hC
  apply actualBoundaryPhysicalGreen_finite_glue S hS circle0 side anchor I
    (fun i p => rho i p) hsmooth C V hCV hV hone u w v y chi chiTime hcontain
  intro i hi
  have hci : c i ∈ C := by
    by_contra hn
    obtain ⟨p,hprho,hpC⟩ := hmeet i hi
    exact (hUoff (c i) hn (hsub i hi hprho)) hpC
  exact (hUpatch (c i) hci) u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi
    (rho i) (hsmooth i hi) (hcompact i hi) (hsub i hi)

#print axioms exists_actualAmbientTwoMaximalGreenPatch
#print axioms actualBoundaryTwoMaximal_globalGreen
end KnotHolonomy.ContractRevision20261030.ActualBoundaryGlobalGreen
end
