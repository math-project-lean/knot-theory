import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryNative001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryGauge001
import KnotHolonomy.ContractRevision20261109.SourceCirclePowerWinding
import KnotHolonomy.ContractRevision20261109.SourceSubgroupCoverMonodromy
import KnotHolonomy.ContractRevision20261109.SourceCoveringLoopCriterion

/-!
A SINGLE continuous lift of the literal fixed-ball n-fold normal cover,
restricted to the SAME original incoming unknot complement, into the SAME
actual subgroup quotient cover. The loop obstruction is discharged from
the exact frozen-meridian n-power readback and the retained genuine unknot
fundamental group. No cut, angular slit, or lift supplier is assumed.

The actual original parallel gauge is then pulled back on that whole
punctured boundary. Full-axis smoothness and positive deck compatibility
must still be proved on the original regular gauge, not inferred merely
from single-valuedness.
DRAFT_UNCOMPILED: same-source build and recursive owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff unitInterval Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeBoundaryLift001
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts ASDCharacteristicNumbers
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ContractRevision20261031 NativeActualMeridianFrozenTransport ActualKnotComplementPaths
open ActualBoundaryEndpointHomotopyGrid
open KnotHolonomy.ContractRevision20261109 SourceUnknotMeridianGenerator
open SourceCirclePowerWinding SourceSubgroupCovering SourceSubgroupCoverMonodromy SourceCoveringLoopCriterion
open SourceActualTwoCapUniversalGauge SourceActualIncomingBoundaryGauge001
open SourceActualBoundaryScalarEndpoint
open SourceActualIncomingBoundaryNative001
open TauCeti TauCeti.UniversalCover

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The retained frozen-circle class, literally the original peripheral loop. -/
theorem actualIncomingFrozenCircle_pi1 :
    FundamentalGroup.map (nativeFrozenMeridianCircle unknotRepresentative) 1 positiveClass =
      complementMeridian unknotRepresentative := by
  have hp : positiveLoop.map (nativeFrozenMeridianCircle unknotRepresentative).continuous =
      complementMeridianLoop unknotRepresentative := by
    apply Path.ext
    funext t
    rfl
  change Path.Homotopic.Quotient.mk
    (positiveLoop.map (nativeFrozenMeridianCircle unknotRepresentative).continuous) =
      Path.Homotopic.Quotient.mk (complementMeridianLoop unknotRepresentative)
  rw [hp]

def actualIncomingNativeBoundaryPi1 (n : ℕ) :
    FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase →*
      FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase :=
  FundamentalGroup.mapOfEq (incomingNativeBoundaryMap n) (incomingNativeBoundaryMap_frozen_base n)

/-- Positive angular degree +n in the actual frozen group. -/
theorem actualIncomingNativeBoundaryPi1_meridian (n : ℕ) :
    actualIncomingNativeBoundaryPi1 n (complementMeridian unknotRepresentative) =
      (complementMeridian unknotRepresentative)^n := by
  let mu := nativeFrozenMeridianCircle unknotRepresentative
  have hcomp : (incomingNativeBoundaryMap n).comp mu=mu.comp (circlePower n) := by
    apply ContinuousMap.ext
    intro z
    exact incomingNativeBoundaryMap_frozen_meridian n z
  have hc := FundamentalGroup.mapOfEq_comp (incomingNativeBoundaryMap n) mu
    (rfl : mu 1=incomingBoundaryBase) (incomingNativeBoundaryMap_frozen_base n) positiveClass
  rw [FundamentalGroup.mapOfEq_rfl,actualIncomingFrozenCircle_pi1] at hc
  have hp := FundamentalGroup.mapOfEq_comp mu (circlePower n) (circlePower_one n)
    (rfl : mu 1=incomingBoundaryBase) positiveClass
  have hn : circlePowerPi1 n positiveClass=positiveClass^n := by
    apply circlePi1EquivInt.injective
    rw [circlePowerPi1_winding,map_pow]
  change FundamentalGroup.mapOfEq mu rfl (circlePowerPi1 n positiveClass)=_ at hp
  rw [hn,FundamentalGroup.mapOfEq_rfl,map_pow,actualIncomingFrozenCircle_pi1] at hp
  exact hc.trans ((FundamentalGroup.mapOfEq_congr hcomp _ _ positiveClass).trans hp.symm)

theorem actualIncomingNativeBoundaryPi1_range (n : ℕ) :
    (actualIncomingNativeBoundaryPi1 n).range ≤ incomingMeridianSubgroup n := by
  rintro g ⟨h,rfl⟩
  obtain ⟨k,rfl⟩ := incoming_frozen_meridian_generates h
  rw [map_zpow,actualIncomingNativeBoundaryPi1_meridian]
  exact ⟨k,rfl⟩

def actualIncomingBoundaryBaseFiber (n : ℕ) :
    (actualIncomingBoundaryProjection n) ⁻¹' {incomingBoundaryBase} :=
  ⟨actualIncomingBoundaryBasepoint n,actualIncomingBoundaryBasepoint_projection n⟩

/-- Closing of actual quotient lifts is computed from the literal subgroup. -/
theorem actualIncomingBoundary_monodromy_base_fixed_iff (n : ℕ)
    (g : FundamentalGroup (Complement unknotRepresentative) incomingBoundaryBase) :
    (actualIncomingBoundaryProjection_isCovering n).monodromy g.toPath
        (actualIncomingBoundaryBaseFiber n)=actualIncomingBoundaryBaseFiber n ↔
      g ∈ incomingMeridianSubgroup n := by
  letI := actualBoundary_stronglyLocallyContractible unknotRepresentative 1
  have hm := subgroupProjection_monodromy_basepoint incomingBoundaryBase (incomingMeridianSubgroup n) g
  rw [basepointLift_coe] at hm
  have hm' : ((actualIncomingBoundaryProjection_isCovering n).monodromy g.toPath
      (actualIncomingBoundaryBaseFiber n)).val = actualIncomingBoundaryQuotient n
        (g⁻¹ • mk incomingBoundaryBase (Path.Homotopic.Quotient.refl incomingBoundaryBase)) := hm
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    rw [hm'] at hv
    have hi : g⁻¹ ∈ incomingMeridianSubgroup n :=
      (TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff
        (incomingMeridianSubgroup n) g⁻¹
        (mk incomingBoundaryBase (Path.Homotopic.Quotient.refl incomingBoundaryBase))).mp hv
    exact (incomingMeridianSubgroup n).inv_mem_iff.mp hi
  · intro hg
    apply Subtype.ext
    rw [hm']
    exact (TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff
      (incomingMeridianSubgroup n) g⁻¹
      (mk incomingBoundaryBase (Path.Homotopic.Quotient.refl incomingBoundaryBase))).mpr
        ((incomingMeridianSubgroup n).inv_mem hg)

theorem actualIncomingBoundaryProjection_pi1_range (n : ℕ) :
    (FundamentalGroup.mapOfEq (actualIncomingBoundaryProjection n)
      (actualIncomingBoundaryBasepoint_projection n)).range = incomingMeridianSubgroup n := by
  ext g
  exact (loop_mem_projection_range_iff (actualIncomingBoundaryProjection_isCovering n)
    incomingBoundaryBase (actualIncomingBoundaryBaseFiber n) g).trans
      (actualIncomingBoundary_monodromy_base_fixed_iff n g)

/-- The familiar covering criterion with an explicitly named common base.
It is used immediately below with the actual proved n-power range. -/
private theorem existsUnique_lift_of_same_based_range
    {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} (hp : IsCoveringMap p) (f : C(A,X)) (a : A) (e : E) (b : X)
    (hf : f a=b) (he : p e=b)
    (hr : (FundamentalGroup.mapOfEq f hf).range ≤
      (FundamentalGroup.mapOfEq ⟨p,hp.continuous⟩ he).range) :
    ∃! F : C(A,E), F a=e ∧ p ∘ F=f := by
  subst b
  rw [FundamentalGroup.mapOfEq_rfl] at hr
  exact hp.existsUnique_continuousMap_lifts_of_range_le he hr

theorem actualIncomingNativeBoundaryLift_existsUnique (n : ℕ) :
    ∃! F : C(Complement unknotRepresentative,ActualIncomingBoundaryCover n),
      F incomingBoundaryBase=actualIncomingBoundaryBasepoint n ∧
      actualIncomingBoundaryProjection n ∘ F=incomingNativeBoundaryMap n := by
  letI := actualComplement_pathConnected unknotRepresentative
  letI := actualBoundary_stronglyLocallyContractible unknotRepresentative 1
  apply existsUnique_lift_of_same_based_range (actualIncomingBoundaryProjection_isCovering n)
    (incomingNativeBoundaryMap n) incomingBoundaryBase (actualIncomingBoundaryBasepoint n) incomingBoundaryBase
    (incomingNativeBoundaryMap_frozen_base n) (actualIncomingBoundaryBasepoint_projection n)
  change (actualIncomingNativeBoundaryPi1 n).range ≤
    (FundamentalGroup.mapOfEq (actualIncomingBoundaryProjection n)
      (actualIncomingBoundaryBasepoint_projection n)).range
  rw [actualIncomingBoundaryProjection_pi1_range]
  exact actualIncomingNativeBoundaryPi1_range n

def actualIncomingNativeBoundaryLift (n : ℕ) :
    C(Complement unknotRepresentative,ActualIncomingBoundaryCover n) :=
  Classical.choose (actualIncomingNativeBoundaryLift_existsUnique n)

theorem actualIncomingNativeBoundaryLift_basepoint (n : ℕ) :
    actualIncomingNativeBoundaryLift n incomingBoundaryBase=actualIncomingBoundaryBasepoint n :=
  (Classical.choose_spec (actualIncomingNativeBoundaryLift_existsUnique n)).1.1

theorem actualIncomingNativeBoundaryLift_projection (n : ℕ) (q : Complement unknotRepresentative) :
    actualIncomingBoundaryProjection n (actualIncomingNativeBoundaryLift n q)=incomingNativeBoundaryMap n q :=
  congrFun (Classical.choose_spec (actualIncomingNativeBoundaryLift_existsUnique n)).1.2 q

theorem actualIncomingNativeBoundaryLift_unique (n : ℕ)
    (F : C(Complement unknotRepresentative,ActualIncomingBoundaryCover n))
    (hb : F incomingBoundaryBase=actualIncomingBoundaryBasepoint n)
    (hp : actualIncomingBoundaryProjection n ∘ F=incomingNativeBoundaryMap n) :
    F=actualIncomingNativeBoundaryLift n :=
  (Classical.choose_spec (actualIncomingNativeBoundaryLift_existsUnique n)).2 F ⟨hb,hp⟩

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (hAb : AbelianBoundary S)

def actualIncomingNativeBoundaryGauge (q : Complement unknotRepresentative) : SU2 :=
  actualIncomingBoundaryGauge S hS anchor hR hAb (actualIncomingNativeBoundaryLift nu q)

theorem actualIncomingNativeBoundaryGauge_continuous :
    Continuous (actualIncomingNativeBoundaryGauge S hS anchor hR hAb) :=
  (actualIncomingBoundaryGauge_continuous S hS anchor hR hAb).comp
    (actualIncomingNativeBoundaryLift nu).continuous

/-- Local phase readback belongs to one genuine whole punctured-boundary
gauge, without independently selecting angular phases or transition data. -/
theorem exists_actualIncomingNativeBoundaryGauge_local_readback (q : Complement unknotRepresentative) :
    ∃ c : ℝ, ∃ W : Set (Complement unknotRepresentative), IsOpen W ∧ q∈W ∧
      ∀ r∈W, actualIncomingNativeBoundaryGauge S hS anchor hR hAb r =
        actualBoundaryLocalParallelGauge S hS anchor false hAb
          (incomingNativeBoundaryMap nu q) c (incomingNativeBoundaryMap nu r) := by
  obtain ⟨c,V,hV,hq,hlocal⟩ := exists_actualIncomingBoundaryGauge_local_readback
    S hS anchor hR hAb (actualIncomingNativeBoundaryLift nu q)
  refine ⟨c,(actualIncomingNativeBoundaryLift nu) ⁻¹' V,
    hV.preimage (actualIncomingNativeBoundaryLift nu).continuous,hq,?_⟩
  intro r hr
  have h := hlocal (actualIncomingNativeBoundaryLift nu r) hr
  rw [actualIncomingNativeBoundaryLift_projection,actualIncomingNativeBoundaryLift_projection] at h
  exact h

theorem actualIncomingNativeBoundaryGauge_matrix_smooth :
    ContMDiff (𝓡 3) 𝓘(ℝ,Matrix2) ∞
      (fun q => (actualIncomingNativeBoundaryGauge S hS anchor hR hAb q : Matrix2)) := by
  intro q
  obtain ⟨c,W,hW,hq,hread⟩ := exists_actualIncomingNativeBoundaryGauge_local_readback
    S hS anchor hR hAb q
  have he : actualIncomingNativeBoundaryGauge S hS anchor hR hAb =ᶠ[𝓝 q]
      (fun r => actualBoundaryLocalParallelGauge S hS anchor false hAb
        (incomingNativeBoundaryMap nu q) c (incomingNativeBoundaryMap nu r)) := by
    filter_upwards [hW.mem_nhds hq] with r hr
    exact hread r hr
  have hg := actualBoundaryLocalParallelGauge_smooth S hS anchor false hAb
    (incomingNativeBoundaryMap nu q) c (incomingNativeBoundaryMap nu q)
    (actualBoundaryLocalPhaseData S hS anchor false hAb (incomingNativeBoundaryMap nu q)).center_mem
  exact (hg.comp q (incomingNativeBoundaryMap_smooth nu q)).congr_of_eventuallyEq
    (he.mono (fun r hr => congrArg (fun g : SU2 => (g : Matrix2)) hr))

/-- The single whole-punctured-boundary lift solves the actual original
pulled-back full matrix equation in every tangent direction. -/
theorem actualIncomingNativeBoundaryGauge_parallel (q : Complement unknotRepresentative)
    (v : TangentSpace (𝓡 3) q) :
    mvfderiv (𝓡 3)
        (fun r => (actualIncomingNativeBoundaryGauge S hS anchor hR hAb r : Matrix2)) q v +
      (S.boundary false).val (incomingNativeBoundaryMap nu q)
        (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap nu) q v) *
        (actualIncomingNativeBoundaryGauge S hS anchor hR hAb q : Matrix2) = 0 := by
  obtain ⟨c,W,hW,hq,hread⟩ := exists_actualIncomingNativeBoundaryGauge_local_readback
    S hS anchor hR hAb q
  let g := actualBoundaryLocalParallelGauge S hS anchor false hAb (incomingNativeBoundaryMap nu q) c
  have he : actualIncomingNativeBoundaryGauge S hS anchor hR hAb =ᶠ[𝓝 q]
      (fun r => g (incomingNativeBoundaryMap nu r)) := by
    filter_upwards [hW.mem_nhds hq] with r hr
    exact hread r hr
  have hp := (actualBoundaryLocalPhaseData S hS anchor false hAb (incomingNativeBoundaryMap nu q)).center_mem
  have hg := (actualBoundaryLocalParallelGauge_smooth S hS anchor false hAb
    (incomingNativeBoundaryMap nu q) c (incomingNativeBoundaryMap nu q) hp).mdifferentiableAt (by simp)
  have hf := (incomingNativeBoundaryMap_smooth nu q).mdifferentiableAt (by simp)
  have heM : (fun r => (actualIncomingNativeBoundaryGauge S hS anchor hR hAb r : Matrix2))
      =ᶠ[𝓝 q] (fun r => (g (incomingNativeBoundaryMap nu r) : Matrix2)) :=
    he.mono (fun r hr => congrArg (fun a : SU2 => (a : Matrix2)) hr)
  have hd : mvfderiv (𝓡 3)
      (fun r => (actualIncomingNativeBoundaryGauge S hS anchor hR hAb r : Matrix2)) q =
        mvfderiv (𝓡 3) (fun r => (g (incomingNativeBoundaryMap nu r) : Matrix2)) q := by
    unfold mvfderiv
    rw [heM.mfderiv_eq]
    ext w
    rfl
  have hc := mvfderiv_comp_apply_of_eq q hg hf rfl v
  have hval := congrArg (fun a : SU2 => (a : Matrix2)) he.eq_of_nhds
  have hP := actualBoundaryLocalParallelGauge_parallel S hS anchor false hAb
    (incomingNativeBoundaryMap nu q) c (incomingNativeBoundaryMap nu q) hp
    (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap nu) q v)
  rw [hd,hval]
  exact (congrArg (fun D : Matrix2 => D + (S.boundary false).val (incomingNativeBoundaryMap nu q)
    (mfderiv (𝓡 3) (𝓡 3) (incomingNativeBoundaryMap nu) q v)*
      (g (incomingNativeBoundaryMap nu q) : Matrix2)) hc).trans hP

#print axioms actualIncomingNativeBoundaryPi1_meridian
#print axioms actualIncomingBoundaryProjection_pi1_range
#print axioms actualIncomingNativeBoundaryLift_existsUnique
#print axioms actualIncomingNativeBoundaryLift_projection
#print axioms exists_actualIncomingNativeBoundaryGauge_local_readback
#print axioms actualIncomingNativeBoundaryGauge_parallel
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeBoundaryLift001
