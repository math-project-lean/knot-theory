import KnotHolonomy.ProofExecution20261113.OriginalOneHigherUnweightedOutputKeepsEverySupportedBracketSlot
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedPhysicalBracketColumnIsCompactOnTheAugmentedGaugeSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 470000000
set_option maxRecDepth 131000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalOneHigherUnweightedOutputKeepsEverySupportedBracketSlot
open OriginalOneFixedPhysicalBracketColumnIsCompactOnTheAugmentedGaugeSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalOneCoreColumnIdentitySufficesForCompactnessOfThePhysicalBracket

universe u

theorem one_core_column_identity_suffices_for_compactness_of_the_physical_bracket :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let Tan := TangentSpace (𝓡 4) (M := P)
  S.GeometryConditions →
  P →
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (_hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    ∀ m : ℕ, 4 ≤ m →
      let U := X 0 (m+1)
      let Ah := X 1 m
      ∀ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
        Dense {x : Ah | ∃ (b : Core 1 (m+2)) (Q : Set (Completion.Ambient disk)),
          IsCompact Q ∧ (∀ q : P, q.val ∉ Q → b.val.val q = 0) ∧
          ∀ (z : U) (u : Core 0 (m+1)), z.val = coreJet 0 (m+1) u →
          ∀ c : Core 1 (m+1),
            (∀ (q : P) (v : Tan q), c.val.val q ![v] =
              originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v])) →
            ∀ j : Fin (m+1), ⇑((bracket (z, 0) x).val.ofLp j) =ᵐ[μ]
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
                (fun _ => 1) c.val.val j.val} →
        ∀ x : Ah, IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom q₀ Jet Native Core coreJet X hX m hm U Ah bracket hd
  let D : Set U := {z | ∃ u : Core 0 (m+1), z.val = coreJet 0 (m+1) u}
  have hD : Dense D := by
    intro z
    apply closure_subtype.mpr
    have hsub : range (coreJet 0 (m+1)) ⊆
        (Subtype.val : U → Jet 0 (m+1)) '' D := by
      rintro _ ⟨u, rfl⟩
      have hu : coreJet 0 (m+1) u ∈ Native 0 (m+1) :=
        subset_closure (mem_range_self u)
      rw [← hX 0 (m+1)] at hu
      exact ⟨⟨coreJet 0 (m+1) u, hu⟩, ⟨u, rfl⟩, rfl⟩
    apply closure_mono hsub
    change z.val ∈ Native 0 (m+1)
    rw [← hX 0 (m+1)]
    exact z.property
  let U' : Type u := ULift.{u} U
  let e : U' ≃L[ℝ] U := ContinuousLinearEquiv.ulift
  let D' : Set U' := e ⁻¹' D
  have hD' : Dense D' := hD.preimage e.toHomeomorph.isOpenMap
  let down : U' × ℝ →L[ℝ] U × ℝ :=
    e.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let up : U × ℝ →L[ℝ] U' × ℝ :=
    e.symm.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
  let bracket' : (U' × ℝ) →L[ℝ] Ah →L[ℝ] Ah := bracket.comp down
  have hcompact : ∀ x : Ah, IsCompactOperator (fun ξ : U' × ℝ => bracket' ξ x) := by
    refine one_fixed_physical_bracket_column_is_compact_on_the_augmented_gauge_space
      S hGeom m (X 1) (hX 1) U' D' hD' bracket' ?_
    refine hd.mono ?_
    intro x hx
    obtain ⟨b, Q, hQ, hb, hrow⟩ := hx
    obtain ⟨C, hC⟩ := one_higher_unweighted_output_keeps_every_supported_bracket_slot
      S hGeom q₀ X hX m hm b Q hQ hb
    refine ⟨Q, hQ, C.comp e.toContinuousLinearMap, ?_⟩
    intro z hz
    have hzD : e z ∈ D := hz
    obtain ⟨u, hu⟩ := hzD
    obtain ⟨c, _, hcomm, _, hread⟩ := hC (e z) u hu
    exact hread (bracket (e z, 0) x) (hrow (e z) u hu c hcomm)
  intro x
  have heq : (fun ξ : U × ℝ => bracket ξ x) =
      (fun ξ : U' × ℝ => bracket' ξ x) ∘ up := by
    funext ξ
    change bracket ξ x = bracket (e (e.symm ξ.1), ξ.2) x
    rw [e.apply_symm_apply]
  rw [heq]
  exact (hcompact x).comp_clm up

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let Tan := TangentSpace (𝓡 4) (M := P)
  S.GeometryConditions →
  P →
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (_hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    ∀ m : ℕ, 4 ≤ m →
      let U := X 0 (m+1)
      let Ah := X 1 m
      ∀ bracket : (U × ℝ) →L[ℝ] Ah →L[ℝ] Ah,
        Dense {x : Ah | ∃ (b : Core 1 (m+2)) (Q : Set (Completion.Ambient disk)),
          IsCompact Q ∧ (∀ q : P, q.val ∉ Q → b.val.val q = 0) ∧
          ∀ (z : U) (u : Core 0 (m+1)), z.val = coreJet 0 (m+1) u →
          ∀ c : Core 1 (m+1),
            (∀ (q : P) (v : Tan q), c.val.val q ![v] =
              originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v])) →
            ∀ j : Fin (m+1), ⇑((bracket (z, 0) x).val.ofLp j) =ᵐ[μ]
              CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
                (fun _ => 1) c.val.val j.val} →
        ∀ x : Ah, IsCompactOperator (fun ξ : U × ℝ => bracket ξ x) := one_core_column_identity_suffices_for_compactness_of_the_physical_bracket.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneCoreColumnIdentitySufficesForCompactnessOfThePhysicalBracket
