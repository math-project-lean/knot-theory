import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
import KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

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
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise
open OriginalASDUnweightedEndpointBracketKeepsItsActualHighestBackgroundJet
open private exterior_read_vanishes from KnotHolonomy.ProofExecution20261113.OriginalOneCompactLiftWithEveryFiniteActualJetEntersTheOriginalCore

namespace KnotHolonomy.ProofExecution20261113.OriginalOneHigherUnweightedOutputKeepsEverySupportedBracketSlot

universe u

private theorem supported_read_indicator
    {P F : Type*} [MeasurableSpace P] [Zero F]
    {μ : Measure P} (V : Set P) (lo hi read : P → F)
    (hl : lo =ᵐ[μ] read) (hh : hi =ᵐ[μ] read)
    (hout : ∀ q ∉ V, read q = 0) :
    lo =ᵐ[μ] V.indicator hi := by
  filter_upwards [hl, hh] with q h₁ h₂
  by_cases h : q ∈ V
  · rw [Set.indicator_of_mem h, h₁, h₂]
  · rw [Set.indicator_of_notMem h, h₁, hout q h]

private theorem append_empty_single
    {F : Type*} [Zero F] (v : F) :
    Fin.append (0 : Fin 0 → F) ![v] = ![v] := by
  funext i
  change Fin 1 at i
  rw [Subsingleton.elim i 0]
  rfl

theorem one_higher_unweighted_output_keeps_every_supported_bracket_slot :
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
      let Y := X 1 (m+1)
      let Ah := X 1 m
      ∀ (b : Core 1 (m+2)) (Q : Set (Completion.Ambient disk)), IsCompact Q →
        (∀ q : P, q.val ∉ Q → b.val.val q = 0) →
        ∃ C : U →L[ℝ] Y, ∀ (z : U) (u : Core 0 (m+1)),
          z.val = coreJet 0 (m+1) u →
          ∃ c : Core 1 (m+1),
            (C z).val = coreJet 1 (m+1) c ∧
            (∀ (q : P) (v : Tan q), c.val.val q ![v] =
              originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v])) ∧
            (∀ q : P, q.val ∉ Q → c.val.val q = 0) ∧
            ∀ w : Ah,
              (∀ j : Fin (m+1), ⇑(w.val.ofLp j) =ᵐ[μ]
                CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
                  (fun _ => 1) c.val.val j.val) →
              ∀ j : Fin (m+1),
                let i : Fin (m+1+1) := j.castSucc
                let V : Set P := (fun q : P => q.val) ⁻¹' Q
                (fun q : P => w.val.ofLp j q) =ᵐ[μ]
                  V.indicator (fun q : P => (C z).val.ofLp i q) := by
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
  intro E J g Aref Dref μ ad Tan hGeom q₀ Jet Native Core coreJet X hX m hm U Y Ah b Q hQ hb
  obtain ⟨B, _block, hblock, hcore, _⟩ :=
    the_same_original_unweighted_endpoint_bracket_has_its_core_and_physical_values
      S hGeom q₀ X hX 0 1 (m+1) (m+2) (m+1) le_rfl
        (Nat.lt_succ_self (m+1)) (by omega)
  have hmem : coreJet 1 (m+2) b ∈ Native 1 (m+2) :=
    subset_closure (mem_range_self b)
  let y : X 1 (m+2) := ⟨coreJet 1 (m+2) b, by
    rwa [← hX 1 (m+2)] at hmem⟩
  let C : U →L[ℝ] Y := B.flip y
  refine ⟨C, ?_⟩
  intro z u hz
  obtain ⟨c, hc, hval⟩ := hcore u b z y hz rfl
  have hjet : (C z).val = coreJet 1 (m+1) c := hc
  have heval (q : P) (v : Tan q) :
      c.val.val q ![v] =
        originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v]) := by
    have he := hblock u.val.val b.val.val q (0 : Fin 0 → Tan q) ![v]
    rw [append_empty_single] at he
    rw [hval]
    exact he
  have hout (q : P) (hq : q.val ∉ Q) : c.val.val q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    let t := v 0
    have hv : v = ![t] := by
      funext i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      rfl
    rw [hv, heval, hb q hq]
    exact map_zero (originalAdjointCommutatorLinear (E.Fiber q) (u.val.val q 0))
  refine ⟨c, hjet, heval, hout, ?_⟩
  intro w hw j i V
  let read := CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
    (fun _ => 1) c.val.val j.val
  have hhigh : (fun q : P => (C z).val.ofLp i q) =ᵐ[μ] read := by
    rw [hjet]
    exact (c.val.property.2 i).coeFn_toLp
  have hzero : ∀ q ∉ V, read q = 0 := by
    intro q hq
    exact exterior_read_vanishes E J g Aref Dref 1 c.val.val
      c.val.property.1 Q hQ hout j.val q hq
  exact supported_read_indicator V _ _ read (hw j) hhigh hzero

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
      let Y := X 1 (m+1)
      let Ah := X 1 m
      ∀ (b : Core 1 (m+2)) (Q : Set (Completion.Ambient disk)), IsCompact Q →
        (∀ q : P, q.val ∉ Q → b.val.val q = 0) →
        ∃ C : U →L[ℝ] Y, ∀ (z : U) (u : Core 0 (m+1)),
          z.val = coreJet 0 (m+1) u →
          ∃ c : Core 1 (m+1),
            (C z).val = coreJet 1 (m+1) c ∧
            (∀ (q : P) (v : Tan q), c.val.val q ![v] =
              originalAdjointCommutator (E.Fiber q) (u.val.val q 0) (b.val.val q ![v])) ∧
            (∀ q : P, q.val ∉ Q → c.val.val q = 0) ∧
            ∀ w : Ah,
              (∀ j : Fin (m+1), ⇑(w.val.ofLp j) =ᵐ[μ]
                CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
                  (fun _ => 1) c.val.val j.val) →
              ∀ j : Fin (m+1),
                let i : Fin (m+1+1) := j.castSucc
                let V : Set P := (fun q : P => q.val) ⁻¹' Q
                (fun q : P => w.val.ofLp j q) =ᵐ[μ]
                  V.indicator (fun q : P => (C z).val.ofLp i q) := one_higher_unweighted_output_keeps_every_supported_bracket_slot.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneHigherUnweightedOutputKeepsEverySupportedBracketSlot
