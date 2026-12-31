import KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle
import KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
import KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ProofExecution20261113.OriginalIncomingUnknotComplementHasItsLiteralDiskAndPositiveCircle

namespace KnotHolonomy.ProofExecution20261113.OriginalIncomingPositiveMeridianGeneratesTheActualComplementGroup

universe u

theorem the_actual_positive_meridian_generates_the_incoming_group_and_controls_all_intertwiners :
  let U : Representative := unknotRepresentative
  ∀ (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius U) (s : Circle),
    let x := meridianCurve U r hr hrR s 0
    let μ := FundamentalGroup.fromPath ⟦positiveNormalMeridianLoop U r hr hrR s⟧
    ∃ e : FundamentalGroup (Complement U) x ≃* Multiplicative ℤ,
      e μ = Multiplicative.ofAdd (1 : ℤ) ∧
      (∀ γ, γ = μ ^ (Multiplicative.toAdd (e γ))) ∧
      (∀ γ, ∃! k : ℤ, γ = μ ^ k) ∧
      ∀ (G : Type u) [Group G]
        (ρ σ : FundamentalGroup (Complement U) x →* G),
        (∀ γ, ρ γ = (ρ μ) ^ (Multiplicative.toAdd (e γ))) ∧
        (ρ = σ ↔ ρ μ = σ μ) ∧
        ∀ g : G, (∀ γ, ρ γ * g = g * σ γ) ↔ ρ μ * g = g * σ μ := by
  intro U r hr hrR s x μ
  obtain ⟨h, _, _, hLoop⟩ :=
    the_original_incoming_complement_is_the_open_disk_times_its_actual_meridian_phase
  let D := ↥(Metric.ball (0 : ℂ) 1)
  let _ : ContractibleSpace D :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨shrink⟩ := ContractibleSpace.hequiv_unit D
  let forgetDisk : ContinuousMap.HomotopyEquiv (D × Circle) Circle :=
    (shrink.prodCongr (ContinuousMap.HomotopyEquiv.refl Circle)).trans
      (Homeomorph.uniqueProd Unit Circle).toHomotopyEquiv
  let basePhase : Circle := (h x).2
  let normalize : ContinuousMap.HomotopyEquiv (Complement U) Circle :=
    (h.toHomotopyEquiv.trans forgetDisk).trans
      (Homeomorph.mulLeft basePhase⁻¹).toHomotopyEquiv
  have normalize_apply (p : Complement U) :
      normalize.toFun p = basePhase⁻¹ * (h p).2 := rfl
  have hBase : normalize.toFun x = 1 := by
    rw [normalize_apply]
    exact inv_mul_cancel basePhase
  let eRaw : FundamentalGroup (Complement U) x ≃* FundamentalGroup Circle (normalize.toFun x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv normalize).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk x)
  let eShift : FundamentalGroup Circle (normalize.toFun x) ≃* FundamentalGroup Circle 1 :=
    (CategoryTheory.eqToIso (congrArg FundamentalGroupoid.mk hBase)).conj
  let eCircle : FundamentalGroup (Complement U) x ≃* FundamentalGroup Circle 1 :=
    eRaw.trans eShift
  let e := eCircle.trans circlePi1EquivInt
  let m : Path x x := positiveNormalMeridianLoop U r hr hrR s
  have hProjection : FundamentalGroup.mapOfEq normalize.toFun hBase μ = positiveClass := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk
      ((m.map normalize.toFun.continuous).cast hBase.symm hBase.symm) =
      Path.Homotopic.Quotient.mk positiveLoop
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    change normalize.toFun (m t) = positiveLoop t
    rw [normalize_apply, positiveLoop_apply, hLoop r hr hrR s t]
    change basePhase⁻¹ * ((h (m 0)).2 * _) = _
    rw [m.source, ← mul_assoc]
    simp [basePhase]
  have hGenerator : e μ = Multiplicative.ofAdd (1 : ℤ) := by
    change circlePi1EquivInt (FundamentalGroup.mapOfEq normalize.toFun hBase μ) = _
    rw [hProjection]
    exact positive_generator_normalization
  have hPowers (k : ℤ) : e (μ ^ k) = Multiplicative.ofAdd k := by
    rw [map_zpow, hGenerator]
    apply (Multiplicative.toAdd : Multiplicative ℤ ≃ ℤ).injective
    change k • (1 : ℤ) = k
    exact zsmul_one k
  have hEvery (γ : FundamentalGroup (Complement U) x) :
      γ = μ ^ Multiplicative.toAdd (e γ) := by
    apply e.injective
    exact (hPowers (Multiplicative.toAdd (e γ))).symm
  have hUnique (γ : FundamentalGroup (Complement U) x) : ∃! k : ℤ, γ = μ ^ k := by
    refine ⟨Multiplicative.toAdd (e γ), hEvery γ, ?_⟩
    intro k hk
    have heq : e γ = Multiplicative.ofAdd k := (congrArg e hk).trans (hPowers k)
    exact (congrArg Multiplicative.toAdd heq).symm
  refine ⟨e, hGenerator, hEvery, hUnique, ?_⟩
  intro G _ ρ σ
  have hValue (τ : FundamentalGroup (Complement U) x →* G)
      (γ : FundamentalGroup (Complement U) x) :
      τ γ = (τ μ) ^ Multiplicative.toAdd (e γ) := by
    calc
      τ γ = τ (μ ^ Multiplicative.toAdd (e γ)) := congrArg τ (hEvery γ)
      _ = (τ μ) ^ Multiplicative.toAdd (e γ) := map_zpow τ _ _
  refine ⟨hValue ρ, ?_, ?_⟩
  · constructor
    · intro hEq
      exact congrArg (fun τ => τ μ) hEq
    · intro hEq
      ext γ
      rw [hValue ρ γ, hValue σ γ, hEq]
  · intro g
    constructor
    · intro hw
      exact hw μ
    · intro hw γ
      rw [hValue ρ γ, hValue σ γ]
      have hc : SemiconjBy g (σ μ) (ρ μ) := hw.symm
      exact (hc.zpow_right (Multiplicative.toAdd (e γ))).eq.symm

end KnotHolonomy.ProofExecution20261113.OriginalIncomingPositiveMeridianGeneratesTheActualComplementGroup

