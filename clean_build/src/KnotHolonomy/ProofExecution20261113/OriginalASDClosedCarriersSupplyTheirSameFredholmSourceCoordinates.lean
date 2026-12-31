import KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers
import KnotHolonomy.ProofExecution20261113.OriginalASDSourceHasItsActualTwelveCoordinateZeroReadout
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness

noncomputable section

open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
universe u

def ExpectedOriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (_hGeom : S.GeometryConditions),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let X := fun k : ℕ => ASDLinearization.SourceSpace μ k
    let Y := fun k : ℕ => ASDLinearization.TargetSpace μ k
    ∃ (SX : ∀ k : ℕ, Submodule ℝ (X k)) (TY : ∀ k : ℕ, Submodule ℝ (Y k)),
      (∀ k, (SX k : Set (X k)) =
        ASDLinearization.SourceSet E J S.atlas g μ A D k) ∧
      (∀ k, (TY k : Set (Y k)) =
        ASDLinearization.TargetSet E J S.atlas g μ A D k) ∧
      (∀ k, IsClosed (SX k : Set (X k)) ∧ IsClosed (TY k : Set (Y k)) ∧
        CompleteSpace (SX k) ∧ CompleteSpace (TY k)) ∧
      (∀ (k : ℕ) (SX' : Submodule ℝ (X k)) (TY' : Submodule ℝ (Y k)),
        (SX' : Set (X k)) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
        (TY' : Set (Y k)) = ASDLinearization.TargetSet E J S.atlas g μ A D k →
        SX' = SX k ∧ TY' = TY k) ∧
      (∀ (m k : ℕ) (_hk : 1 ≤ k), k < m →
        (0 : Y (k + 1)) ∈ ASDLinearization.TargetSet E J S.atlas g μ A D (k + 1)) ∧
      (∀ k, ASDDomains.ZeroJetFaithfulGoal E J S.atlas g μ A.val.val D 1 k) ∧
      ∃ sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
        let F := EuclideanSpace ℝ (Fin 12)
        let H := Lp F 2 μ
        ∃ value : ∀ k, SX k →L[ℝ] H,
          (∀ k, Function.Injective (value k)) ∧
          (∀ k (x : SX k), (fun q : P => value k x q) =ᵐ[μ] fun q =>
            (WithLp.toLp 2 (fun j : Fin 12 =>
              (((x : X k) 0) q) (sourceIndex.symm j)) : F)) ∧
          (∀ k (x y : SX k), value k x = value k y ↔
            (x : X k) 0 = (y : X k) 0) ∧
          (∀ k (x : SX k), ‖value k x‖ = ‖(x : X k) 0‖)

/-- The literal closed Fredholm carriers have their original twelve-coordinate
source values at every order, with both carriers and the slot norm preserved. -/
theorem the_same_asd_closed_carriers_supply_their_fredholm_source_coordinates :
    ExpectedOriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates.{u} := by
  classical
  intro K disk ν omega S hGeom G P E J g μ A D
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro X Y
  obtain ⟨hCarriers, hLower⟩ :=
    OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers.the_original_asd_source_and_self_dual_target_have_their_exact_closed_carriers S
  choose CX CY _ _ hSX hTY hSXClosed hTYClosed hSXComplete hTYComplete hUnique using hCarriers
  let SX (k : ℕ) : Submodule ℝ (X k) := (CX k).topologicalClosure
  let TY (k : ℕ) : Submodule ℝ (Y k) := (CY k).topologicalClosure
  have hFaithful (k : ℕ) : ASDDomains.ZeroJetFaithfulGoal E J S.atlas g μ A.val.val D 1 k :=
    AdjointZeroJetFaithfulness.zeroJetFaithfulGoal E J S.atlas g μ A.val.val D 1 k hGeom.volume
  obtain ⟨sourceIndex, hRead⟩ :=
    OriginalASDSourceHasItsActualTwelveCoordinateZeroReadout.the_original_asd_source_has_its_actual_twelve_coordinate_zero_readout S
  have hReadAt (k : ℕ) := hRead k (SX k) (hSX k)
  choose value hReadAE hReadEq hReadNorm hInjective using hReadAt
  exact ⟨SX, TY, hSX, hTY,
    fun k => ⟨hSXClosed k, hTYClosed k, hSXComplete k, hTYComplete k⟩,
    hUnique, fun m k hk hkm => (hLower m k hk hkm).choose_spec.2,
    hFaithful, sourceIndex, value, fun k => (hInjective k).2 (hFaithful k),
    hReadAE, hReadEq, hReadNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDClosedCarriersSupplyTheirSameFredholmSourceCoordinates
