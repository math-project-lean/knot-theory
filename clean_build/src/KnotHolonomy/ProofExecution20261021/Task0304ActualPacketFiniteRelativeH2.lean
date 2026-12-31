import KnotHolonomy.ProofExecution20261021.Task0304ActualArbitraryRelativeH1Zero
import KnotHolonomy.ProofExecution20261021.Task0304ActualFiniteRelativeH2Generation
import KnotHolonomy.ProofExecution20261021.Task0304ActualGeometricPathAvoidance

/-!
# Actual finite relative H2 generation with the H1 premises discharged

SOURCE_ONLY: this complete proof draft has not been registered, elaborated,
kernel checked, or adopted. It inherits the genuine punctured contractible
basis to each actual open subspace, uses the actual standard relative H1
vanishing theorem there, and supplies the finite-cover theorem's premises.
All singular pairs, maps, inherited topologies and integerCoefficient.u are
exactly the original ones. No H1 vanishing or H2 generation provider is added.

The covers are nonempty finite lists; empty and disconnected ambient spaces
are permitted. No infinite-cover localization, global Thom functional, W,
framing, fixed Gauss result, or additional 03.04 core completion is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketFiniteRelativeH2

open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Geometry SurfaceLocalGeometry
open Task0304BallSafeDependentPacket
open Task0304ActualSingularRelativePair Task0304ActualSmallPairBridge
open Task0304ActualLocalPathReplacement Task0304ActualGeometricPathAvoidance
open Task0304ActualFiniteRelativeH2Generation

variable {X : Type u} [TopologicalSpace X]

/-- This literal flattening retains each original physical point and inherited
subtype topology. It is private DATA, not a new asserted homology comparison. -/
private def nestedSubsetHomeomorph (W B : Set X) (hBW : B ⊆ W) :
    ↥((fun w : ↥W => (w : X)) ⁻¹' B) ≃ₜ ↥B where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, hBW y.property⟩, y.property⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- A genuine basis passes to an actual open subtype by literal inverse images.
Nonemptiness and actual puncture paths are transported with the same point. -/
private theorem puncturedBasis_open_subtype {A : Set X}
    (hB : PuncturedContractibleBasis A) (W : Set X) (hW : IsOpen W) :
    PuncturedContractibleBasis ((fun w : ↥W => (w : X)) ⁻¹' A) := by
  intro x O hO hxO
  let OX : Set X := (fun w : ↥W => (w : X)) '' O
  have hOX : IsOpen OX := hW.isOpenMap_subtype_val O hO
  have hxOX : (x : X) ∈ OX := ⟨x, hxO, rfl⟩
  obtain ⟨B, hBopen, hxB, hBOX, hBC, hBPC⟩ := hB x.val OX hOX hxOX
  have hBW : B ⊆ W := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hBOX hy
    exact w.property
  let U : Set ↥W := (fun w : ↥W => (w : X)) ⁻¹' B
  have hUO : U ⊆ O := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hBOX hy
    have hzy' : z = y := Subtype.ext hzy
    simpa only [hzy'] using hz
  letI : ContractibleSpace ↥B := hBC
  letI : PathConnectedSpace ↥(A ∩ B) := hBPC
  refine ⟨U, hBopen.preimage continuous_subtype_val, hxB, hUO, ?_, ?_⟩
  · exact (nestedSubsetHomeomorph W B hBW).contractibleSpace
  · change PathConnectedSpace ↥((fun w : ↥W => (w : X)) ⁻¹' (A ∩ B))
    exact (nestedSubsetHomeomorph W (A ∩ B)
      (fun y hy => hBW hy.2)).symm.pathConnectedSpace

/-- The exact original source pair has zero H1 on every actual open W.
The input is genuine neighborhood geometry, not a homology provider. -/
private theorem open_source_relative_h1_isZero {A : Set X}
    (hA : IsOpen A) (hB : PuncturedContractibleBasis A)
    (W : Set X) (hW : IsOpen W) :
    IsZero ((actualSubsetSourcePair X W A).homology integerCoefficient.{u} 1) := by
  change IsZero ((actualSingularPair ↥W
    ((fun w : ↥W => (w : X)) ⁻¹' A)).homology integerCoefficient.{u} 1)
  exact Task0304ActualArbitraryRelativeH1Zero.actual_standard_relative_h1_isZero
    (hA.preimage continuous_subtype_val) (puncturedBasis_open_subtype hB W hW)

/-- All finite-cover H1 premises are derived from the original genuine basis.
The conclusion keeps the same listed subsets, actual pair maps and H2 class. -/
theorem actual_finite_open_relative_h2_generation_of_basis :
    ∀ (X : Type u) [TopologicalSpace X] (A : Set X)
      (hA : IsOpen A)
      (hB : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧
          ContractibleSpace ↥U ∧ PathConnectedSpace ↥(A ∩ U))
      (L : List (Set X)) (hne : L ≠ [])
      (hopen : ∀ B ∈ L, IsOpen B)
      (hcover : (⋃₀ (fun B : Set X => B ∈ L)) = Set.univ)
      (z : ((actualSingularPair X A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
      ∃ l : List (Σ B : Set X,
          ((actualSubsetSourcePair X B A).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
        (∀ p ∈ l, p.1 ∈ L) ∧
        (l.map (fun p => (SSetPair.homologyMap (actualSubsetPairMap X p.1 A)
          integerCoefficient.{u} 2).hom p.2)).sum = z := by
  intro X _ A hA hB L hne hopen hcover z
  exact actual_finite_open_relative_h2_generation X A L hne hopen hcover
    (fun W hW => open_source_relative_h1_isZero hA hB W hW) z

/-- Every original SAME P and actual open physical V supplies the geometric
basis. No extra H1 vanishing, chart, or generation premise occurs here. -/
theorem ball_safe_packet_actual_finite_open_relative_h2_generation :
    ∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
      (c : Plane ≃L[ℝ] ℂ)
      (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
      (w : ClassicalSliceWitness.{u} (targetKnot m))
      (P : BallSafeChosenPacket m hm h2 w)
      (V : Set SphereChart.E4) (hV : IsOpen V)
      (L : List (Set (ULift.{u} ↥V))) (hne : L ≠ [])
      (hopen : ∀ B ∈ L, IsOpen B)
      (hcover : (⋃₀ (fun B : Set (ULift.{u} ↥V) => B ∈ L)) = Set.univ)
      (z : ((actualSingularPair (ULift.{u} ↥V)
        (fun v : ULift.{u} ↥V => v.down.val ∉ P.K)).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
      ∃ l : List (Σ B : Set (ULift.{u} ↥V),
          ((actualSubsetSourcePair (ULift.{u} ↥V) B
            (fun v : ULift.{u} ↥V => v.down.val ∉ P.K)).homology integerCoefficient.{u} 2 : ModuleCat.{u} ℤ)),
        (∀ p ∈ l, p.1 ∈ L) ∧
        (l.map (fun p => (SSetPair.homologyMap
          (actualSubsetPairMap (ULift.{u} ↥V) p.1
            (fun v : ULift.{u} ↥V => v.down.val ∉ P.K))
          integerCoefficient.{u} 2).hom p.2)).sum = z := by
  intro e c m hm h2 w P V hV L hne hopen hcover z
  have hK : IsClosed P.K := ball_safe_packet_actual_closed_K m hm h2 w P
  have hCharts := ball_safe_packet_actual_wholeK_normalCharts e m hm h2 w P
  exact actual_finite_open_relative_h2_generation_of_basis
    (ULift.{u} ↥V) (fun v : ULift.{u} ↥V => v.down.val ∉ P.K)
    (actual_liftedComplement_isOpen P.K hK V)
    (actualPuncturedContractibleBasisA c P.K hK hCharts V hV)
    L hne hopen hcover z

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketFiniteRelativeH2
