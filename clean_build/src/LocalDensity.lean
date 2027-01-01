import LocalCurvature
import ASDProducts
import BlockTwist
import PhysicalBoth
import ColourTransform
noncomputable section
namespace Knot036.Chart
open Gaussian
open Set Filter Topology MeasureTheory
open scoped ContDiff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P030Original P026OriginalContext
open scoped Matrix BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1350000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u




variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)
  (hn : 0 < n)
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction) (i : Q.D7.native.Chart)
  (z : E4) (w : Fin 4 → E4)

variable (b : Module.Basis (Fin 3) ℝ (GG28Construction.selectedFibre x d n S hS hAb anchor hn Q.D7 i))



local notation "F" => actualSix x d n S hS hAb pos anchor hn Q hR i z w b
local notation "q6" => quarterCurvatureSix x d n S hS hAb pos anchor hn Q hR i z w


theorem local_density
    {U : Set Plane} {R : Plane → Frame4} {φ : Plane → ℝ}
    {A : FirstMatrix} {B : ZeroMatrix} (C : Connection RGB)
    (r : GaussianAtlas U R φ A (coupled A B (originalForm C)))
    (r₀ : GaussianAtlas U R φ A B)
    (ha : regularSpin A B U) (hc : ContDiffOn ℝ ∞ C U)
    (hsk : ∀ y ∈ U, ∀ v, (C y v).adjoint = -C y v)
    (hnorm : ∀ y ∈ U, ∀ j v, changeA A (R y) y j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (hz : φ z ≠ 0)
    (hF : ∀ p, colourMatrix (connectionField C z (R z (unit (diracPairFirst p)))
      (R z (unit (diracPairSecond p)))) = (F) p) :
    r.pointCoefficient z 4 - r₀.pointCoefficient z 4 =
      8 * ((1/(8 * Real.pi^2)) * (q6)) := by
  have hu := r.win.domain
  have hy : z ∈ U := r.win.inU (r.win.inV (subset_tsupport φ hz))
  let W := (fun ξ => z + R z ξ) ⁻¹' U
  have hw : IsOpen W := hu.preimage (continuous_const.add (R z).continuous)
  have h0 : (0 : Plane) ∈ W := by simpa only [W, mem_preimage, map_zero, add_zero] using hy
  have hm : ∀ ξ ∈ W, z + R z ξ ∈ U := fun _ h => h
  have hM := ha.changed (R z) z W hm
  have hN := (ha.opposite hu).changed (R z) z W hm
  have hC := local_regular C hu hc hsk z hy (R z) W hm
  have hL := local_atCurvature C hu hc hsk z hy (R z) (F) hF
  obtain ⟨hσ,hτ⟩ := freeze_symbols A (R z) z (hnorm z hy)
  obtain ⟨ds⟩ := block_twist hw h0 hN hM hC hL hσ hτ source_symbolProduct
  obtain ⟨dt⟩ := block_twist hw h0 hM hN hC hL hτ hσ target_symbolProduct
  rw [mixed_source] at ds
  rw [mixed_reflection] at dt
  obtain ⟨P,Q',hP,hQ,e⟩ := GaussianAtlas.coupled_blocks C r ha hc hsk hnorm z hz
  obtain ⟨P₀,Q₀,hP₀,hQ₀,e₀⟩ := r₀.uncoupled_blocks z
  rw [← e 4 le_rfl,← e₀ 4]
  refine reflected_eight x d n S hS hAb pos anchor hn Q hR i z w b _ _ _ _ ds dt
    (fun j k => ?_) (fun j => ?_) (potential_swap hw h0 hN hM hC 2) hP hQ hP₀ hQ₀
  · simp only [second_same, sub_self, Finset.sum_const_zero]
  · rw [first_sum_vanish hw h0 hN hM hC, first_sum_vanish hw h0 hM hN hC]

#print axioms local_density
end Knot036.Chart
end
