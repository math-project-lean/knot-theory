import ZeroEnergy
import NeckBinding
import K036TargetReadbacks
import K036TargetAllOrders

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter Topology MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Geometry.GG02 Geometry.GG26CanonicalFibre GG28Construction
open P036OriginalTargetDensity P037SameWitness P043NativeChannelCores
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace GG29Construction
open P039OriginalChannelDensity P043ChannelMeasureTransport

open scoped InnerProductSpace
open P053N12OriginalChannelDifferential

namespace KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy

universe u

private theorem six_slots {E : Type*} [NormedAddCommGroup E] {d : ℕ}
    (f : Fin d → Fin d → E) (L : E → ℝ) (hL : ∀ e, ‖L e‖ ≤ ‖e‖)
    (r s' : Fin 6 → Fin d) (A : ℝ)
    (hA : (1 / 2 : ℝ) * (∑ p : Fin 2 → Fin d, ‖f (p 0) (p 1)‖ ^ 2) ≤ A) :
    ‖(WithLp.toLp 2 (fun j => L (f (r j) (s' j))) : EuclideanSpace ℝ (Fin 6))‖ ^ 2 ≤
      12 * A := by
  rw [EuclideanSpace.norm_sq_eq]
  refine le_trans (b := ∑ _j : Fin 6, 2 * A) (Finset.sum_le_sum ?_) ?_
  · intro j _
    have hs : ‖f (r j) (s' j)‖ ^ 2 ≤ ∑ p : Fin 2 → Fin d, ‖f (p 0) (p 1)‖ ^ 2 :=
      Finset.single_le_sum (f := fun p : Fin 2 → Fin d => ‖f (p 0) (p 1)‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ ![r j, s' j])
    exact (pow_le_pow_left₀ (norm_nonneg _) (hL (f (r j) (s' j))) 2).trans
      (hs.trans (by linarith only [hA]))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem six_colour_readings_are_controlled_by_target_energy :
  ∀ (D : OriginalNativeAnalyticChannel.{0,u}) (δ : D.TargetCore)
    (i : D.atlas.Chart) (z : D.atlas.Model), z ∈ D.atlas.domain i →
    ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
    ∀ r s' : Fin 6 → Fin D.atlas.dimension,
      let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
      let L := fun e : D.colour i => inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i e)
      ‖(WithLp.toLp 2 (fun j => L (δ.2.val.val i z ![F (r j), F (s' j)])) :
        EuclideanSpace ℝ (Fin 6))‖ ^ 2 ≤ 12 * targetEnergy D 0 δ (D.atlas.projection i z) := by
  intro D δ i z hz c hc r s' F L
  refine six_slots (fun a b => δ.2.val.val i z ![F a, F b]) L ?_ r s' _ ?_
  · intro e
    let C := Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i
    exact (norm_inner_le_norm c (C e)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hc).trans_eq (C.norm_map e))
  · rw [Knot036.Cutoff.target_zero_energy D δ i z hz]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem checkedExpected :
  ∀ (D : OriginalNativeAnalyticChannel.{0,u}) (δ : D.TargetCore)
    (i : D.atlas.Chart) (z : D.atlas.Model), z ∈ D.atlas.domain i →
    ∀ c : EuclideanSpace ℝ (Fin 3), ‖c‖ ≤ 1 →
    ∀ r s' : Fin 6 → Fin D.atlas.dimension,
      let F := Geometry.GG37.nativeMetricFrame D.atlas D.metric i z
      let L := fun e : D.colour i => inner ℝ c (Geometry.GG37.nativeColour D.atlas D.colour D.adjoint i e)
      ‖(WithLp.toLp 2 (fun j => L (δ.2.val.val i z ![F (r j), F (s' j)])) :
        EuclideanSpace ℝ (Fin 6))‖ ^ 2 ≤ 12 * targetEnergy D 0 δ (D.atlas.projection i z) := six_colour_readings_are_controlled_by_target_energy.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSixColourReadingsAreControlledByTargetEnergy
