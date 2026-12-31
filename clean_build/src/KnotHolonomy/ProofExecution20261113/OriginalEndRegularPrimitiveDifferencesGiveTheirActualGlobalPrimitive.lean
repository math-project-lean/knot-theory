import KnotHolonomy.ProofExecution20261113.OriginalEndSphereLocalPrimitivesHaveTheirSameGlobalPrimitive
import KnotHolonomy.ProofExecution20261113.OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences

noncomputable section
open Set Filter Topology Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
set_option autoImplicit false
set_option debug.skipKernelTC false

section
universe u

namespace KnotHolonomy.ProofExecution20261113.OriginalEndRegularPrimitiveDifferencesGiveTheirActualGlobalPrimitive

def ExpectedWholeB2435 : Prop :=
  let Y := KnotHolonomy.Unknotting.SphereChart.S3
  ∀ (K : Representative) (I : Type u) (U : I → Set Y) (f : I → Y → ℝ) (p₀ : Y),
    (∀ i, IsOpen (U i)) →
    (∀ p : Y, ∃ i, p ∈ U i) →
    (∀ i, ContinuousOn (f i) (U i)) →
    (∀ i j (p : Y), p ∈ (U i ∩ U j) \ range K →
      ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ (U i ∩ U j) \ range K ∧
        ∀ q ∈ W, f i q - f j q = f i p - f j p) →
    ∃! g : C(Y, ℝ), g p₀ = 0 ∧
      ∀ i (p : Y), p ∈ U i →
        ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∧
          ∀ q ∈ W, g q - f i q = g p - f i p


/-- The continuous differences on the same original patches extend their local constancy
from the regular points to the overlap, determining one normalized global primitive. -/
theorem the_same_original_end_regular_primitive_differences_give_their_actual_global_primitive :
    ExpectedWholeB2435.{u} := by
  intro K I U f p₀ hOpen hCover hContinuous hRegular
  apply OriginalEndSphereLocalPrimitivesHaveTheirSameGlobalPrimitive.the_same_original_end_sphere_local_primitives_have_their_same_global_primitive.{u}
    I U f p₀ hOpen hCover hContinuous
  intro i j p hp
  obtain ⟨W, hWOpen, hpW, hWSub, hPath, hDense, _⟩ :=
    OriginalEndSpherePrimitiveOverlapsHaveTheirActualLocallyConstantDifferences.the_same_end_sphere_primitive_overlaps_have_locally_constant_differences
      K p (U i ∩ U j) ((hOpen i).inter (hOpen j)) hp
  let Y := KnotHolonomy.Unknotting.SphereChart.S3
  let R := W \ range K
  let difference : Y → ℝ := fun q => f i q - f j q
  have hLocal : IsLocallyConstant (fun q : R => difference q) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro q
    have hq : (q : Y) ∈ W \ range K := q.property
    obtain ⟨V, hVOpen, hqV, _, hVConst⟩ := hRegular i j q ⟨hWSub hq.1, hq.2⟩
    exact ⟨Subtype.val ⁻¹' V, hVOpen.preimage continuous_subtype_val, hqV,
      fun x hx => hVConst x hx⟩
  let : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hPath.isConnected.isPreconnected
  obtain ⟨q₀, hq₀⟩ := hPath.nonempty
  have hOnRegular : EqOn difference (fun _ => difference q₀) R :=
    fun q hq => hLocal.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨q₀, hq₀⟩
  have hDifference : ContinuousOn difference W :=
    ((hContinuous i).mono (hWSub.trans inter_subset_left)).sub
      ((hContinuous j).mono (hWSub.trans inter_subset_right))
  have hOnW : EqOn difference (fun _ => difference q₀) W :=
    hOnRegular.of_subset_closure hDifference continuousOn_const sdiff_subset hDense
  exact ⟨W, hWOpen, hpW, hWSub, fun q hq => (hOnW hq).trans (hOnW hpW).symm⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndRegularPrimitiveDifferencesGiveTheirActualGlobalPrimitive
end
