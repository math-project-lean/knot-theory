import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeExteriorConjugation

/-!
Linearity of the literal original inverse-Gram/orientation Hodge formula, and
the consequent conjugation identity for the original self-dual projection.
Together with NativeExteriorConjugation this applies to the actual exterior
representative of the physical variation, with the same original metric.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
universe u

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G)

section Hodge
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem nativeRaisedCoefficient_add (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (i j : Fin 4) :
    ASDGeometry.raisedCoefficient G g q (A + B) i j =
      ASDGeometry.raisedCoefficient G g q A i j + ASDGeometry.raisedCoefficient G g q B i j := by
  simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.add_apply,
    smul_add, Finset.sum_add_distrib]

theorem nativeRaisedCoefficient_smul (q : ASDGeometry.Complement G)
    (c : ℝ) (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (i j : Fin 4) :
    ASDGeometry.raisedCoefficient G g q (c • A) i j =
      c • ASDGeometry.raisedCoefficient G g q A i j := by
  simp only [ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smul_apply,
    Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  rw [mul_comm c]

/-- Additivity is derived from the actual coordinate formula; no free Hodge
operator or Hodge linearity certificate is introduced. -/
theorem nativeHodgeAt_add (q : ASDGeometry.Complement G)
    (A B : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    ASDGeometry.hodgeAt G g q (A + B) =
      ASDGeometry.hodgeAt G g q A + ASDGeometry.hodgeAt G g q B := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smulRight_apply,
    nativeRaisedCoefficient_add, smul_add, Finset.sum_add_distrib]

theorem nativeHodgeAt_smul (q : ASDGeometry.Complement G)
    (c : ℝ) (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :
    ASDGeometry.hodgeAt G g q (c • A) = c • ASDGeometry.hodgeAt G g q A := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smulRight_apply,
    nativeRaisedCoefficient_smul, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  ring

end Hodge

variable (E : ASDSectors.FramedSU2Bundle.{u} d G)

theorem nativeSelfDualPart_add (A B : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.selfDualPart E g (fun q => A q + B q) =
      fun q => ASDClosedGraph.selfDualPart E g A q + ASDClosedGraph.selfDualPart E g B q := by
  funext q
  change (1 / 2 : ℝ) • (A q + B q + ASDGeometry.hodgeAt G g q (A q + B q)) =
    (1 / 2 : ℝ) • (A q + ASDGeometry.hodgeAt G g q (A q)) +
      (1 / 2 : ℝ) • (B q + ASDGeometry.hodgeAt G g q (B q))
  rw [nativeHodgeAt_add]
  module

theorem nativeSelfDualPart_scalar (c : ASDGeometry.Complement G → ℝ)
    (A : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.selfDualPart E g (fun q => c q • A q) =
      fun q => c q • ASDClosedGraph.selfDualPart E g A q := by
  funext q
  change (1 / 2 : ℝ) • (c q • A q + ASDGeometry.hodgeAt G g q (c q • A q)) =
    c q • ((1 / 2 : ℝ) • (A q + ASDGeometry.hodgeAt G g q (A q)))
  rw [nativeHodgeAt_smul]
  module

/-- This is the actual self-dual part of the represented weighted exterior
form, with its explicit native zeroth-order correction. -/
theorem nativeSelfDualPart_weightedExterior
    (phi : ASDGeometry.Complement G → ℝ) (b : ASDAdjoint.CovariantTensor E 1)
    (F : ASDClosedGraph.TwoForm E) :
    ASDClosedGraph.selfDualPart E g (nativeWeightedExteriorForm E phi b F) =
      fun q => phi q • (ASDClosedGraph.selfDualPart E g F q +
        ASDClosedGraph.selfDualPart E g (nativeLogWedge E phi b) q) := by
  change ASDClosedGraph.selfDualPart E g
    (fun q => phi q • (F q + nativeLogWedge E phi b q)) = _
  rw [nativeSelfDualPart_scalar, nativeSelfDualPart_add]

theorem nativeSelfDualPart_conjugated
    {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
    {reducible : Bool → Prop} {delta : Bool → ℝ}
    {phi : ASDGeometry.Complement G → ℝ}
    (h : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
      E atlas reducible delta phi)
    (b : ASDAdjoint.CovariantTensor E 1) (F : ASDClosedGraph.TwoForm E)
    (q : ASDGeometry.Complement G) :
    (phi q)⁻¹ • ASDClosedGraph.selfDualPart E g (nativeWeightedExteriorForm E phi b F) q =
      ASDClosedGraph.selfDualPart E g F q +
        ASDClosedGraph.selfDualPart E g (nativeLogWedge E phi b) q := by
  rw [nativeSelfDualPart_weightedExterior]
  change (phi q)⁻¹ • (phi q •
    (ASDClosedGraph.selfDualPart E g F q +
      ASDClosedGraph.selfDualPart E g (nativeLogWedge E phi b) q)) = _
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.smul_apply,
    smul_smul, inv_mul_cancel₀ ((h.1.2.1 q).1.ne'), one_smul]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
