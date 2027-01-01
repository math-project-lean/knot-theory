import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTimeTensor
import KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTensorInverse

/-! Literal physical-fibre readback of the SAME weak normal time tensor.
Every physical tangent vector is pulled back by the actual differential,
with no frozen-frame identification or second choice of D. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalTimeD
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCanonicalNormalTensor NativeEndParameterGeometry
open ActualSupportedEndSuspension ActualNormalCovariantMaximalWeak ActualNormalWeakGreenData
open ActualBoundarySuspensionTimeTensor ActualNormalPhysicalTensorInverse
open ActualNormalTransposeCovariantPairing
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions) (s : Completion.Surface disk)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

/-- Pointwise inverse of the exact time contraction, using the original
cover differential and the original fibre isometry in both slots. -/
theorem actualNormalPointTensor_time_of_normal
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (beta : CovariantTensor S.bundle 1)
    (h : ∀ v : Model 4,
      D ![actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0,v] =
        nativeNormalTensorPullback S s beta z.val (fun _ => v))
    (v : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z)) :
    actualNormalPointTensor S hS s z D
      ![actualParallelEndFrame S.completion nu circle0 side anchor 0
          (coverPoint nu (S.atlas.charts s).chart z),v] =
      beta (coverPoint nu (S.atlas.charts s).chart z) (fun _ => v) := by
  apply ((S.atlas.charts s).fiberIsometry z).injective
  let X := actualNormalEndFrameExtension S hS s circle0 side anchor z.val 0
  let w := actualNormalVectorPreimage S hS s z v
  have hX : coverTangent nu (S.atlas.charts s).chart z X =
      actualParallelEndFrame S.completion nu circle0 side anchor 0
        (coverPoint nu (S.atlas.charts s).chart z) := by
    simp only [X,actualNormalEndFrameExtension,dif_pos z.property,actualNormalEndFrameVector,
      actualNormalVectorPreimage_apply]
  have hvec : (fun i : Fin 2 => coverTangent nu (S.atlas.charts s).chart z (![X,w] i)) =
      ![actualParallelEndFrame S.completion nu circle0 side anchor 0
        (coverPoint nu (S.atlas.charts s).chart z),v] := by
    funext i
    fin_cases i
    · exact hX
    · exact actualNormalVectorPreimage_apply S hS s z v
  have hi := actualNormalPointTensor_apply S hS s z D ![X,w]
  rw [hvec] at hi
  exact hi.trans ((h w).trans (actualNormalTensorPullback_preimage S hS s beta z (fun _ => v)))

/-- The SAME normal maximal witness has the literal physical time
contraction at almost every normal point, on one set for all physical
tangent arguments selected afterwards. -/
theorem actualBoundarySuspension_physical_timeD
    (U : Set (Model 4)) (hU : IsOpen U)
    (hUc : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (hUtail : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      z.val ∈ U → coverPoint nu (S.atlas.charts s).chart z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t) (hchiTime : Continuous chiTime)
    (hc : HasCompactSupport chi) (hs : tsupport chi ⊆ Ioi (1 : ℝ))
    (D : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) AdjointModel)
    (hD : ∀ P, IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P))
    (hdata : actualNormalOneWeakGreenData S hS s U
      (nativeNormalTensorPullback S s (actualSignedBoundarySuspension S (if side then 1 else -1)
        circle0 side anchor u chi)) D) :
    ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U →
      ∀ hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      ∀ v : TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩),
      actualNormalPointTensor S hS s ⟨z,hz⟩ (D z)
        ![actualParallelEndFrame S.completion nu circle0 side anchor 0
            (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩),v] =
      actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime
        (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩) (fun _ => v) := by
  filter_upwards [actualBoundarySuspension_normal_timeD_all_vectors S hS s circle0 side anchor
    U hU hUc hUtail u chi chiTime hchi hchiTime hc hs D hD hdata] with z hz
  intro hzU hzoff v
  exact actualNormalPointTensor_time_of_normal S hS s circle0 side anchor ⟨z,hzoff⟩ (D z)
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime) (hz hzU) v

#print axioms actualNormalPointTensor_time_of_normal
#print axioms actualBoundarySuspension_physical_timeD
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionPhysicalTimeD
end
