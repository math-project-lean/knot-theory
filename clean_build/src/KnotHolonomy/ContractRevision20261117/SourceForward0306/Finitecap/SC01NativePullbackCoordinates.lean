import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeMapCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable {f : N → M} (hf : ContMDiff J I ∞ f) (p : N) (q : M)
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
local notation "e" => extChartAt J p
local notation "b" => extChartAt I q

include hf in
theorem nativeCoordinate_rawPullback (k : ℕ) (a : PointForms (M := M) I k)
    {z : E'} (hz : z ∈ mapDomain I J f p q) :
    nativeCoordinate J k (rawPullback I J f k a) p z =
      (nativeCoordinate I k a q (coordMap I J f p q z)).compContinuousLinearMap
      (fderivWithin ℝ (coordMap I J f p q) (mapDomain I J f p q) z) := by
  let y := (e).symm z
  let w := b (f y)
  have hw : w ∈ (b).target := (b).map_source hz.2
  have hwy : (b).symm w = f y := (b).left_inv hz.2
  have hdf := coordMap_fderiv I J hf p q hz
  have hId' := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := q) hw
  change mfderivWithin 𝓘(ℝ,E) I (b).symm (range I) w ∘SL mfderiv I 𝓘(ℝ,E) b ((b).symm w) =
    ContinuousLinearMap.id ℝ (TangentSpace I ((b).symm w)) at hId'
  rw [hwy] at hId'
  let P := mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z
  let Q := mfderiv J I f y
  let A := mfderiv I 𝓘(ℝ,E) b (f y)
  let B := mfderivWithin 𝓘(ℝ,E) I (b).symm (range I) w
  ext v
  change ((a (f y)).compContinuousLinearMap Q).compContinuousLinearMap
      (P ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) v =
    ((a ((b).symm w)).compContinuousLinearMap
      (B ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)).compContinuousLinearMap
        (fderivWithin ℝ (coordMap I J f p q) (mapDomain I J f p q) z) v
  rw [hwy, hdf]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (a (f y))
  funext i
  -- TangentSpace is the original real model fiber; both coordinate
  -- identifications here are the canonical identity of the model space.
  change Q (P (v i)) = B (A (Q (P (v i))))
  exact (congrArg (fun L : TangentSpace I (f y) →L[ℝ] TangentSpace I (f y) =>
    L (Q (P (v i)))) hId').symm

#print axioms nativeCoordinate_rawPullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
