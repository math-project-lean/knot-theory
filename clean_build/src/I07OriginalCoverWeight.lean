import I07OriginalCoverJetBridge
import I07OriginalWeightedPrimal

/-!
The literal original S.weight on the full original normal uniformizer.
The extension is selected from the original admitted Regular weight condition.
No new weight, atlas, frame or coefficient identity is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace I07OriginalCoverWeight
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeNormalCoverCovariantTensor

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

/-- The full-source positive witness for exactly S.weight. -/
def weight (s : Completion.Surface disk) : Model 4 → ℝ :=
  Classical.choose (hphi.2 s)

theorem weight_contDiffOn (s : Completion.Surface disk) :
    ContDiffOn ℝ ∞ (weight S hphi s)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :=
  (Classical.choose_spec (hphi.2 s)).1

theorem weight_readback (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    weight S hphi s z = S.weight (coverPoint nu (S.atlas.charts s).chart z) :=
  (Classical.choose_spec (hphi.2 s)).2.1 z

theorem weight_deck (s : Completion.Surface disk) (k : ℤ) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    weight S hphi s (deckCoordinates nu k z) = weight S hphi s z :=
  (Classical.choose_spec (hphi.2 s)).2.2.1 k z hz

theorem weight_pos (s : Completion.Surface disk) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    0 < weight S hphi s z :=
  (Classical.choose_spec (hphi.2 s)).2.2.2 z hz

theorem weight_ne_zero (s : Completion.Surface disk) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    weight S hphi s z ≠ 0 := ne_of_gt (weight_pos S hphi s z hz)

theorem weight_differentiableAt (s : Completion.Surface disk) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    DifferentiableAt ℝ (weight S hphi s) z :=
  ((weight_contDiffOn S hphi s).contDiffAt
    ((S.atlas.charts s).uniformizing_open.mem_nhds hz)).differentiableAt (by simp)

theorem inverseWeight_differentiableAt (s : Completion.Surface disk) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    DifferentiableAt ℝ (fun y => (weight S hphi s y)⁻¹) z :=
  (weight_differentiableAt S hphi s z hz).inv (weight_ne_zero S hphi s z hz)

theorem inverseWeight_readback (s : Completion.Surface disk)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    (weight S hphi s z)⁻¹ = (S.weight (coverPoint nu (S.atlas.charts s).chart z))⁻¹ := by
  rw [weight_readback]

/-- Multiplication commutes with the original fibre-isometry/tangent readback. -/
theorem weightedTensor_readback {p : ℕ} (s : Completion.Surface disk)
    (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin p → Model 4) :
    (weight S hphi s z • f z) v = (S.atlas.charts s).fiberIsometry z
      (S.weight (coverPoint nu (S.atlas.charts s).chart z) •
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) := by
  simp only [smul_apply, map_smul, weight_readback, heq]

theorem inverseWeightedTensor_readback {p : ℕ} (s : Completion.Surface disk)
    (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))))
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (v : Fin p → Model 4) :
    ((weight S hphi s z)⁻¹ • f z) v = (S.atlas.charts s).fiberIsometry z
      ((S.weight (coverPoint nu (S.atlas.charts s).chart z))⁻¹ •
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) := by
  simp only [smul_apply, map_smul, weight_readback, heq]

end I07OriginalCoverWeight
