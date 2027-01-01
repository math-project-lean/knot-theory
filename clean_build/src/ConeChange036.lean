import ConeAxes036

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Knot036.Chart
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

theorem branch_cone_change (m : ℕ) (hm : 0 < m) (a b : ℝ) (hb : 0 < b)
    (D E M : TangentMat) (R S : Frame4) (hr : axisFrame R a) (hs : axisFrame S b)
    (he : ∀ v, S (M v) = D (R v))
    (hmv : ∀ z, M (axisNorm z) = axisNorm (lastBlock M z))
    (hn : ∀ z, ‖lastBlock M z‖ = ‖z‖) (hd : (lastBlock M).det * (lastBlock M).det = 1)
    (hp : ∀ z, coverMap m (planeLast (D (axisNorm z))) =
      planeLast (E (axisNorm (coverMap m z))))
    (ht : ∀ v, planeLast (E (axisBase v)) = 0) (v : Plane) :
    b • turnPower m (lastBlock M) (planeLast v) = a • planeLast (E v) := by
  have hScale (r : ℝ) (z : Axis2) : axisNorm (r • z) = r • axisNorm z := map_smul inclNorm r z
  have hNormal (z : Axis2) :
      b • turnPower m (lastBlock M) z = a • planeLast (E (axisNorm z)) := by
    obtain ⟨w, rfl⟩ := coverMap_surjective (n := m) hm.ne' z
    have hFrame := he (axisNorm w)
    rw [hmv w, (frame_blocks S b hs (lastBlock M w)).2, (frame_blocks R a hr w).2] at hFrame
    have hRead : b • lastBlock M w = planeLast (D (axisNorm (a • w))) :=
      (planeLast_right _).symm.trans (congrArg planeLast hFrame)
    calc
      _ = coverMap m (b • lastBlock M w) := by
        rw [cone_real m b hb (lastBlock M w), cone_orthogonal m (lastBlock M) hn hd w]
      _ = coverMap m (planeLast (D (axisNorm (a • w)))) := congrArg (coverMap m) hRead
      _ = planeLast (E (axisNorm (coverMap m (a • w)))) := hp (a • w)
      _ = _ := by rw [cone_real m a hr.1 w, hScale, map_smul, map_smul]
  have hProj : planeLast (E v) = planeLast (E (axisNorm (planeLast v))) := by
    calc
      _ = planeLast (E (axisBase (planeFirst v) + axisNorm (planeLast v))) :=
        congrArg (fun u : Plane => planeLast (E u)) (lastFirst_sum v).symm
      _ = _ := by rw [map_add, map_add, ht, zero_add]
  rw [hProj]
  exact hNormal (planeLast v)

#print axioms branch_cone_change

end Knot036.Chart
