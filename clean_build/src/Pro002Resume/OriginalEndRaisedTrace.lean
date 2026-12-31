import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace

noncomputable section
open Set Function Bundle
open scoped BigOperators Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open private bframe raisedEntries from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
open private sum_two_slots from
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFiniteBasisTrace

namespace Pro002Resume.OriginalEndRaisedTrace

/-- Literal coordinate reconstruction in the original cone chart. The
coordinate frame is the original inverse derivative, not a new frame. -/
theorem original_coordinate_covectors_reconstruct_the_same_vector
    (K : Representative) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    (v : TangentSpace (𝓡 3) p) :
    (∑ i : Fin 3, SphereIntegration.nativeCoordinateCovector K z₀ p i v •
      bframe K z₀ p i) = v := by
  classical
  obtain ⟨x,hx⟩ :=
    (SphereIntegration.complementCoordinateDerivativeEquiv K z₀ p).symm.surjective v
  have hx' : SphereIntegration.complementCoordinateFrame K z₀ p x = v := hx
  rw [← hx']
  have hCoeff (i : Fin 3) :
      SphereIntegration.nativeCoordinateCovector K z₀ p i
        (SphereIntegration.complementCoordinateFrame K z₀ p x) = x i := by
    exact congrArg (fun y : SphereIntegration.R3 => y i)
      (SphereIntegration.complementCoordinateFrame_velocity K z₀ p x)
  calc
    _ = SphereIntegration.complementCoordinateFrame K z₀ p
        (∑ i : Fin 3, x i • Pi.single i 1) := by
      simp only [hCoeff,map_sum,map_smul,bframe]
    _ = SphereIntegration.complementCoordinateFrame K z₀ p x := by
      congr 1
      ext i
      simp [Pi.single_apply]

/-- The actual raised-coordinate contraction is exactly the three-term
trace in the original patched cone frame, for every vector-valued
bilinear tensor. No symmetry, preferred-frame measurability or coordinate
coefficient bound is assumed. -/
theorem original_raised_coordinate_contraction_is_the_same_cone_frame_trace
    (K : Representative) {ν : ℝ} (hν : ν ≠ 0) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (C : MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 3) p) W) :
    (∑ i : Fin 3, ∑ j : Fin 3, raisedEntries K ν z₀ p i j •
      C ![bframe K z₀ p i,bframe K z₀ p j]) =
      ∑ l : Fin 3, C ![SphereIntegration.patchedConeFrame K ν z₀ p l,
        SphereIntegration.patchedConeFrame K ν z₀ p l] := by
  classical
  let e := SphereIntegration.patchedConeFrame K ν z₀ p
  let a := fun i l : Fin 3 => SphereIntegration.nativeCoordinateCovector K z₀ p i (e l)
  have hReconstruct (l : Fin 3) :
      (∑ i : Fin 3, a i l • bframe K z₀ p i) = e l :=
    original_coordinate_covectors_reconstruct_the_same_vector K z₀ p (e l)
  have hEntries (i j : Fin 3) : raisedEntries K ν z₀ p i j =
      ∑ l : Fin 3, a i l * a j l := by
    dsimp only [raisedEntries]
    rw [SphereIntegration.nativeConeRaisedCoordinate_eq_frameSum K hν z₀ p i]
    simp only [map_sum,map_smul,smul_eq_mul,a,e]
  have hExpand (l : Fin 3) : C ![e l,e l] =
      ∑ i : Fin 3, ∑ j : Fin 3, (a i l * a j l) •
        C ![bframe K z₀ p i,bframe K z₀ p j] := by
    have he : C (fun _ : Fin 2 => e l) =
        ∑ i : Fin 2 → Fin 3, (∏ t : Fin 2, a (i t) l) •
          C (fun t => bframe K z₀ p (i t)) := by
      rw [show (fun _ : Fin 2 => e l) =
        (fun _ : Fin 2 => ∑ i : Fin 3, a i l • bframe K z₀ p i)
          from funext fun _ => (hReconstruct l).symm]
      rw [C.map_sum]
      exact Finset.sum_congr rfl fun i _ => C.map_smul_univ _ _
    have hConst : (![e l,e l] : Fin 2 → TangentSpace (𝓡 3) p) = fun _ => e l := by
      funext t
      fin_cases t <;> rfl
    rw [hConst,he,sum_two_slots]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hSlots : (fun t : Fin 2 => bframe K z₀ p (![i,j] t)) =
        ![bframe K z₀ p i,bframe K z₀ p j] := by
      funext t
      fin_cases t <;> rfl
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hSlots]
  symm
  calc
    _ = ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (a i l * a j l) • C ![bframe K z₀ p i,bframe K z₀ p j] := by
      exact Finset.sum_congr rfl fun l _ => hExpand l
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
        (a i l * a j l) • C ![bframe K z₀ p i,bframe K z₀ p j] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (∑ l : Fin 3, a i l * a j l) •
        C ![bframe K z₀ p i,bframe K z₀ p j] := by
      simp only [Finset.sum_smul]
    _ = _ := by simp only [hEntries]

/-- The literal coordinate contraction inherits a uniform three-term
bound directly from its actual cone-frame components. -/
theorem original_raised_coordinate_trace_norm_le_three_components
    (K : Representative) {ν : ℝ} (hν : ν ≠ 0) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement K)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 3) p) W)
    (B : ℝ)
    (hC : ∀ l : Fin 3,
      ‖C ![SphereIntegration.patchedConeFrame K ν z₀ p l,
        SphereIntegration.patchedConeFrame K ν z₀ p l]‖ ≤ B) :
    ‖∑ i : Fin 3, ∑ j : Fin 3, raisedEntries K ν z₀ p i j •
      C ![bframe K z₀ p i,bframe K z₀ p j]‖ ≤ 3 * B := by
  rw [original_raised_coordinate_contraction_is_the_same_cone_frame_trace K hν z₀ p C]
  calc
    _ ≤ ∑ l : Fin 3,
        ‖C ![SphereIntegration.patchedConeFrame K ν z₀ p l,
          SphereIntegration.patchedConeFrame K ν z₀ p l]‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin 3, B := Finset.sum_le_sum fun l _ => hC l
    _ = 3 * B := by simp

end Pro002Resume.OriginalEndRaisedTrace
