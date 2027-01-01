import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17RootCoordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13

/-- The original deck coordinate map itself, not a nonlinear replacement or
an additional assumption on a generic atlas. -/
def deckCoordinateCLM (nu : ℕ) (k : ℤ) : Model 4 →L[ℝ] Model 4 :=
  tangentialProjection + normalInclusion.comp
    ((normalRotation (deckCircle nu k)).toContinuousLinearMap.comp normalProjection)

theorem deckCoordinateCLM_apply (nu : ℕ) (k : ℤ) (z : Model 4) :
    deckCoordinateCLM nu k z=deckCoordinates nu k z := rfl

theorem deckCoordinates_coordinates (nu : ℕ) (k : ℤ) (z : Model 4) :
    deckCoordinates nu k z=WithLp.toLp 2 ![z 0,z 1,
      (normalRotation (deckCircle nu k) (normalProjection z)) 0,
      (normalRotation (deckCircle nu k) (normalProjection z)) 1] := by
  ext i
  fin_cases i <;> simp [deckCoordinates,tangentialProjection,normalInclusion,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

/-- Orthogonality is proved for the same Euclidean native coordinate norm. -/
theorem deckCoordinates_norm (nu : ℕ) (k : ℤ) (z : Model 4) :
    ‖deckCoordinates nu k z‖=‖z‖ := by
  have h := congrArg (fun t : ℝ => t^2)
    ((normalRotation (deckCircle nu k)).norm_map (normalProjection z))
  have hn : ((normalRotation (deckCircle nu k) (normalProjection z)) 0)^2+
      ((normalRotation (deckCircle nu k) (normalProjection z)) 1)^2 =
      (z 2)^2+(z 3)^2 := by
    simp only [EuclideanSpace.real_norm_sq_eq] at h
    simp only [Fin.sum_univ_two,normalProjection_coordinates,PiLp.toLp_apply,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.cons_zero,Fin.cons_succ] at h
    simpa [normalProjection_coordinates] using h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [deckCoordinates_coordinates]
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,Fin.sum_univ_zero,
    PiLp.toLp_apply,Fin.cons_zero,Fin.cons_succ,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero]
  change (z 0)^2+((z 1)^2+
    (((normalRotation (deckCircle nu k) (normalProjection z)) 0)^2+
      ((normalRotation (deckCircle nu k) (normalProjection z)) 1)^2)) =
    (z 0)^2+((z 1)^2+((z 2)^2+(z 3)^2))
  rw [hn]

def deckCoordinateIsometry (nu : ℕ) (k : ℤ) : Model 4 →ₗᵢ[ℝ] Model 4 where
  toLinearMap := (deckCoordinateCLM nu k).toLinearMap
  norm_map' z := deckCoordinates_norm nu k z

theorem deckCoordinateIsometry_apply (nu : ℕ) (k : ℤ) (z : Model 4) :
    deckCoordinateIsometry nu k z=deckCoordinates nu k z := rfl

theorem deckCoordinate_hasFDerivAt (nu : ℕ) (k : ℤ) (z : Model 4) :
    HasFDerivAt (deckCoordinates nu k) (deckCoordinateCLM nu k) z :=
  (deckCoordinateCLM nu k).hasFDerivAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.deckCoordinateIsometry
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.deckCoordinate_hasFDerivAt
