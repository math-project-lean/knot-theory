import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13StrictTailZero
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open SU2HilbertTrace
open Geometry.GG13 Geometry.GG13StrictTailZero Geometry.GG13Physical Geometry.GG13EndReference
open NativeEndParameterGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- Exact fixed GG13 contract on the same original S and selected cover
coefficient. Only boundary STRICT-TAIL curvature vanishes, never global 4D
curvature. The original metric, bracket, ordered root plane and +2i action
are recorded literally. The retained Hilbert root is UPPER (+2i); adopted056
LOWER is root(-conj z) with -2i. The coordinate adapter preserves the physical
connection and metric. Neither SOURCE +1 nor the discarded old -3 numerical
conclusion is inferred here. No solution, reduction witness or decay is selected. -/
structure GG13Data (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) where
  reference_end : ASDReference.EndReferenceCondition S.bundle S.boundary S.reference
  parallel_reduction : ASDReference.ParallelReduction S.bundle S.normalReduction S.ambientReference
  boundary_flat : ∀ side, KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side)
  boundary_Cartan : ∀ side (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) x), ∃ t : ℝ, (S.boundary side).val x v = t • BoundaryModel.generator
  selected_original_connection : ∀ p : Completion.Surface d,
    CoverConnectionCondition S.bundle (S.atlas.charts p) S.adjoint S.reference.val.val S.nativeAdjoint
      (actualReferenceCoverCoefficients S hS p)
  selected_smooth : ∀ p : Completion.Surface d,
    ContDiffOn ℝ ∞ (actualReferenceCoverCoefficients S hS p)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
  selected_metric_skew : ∀ (p : Completion.Surface d) z,
    z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart →
    ∀ v a b, inner ℝ (actualReferenceCoverCoefficients S hS p z v a) b +
      inner ℝ a (actualReferenceCoverCoefficients S hS p z v b) = 0
  strictTail_all_slots : ∀ (p : Completion.Surface d) z, z ∈ actualStrictTail S p →
    ∀ v w, actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z v w = 0
  colour_decomposition : ∀ x : HilbertSU2, x = SU2HilbertTrace.diagonal x.fst + root x.snd
  boundary_Cartan_action : ∀ side (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) x) a,
    adjoint (actualBoundaryLieCoefficient S side x v) (SU2HilbertTrace.diagonal a) = 0
  boundary_root_action : ∀ side (x : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) x), ∃ t : ℝ,
    actualBoundaryLieCoefficient S side x v = toActual (SU2HilbertTrace.diagonal t) ∧
    ∀ z : ℂ, adjoint (actualBoundaryLieCoefficient S side x v) (root z) =
      root ((2 : ℂ) * Complex.I * (t : ℂ) * z)
  /- Ordered UPPER root basis (1,i), not the adopted056 lower basis. -/
  ordered_root_rotation :
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (root 1) = (2 : ℝ) • root Complex.I ∧
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (root Complex.I) = (-2 : ℝ) • root 1
  Cartan_root_metric : ∀ a : ℝ, ∀ z : ℂ,
    inner ℝ (SU2HilbertTrace.diagonal a) (root z) = 0 ∧
    ‖SU2HilbertTrace.diagonal a‖ = ‖a‖ ∧ ‖root z‖ = ‖z‖
  normalized_trace_metric : ∀ p q : HilbertSU2,
    inner ℝ p q = -(1 / 2 : ℝ) * (Matrix.trace (toMatrix p * toMatrix q)).re

  lower_root_dictionary : ∀ z : ℂ, lowerRoot z = root (-star z)
  root_coordinate_flip : ∀ z : ℂ, rootFlip (rootFlip z) = z
  lower_root_action : ∀ (t : ℝ) (z : ℂ),
    adjoint (toActual (SU2HilbertTrace.diagonal t)) (lowerRoot z) =
      lowerRoot ((-2 : ℂ)*Complex.I*(t : ℂ)*z)
  ordered_lower_root_rotation :
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (lowerRoot 1) = (-2 : ℝ) • lowerRoot Complex.I ∧
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (lowerRoot Complex.I) = (2 : ℝ) • lowerRoot 1
  coordinate_change_same_matrix : ∀ p : HilbertSU2, toMatrixLower (colourFlip p) = toMatrix p
  coordinate_change_same_norm : ∀ p : HilbertSU2, ‖colourFlip p‖ = ‖p‖
  same_physical_end_dictionary : ∀ side (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (X : TangentSpace (𝓡 4) q),
    ∃ t : ℝ, actualEndBoundaryLie S side anchor q X = toActual (SU2HilbertTrace.diagonal t) ∧
      (∀ z : ℂ, adjoint (actualEndBoundaryLie S side anchor q X) (root z) =
        root ((2 : ℂ)*Complex.I*(t : ℂ)*z)) ∧
      (∀ z : ℂ, adjoint (actualEndBoundaryLie S side anchor q X) (lowerRoot z) =
        lowerRoot ((-2 : ℂ)*Complex.I*(t : ℂ)*z))

/-- Constructed from literal early original assumptions only. -/
def GG13Data.ofActual (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) : GG13Data S hS where
  reference_end := original_reference_endCondition S hS
  parallel_reduction := original_parallelReduction S hS
  boundary_flat := original_boundary_flat S hAb
  boundary_Cartan := original_boundary_Cartan S hAb
  selected_original_connection := actualReferenceCoverCoefficients_condition S hS
  selected_smooth := actualReferenceCoverCoefficients_smooth S hS
  selected_metric_skew := actualReferenceCoverCoefficients_skew S hS
  strictTail_all_slots := original_selected_cover_strictTail_zero_all_slots S hS hAb
  colour_decomposition := boundaryColour_decomposition
  boundary_Cartan_action := original_boundary_adjoint_Cartan_zero S hAb
  boundary_root_action := original_boundary_adjoint_root_action S hAb
  /- Ordered UPPER root basis (1,i), not the adopted056 lower basis. -/
  ordered_root_rotation := original_root_basis_rotation
  Cartan_root_metric := original_Cartan_root_metric
  normalized_trace_metric := original_colour_trace_factor
  lower_root_dictionary := fun _ => rfl
  root_coordinate_flip := rootFlip_involutive
  lower_root_action := diagonal_adjoint_lower
  ordered_lower_root_rotation := lower_root_basis_rotation
  coordinate_change_same_matrix := same_physical_matrix_after_coordinate_change
  coordinate_change_same_norm := colourFlip_norm
  same_physical_end_dictionary := same_physical_end_upper_lower S hAb

end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG13Data.ofActual
