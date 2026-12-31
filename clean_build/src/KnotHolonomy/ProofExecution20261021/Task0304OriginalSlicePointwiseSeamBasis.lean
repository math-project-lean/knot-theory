import KnotHolonomy.ProofExecution20261021.Task0304PhysicalBoundaryE4Pair
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertNormalTransverse
import KnotHolonomy.ProofExecution20261021.Task0304PhysicalSeifertRadialTransport
import KnotHolonomy.ProofExecution20261021.Task0304ProperSliceInwardRadialNeg
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSlicePhysicalBoundaryAlignment
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u v₁ v₂
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSlicePointwiseSeamBasis
open Manifold
open Module
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceNativeDiskRecognition SurfaceOuterCollarField
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304PhysicalBoundaryE4Pair
open Task0304PhysicalSeifertNormalTransverse
open Task0304PhysicalSeifertRadialTransport
open Task0304ProperSliceInwardRadialNeg
open Task0304OriginalSlicePhysicalBoundaryAlignment

private theorem four_independent_of_range_kernel
    {U : Type v₁} {V : Type v₂}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (D : U →ₗ[ℝ] V) (ell : V →ₗ[ℝ] ℝ)
    (N T A S : V) (t w : U)
    (hT : D t = T) (hA : D w = A)
    (hpair : LinearIndependent ℝ ![T, A])
    (hN : ∀ x : U, N ≠ D x)
    (hN0 : ell N = 0) (hD0 : ∀ x : U, ell (D x) = 0)
    (hS : ell S ≠ 0) :
    LinearIndependent ℝ ![N, T, A, S] := by
  let v2 : Fin 2 → V := ![T, A]
  have hspan2 : Submodule.span ℝ (Set.range v2) ≤ LinearMap.range D := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    fin_cases i
    · exact LinearMap.mem_range.mpr ⟨t, hT⟩
    · exact LinearMap.mem_range.mpr ⟨w, hA⟩
  have hN2 : N ∉ Submodule.span ℝ (Set.range v2) := by
    intro h
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hspan2 h)
    exact hN x hx.symm
  let v3 : Fin 3 → V := Fin.cons N v2
  have hLI3 : LinearIndependent ℝ v3 :=
    (linearIndependent_finCons (K := ℝ) (v := v2) (x := N)).mpr ⟨hpair, hN2⟩
  have hspan3 : Submodule.span ℝ (Set.range v3) ≤ LinearMap.ker ell := by
    apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases i
    · exact hN0
    · change ell T = 0
      simpa only [hT] using hD0 t
    · change ell A = 0
      simpa only [hA] using hD0 w
  have hS3 : S ∉ Submodule.span ℝ (Set.range v3) := by
    intro h
    exact hS (LinearMap.mem_ker.mp (hspan3 h))
  have hLI4 : LinearIndependent ℝ (Fin.snoc v3 S) :=
    (linearIndependent_finSnoc (K := ℝ) (v := v3) (x := S)).mpr ⟨hLI3, hS3⟩
  have hv : Fin.snoc v3 S = ![N, T, A, S] := by
    ext i
    fin_cases i <;> rfl
  rw [hv] at hLI4
  exact hLI4

private theorem basis_of_four_independent
    (N T A S : E4) (hLI : LinearIndependent ℝ ![N, T, A, S]) :
    ∃ B : Basis (Fin 4) ℝ E4, (B : Fin 4 → E4) = ![N, T, A, S] := by
  have hdim : Module.finrank ℝ E4 = 4 := by
    simpa only [KnotHolonomy.Dots.SharedGeometry.E4,
      KnotHolonomy.Unknotting.SphereChart.E4] using
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  have hcard : Fintype.card (Fin 4) = Module.finrank ℝ E4 := by
    simpa only [Fintype.card_fin] using hdim.symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hLI hcard,
    coe_basisOfLinearIndependentOfCardEqFinrank hLI hcard⟩

theorem original_slice_pointwise_seam_basis
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) :
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcS := core_boundary_conditions w.surface.core
  ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
    (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
      (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
    ∀ z : Circle,
      let pF := SF.boundary.map z
      let pS := w.surface.boundary.map (e z)
      let WF := normalizedInwardField fF bcF pF
      let WS := normalizedInwardField fS bcS pS
      let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
        (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
      let T := deriv (fun r : ℝ =>
        OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
      let AF := mvfderiv boundaryModel
        (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
      let AS := mvfderiv boundaryModel
        (fun p : w.surface.core.carrier => v.embedding p) pS WS
      ∃ B : Basis (Fin 4) ℝ E4, (B : Fin 4 → E4) = ![N, T, AF, AS] := by
  let _ := positiveChartedSpace m hm
  let _ := positive_isManifold m hm
  obtain ⟨Kprime, v, e, hboundary⟩ :=
    original_slice_physical_boundary_alignment m hm h2 w
  refine ⟨Kprime, v, e, hboundary, ?_⟩
  intro z
  let SF := physicalPositiveSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcS := core_boundary_conditions w.surface.core
  let pF : PositiveCarrier m hm := positiveBoundaryCircle m hm z
  let pS := w.surface.boundary.map (e z)
  let WF : TangentSpace boundaryModel pF := normalizedInwardField fF bcF pF
  let WS : TangentSpace boundaryModel pS := normalizedInwardField fS bcS pS
  let D : TangentSpace boundaryModel pF →ₗ[ℝ] E4 :=
    (mvfderiv boundaryModel
      (fun p : PositiveCarrier m hm => OrientedSphereChart.ambientMap p.val) pF).toLinearMap
  let q : E4 := OrientedSphereChart.ambientMap (finalBoundary m hm z)
  let N : E4 := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
    (positiveUnitNormal m hm pF)
  let T : E4 := deriv (fun r : ℝ =>
    OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
  let AF : E4 := D WF
  let AS : E4 := mvfderiv boundaryModel
    (fun p : w.surface.core.carrier => v.embedding p) pS WS
  change ∃ B : Basis (Fin 4) ℝ E4, (B : Fin 4 → E4) = ![N, T, AF, AS]
  obtain ⟨theta, htheta, _⟩ :
      ∃ theta : TangentSpace boundaryModel pF,
        D theta = T ∧ LinearIndependent ℝ ![theta, WF] :=
    physical_boundary_e4_tangent_data m hm z
  have hpair : LinearIndependent ℝ ![T, AF] := physical_boundary_e4_pair m hm z
  have hnormal : (∀ X : TangentSpace boundaryModel pF, N ≠ D X) ∧ ⟪q, N⟫_ℝ = 0 :=
    physical_seifert_boundary_normal_transverse m hm z
  have hradial : ∀ X : TangentSpace boundaryModel pF, ⟪q, D X⟫_ℝ = 0 := by
    have h := physical_seifert_radial_orthogonality m hm
    change ∀ (p : PositiveCarrier m hm) (X : TangentSpace boundaryModel p),
      ⟪OrientedSphereChart.ambientMap p.val,
        mvfderiv boundaryModel
          (fun y : PositiveCarrier m hm => OrientedSphereChart.ambientMap y.val) p X⟫_ℝ = 0 at h
    exact h pF
  let ell : E4 →ₗ[ℝ] ℝ := (innerSL ℝ q).toLinearMap
  have hellN : ell N = 0 := by
    change ⟪q, N⟫_ℝ = 0
    exact hnormal.2
  have hellD : ∀ X : TangentSpace boundaryModel pF, ell (D X) = 0 := by
    intro X
    change ⟪q, D X⟫_ℝ = 0
    exact hradial X
  have hellAS : ell AS < 0 := by
    change ⟪q, AS⟫_ℝ < 0
    have hs := proper_slice_normalized_collar_inner_neg w.surface Kprime v (e z)
    change ⟪v.embedding pS, AS⟫_ℝ < 0 at hs
    have hb : v.embedding pS = q := hboundary z
    rw [hb] at hs
    exact hs
  have hLI4 : LinearIndependent ℝ ![N, T, AF, AS] :=
    four_independent_of_range_kernel D ell N T AF AS theta WF htheta rfl hpair
      hnormal.1 hellN hellD (ne_of_lt hellAS)
  exact basis_of_four_independent N T AF AS hLI4

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSlicePointwiseSeamBasis
