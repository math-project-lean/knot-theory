import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000

open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric

namespace KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B176:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_08f1d71a2a2d_B176_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem tangentProjection_self (p : S4) :
    S4NativeProjectedConnection.tangentProjection p (p : E5) = 0 := by
  apply (S4NativeProjectedConnection.ambientTangentEquiv p).injective
  apply Subtype.ext
  change S4OutwardNativeOrientation.ambientColumn p (S4NativeProjectedConnection.tangentProjection p (p : E5)) = S4OutwardNativeOrientation.ambientColumn p 0
  have hp : ‖(p : E5)‖ = 1 := norm_eq_of_mem_sphere p
  rw [S4NativeProjectedConnection.projection_values.1 p (p : E5)]
  simp [hp, S4OutwardNativeOrientation.ambientColumn]

run_cmd recordBoundary "RADIAL_PROJECTION_DONE"

theorem projectedField_covariantDerivative :
∀ (z : E5) (p : S4) (u : TangentSpace (𝓡 4) p),
S4NativeProjectedConnection.projectedConnection
  (fun q : S4 => S4NativeProjectedConnection.tangentProjection q z) p u =
  -(inner ℝ (p : E5) z) • u := by
  intro z p u
  let i : S4 → E5 := (↑)
  let c : S4 → ℝ := fun q => inner ℝ (q : E5) z
  let V : S4NativeProjectedConnection.NativeVectorField := fun q : S4 => S4NativeProjectedConnection.tangentProjection q z
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ,E5) ∞ i := contMDiff_coe_sphere
  have hI : MDifferentiableAt (𝓡 4) 𝓘(ℝ,E5) i p :=
    hi.contMDiffAt.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) c p := by
    have heq : c = fun q => (innerSL ℝ z) (i q) := by
      funext q
      simp [c, i, innerSL_apply_apply, real_inner_comm]
    rw [heq]
    exact ((innerSL ℝ z).contMDiff.comp hi).contMDiffAt.mdifferentiableAt (by simp)
  have hV : S4NativeProjectedConnection.ambientField V = (fun _ : S4 => z) - c • i := by
    funext q
    change S4OutwardNativeOrientation.ambientColumn q (S4NativeProjectedConnection.tangentProjection q z) = z - c q • i q
    exact S4NativeProjectedConnection.projection_values.1 q z
  change S4NativeProjectedConnection.projectedConnection.toFun V p u = _
  rw [S4NativeProjectedConnection.projected_data_values.2.2]
  change S4NativeProjectedConnection.tangentProjection p
    (mvfderiv (𝓡 4) (S4NativeProjectedConnection.ambientField V) p u) = _
  rw [hV]
  rw [mvfderiv_sub mdifferentiableAt_const (hc.smul hI),
    mvfderiv_smul hc hI, mvfderiv_const]
  change S4NativeProjectedConnection.tangentProjection p
    (0 - (c p • S4OutwardNativeOrientation.ambientColumn p u + (mvfderiv (𝓡 4) c p u) • (p : E5))) =
      -(c p) • u
  simp only [zero_sub, map_neg, map_add, map_smul,
    S4NativeProjectedConnection.projection_values.2 p u, tangentProjection_self,
    smul_zero, add_zero, neg_smul]

run_cmd recordBoundary "COVARIANT_DERIVATIVE_DONE"

private theorem ambientBasis_sum (x : E5) :
    (∑ j : Fin 5, inner ℝ (EuclideanSpace.single j (1 : ℝ)) x •
      EuclideanSpace.single j (1 : ℝ)) = x := by
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 5) ℝ).sum_repr' x

private theorem projectedCoordinate_inner (p : S4) (j : Fin 5)
    (u : TangentSpace (𝓡 4) p) :
    S4StereographicMetric.roundInner p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ))) u =
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) (S4OutwardNativeOrientation.ambientColumn p u) := by
  change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ))))
    (S4OutwardNativeOrientation.ambientColumn p u) = _
  rw [S4NativeProjectedConnection.projection_values.1 p (EuclideanSpace.single j (1 : ℝ))]
  have hu : inner ℝ (p : E5) (S4OutwardNativeOrientation.ambientColumn p u) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    exact (S4NativeProjectedConnection.ambientTangentEquiv p u).property
  simp [inner_sub_left, inner_smul_left, hu]

theorem projectedCoordinates_radial_and_parseval :
∀ (p : S4),
let X := fun (j : Fin 5) =>
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single j (1 : ℝ));
(∑ j : Fin 5, inner ℝ (p : E5) (EuclideanSpace.single j (1 : ℝ)) • X j) = 0 ∧
(∀ u : TangentSpace (𝓡 4) p,
  (∑ j : Fin 5, S4StereographicMetric.roundInner p (X j) u • X j) = u) := by
  intro p
  dsimp only
  constructor
  · have hRadial :
        (∑ j : Fin 5, inner ℝ (p : E5) (EuclideanSpace.single j (1 : ℝ)) •
          EuclideanSpace.single j (1 : ℝ)) = (p : E5) := by
      simpa only [real_inner_comm] using ambientBasis_sum (p : E5)
    simp_rw [← map_smul (S4NativeProjectedConnection.tangentProjection p)]
    rw [← map_sum, hRadial]
    exact tangentProjection_self p
  · intro u
    simp_rw [projectedCoordinate_inner, ← map_smul (S4NativeProjectedConnection.tangentProjection p)]
    rw [← map_sum, ambientBasis_sum]
    exact S4NativeProjectedConnection.projection_values.2 p u

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
