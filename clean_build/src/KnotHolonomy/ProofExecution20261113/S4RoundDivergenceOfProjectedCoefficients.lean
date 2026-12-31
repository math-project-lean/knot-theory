import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4ProjectedCoordinateCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4RoundWeightedDivergence
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open Set Function Filter Bundle Manifold Module
open KnotHolonomy.ProofExecution20261113
open S4StereographicMetric
open scoped BigOperators Manifold ContDiff Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.S4RoundDivergenceOfProjectedCoefficients

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B257:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2b10282a8483_B257_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B257" then
    IO.FS.withFile "B257_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Tangent (p : S4) := TangentSpace (𝓡 4) p
private abbrev Field := (p : S4) → Tangent p
private abbrev coordinate (i : Fin 5) : E5 := EuclideanSpace.single i (1 : ℝ)
private abbrev projected (p : S4) (i : Fin 5) : Tangent p :=
  S4NativeProjectedConnection.tangentProjection p (coordinate i)
private abbrev radial (p : S4) (i : Fin 5) : ℝ := inner ℝ (p : E5) (coordinate i)
private abbrev coefficient (V : Field) (i : Fin 5) (p : S4) : ℝ :=
  roundInner p (projected p i) (V p)
private abbrev conn := S4NativeProjectedConnection.projectedConnection

private theorem ambient_field_smooth (V : Field)
    (hV : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p))) :
    ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ (S4NativeProjectedConnection.ambientField V) := by
  have hIncl : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) := contMDiff_coe_sphere
  have hDerivative : ContMDiff (𝓡 4).tangent (𝓘(ℝ, E5)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5)) :=
    hIncl.contMDiff_tangentMap (by simp)
  have hFiber : ContMDiff (𝓘(ℝ, E5)).tangent 𝓘(ℝ, E5) ∞
      (fun z : TangentBundle 𝓘(ℝ, E5) E5 => z.2) :=
    contMDiff_snd_tangentBundle_modelSpace E5 𝓘(ℝ, E5)
  exact hFiber.comp (hDerivative.comp hV)

private theorem projected_coefficient_ambient (V : Field) (i : Fin 5) (p : S4) :
    coefficient V i p = inner ℝ (coordinate i) (S4NativeProjectedConnection.ambientField V p) := by
  change inner ℝ (S4OutwardNativeOrientation.ambientColumn p (projected p i))
    (S4OutwardNativeOrientation.ambientColumn p (V p)) = _
  rw [S4NativeProjectedConnection.projection_values.1 p (coordinate i)]
  have hOrthogonal : inner ℝ (p : E5)
      (S4OutwardNativeOrientation.ambientColumn p (V p)) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    exact (S4NativeProjectedConnection.ambientTangentEquiv p (V p)).property
  simp [inner_sub_left, inner_smul_left, hOrthogonal]

-- Use a genuine real linear functional on the native tangent space for the trace.
private def roundFunctional (p : S4) (v : Tangent p) : Tangent p →ₗ[ℝ] ℝ :=
  (innerSL ℝ (S4OutwardNativeOrientation.ambientColumn p v)).toLinearMap.comp
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) p).toLinearMap

private theorem roundFunctional_apply (p : S4) (v u : Tangent p) :
    roundFunctional p v u = roundInner p u v := by
  change roundInner p v u = roundInner p u v
  exact real_inner_comm _ _

private theorem round_inner_comm (p : S4) (u v : Tangent p) :
    roundInner p u v = roundInner p v u := real_inner_comm _ _

private theorem smooth_connection_sum (s : Finset (Fin 5)) (F : Fin 5 → Field)
    (hF : ∀ i, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (F i q))) (p : S4) :
    conn (fun q => ∑ i ∈ s, F i q) p = ∑ i ∈ s, conn (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hZero : (fun q : S4 => (0 : Tangent q)) = (0 : Field) := by
      funext q
      exact (Pi.zero_apply q).symm
    simpa only [Finset.sum_empty, hZero] using conn.isCovariantDerivativeOnUniv.zero (x := p)
  | @insert i s hi ih =>
    have hSmooth : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q : S4 => Bundle.TotalSpace.mk' E4 q (∑ j ∈ s, F j q)) :=
      ContMDiff.sum_section (fun j _ => hF j)
    have hEq : (fun q : S4 => ∑ j ∈ insert i s, F j q) =
        F i + (fun q : S4 => ∑ j ∈ s, F j q) := by
      funext q
      simp only [Finset.sum_insert hi, Pi.add_apply]
    rw [hEq, conn.isCovariantDerivativeOnUniv.add
      ((hF i).mdifferentiableAt (by simp)) (hSmooth.mdifferentiableAt (by simp)),
      ih, Finset.sum_insert hi]

run_cmd recordBoundary "AMBIENT_COEFFICIENTS_AND_CONNECTION_LINEARITY_END"

private theorem differentiated_reconstruction (V : Field)
    (hf : ∀ i : Fin 5, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coefficient V i))
    (hReconstruction : ∀ p : S4, (∑ i : Fin 5, coefficient V i p • projected p i) = V p)
    (hRadial : ∀ p : S4, (∑ i : Fin 5, radial p i * coefficient V i p) = 0)
    (p : S4) (v : Tangent p) :
    conn V p v = ∑ i : Fin 5, mvfderiv (𝓡 4) (coefficient V i) p v • projected p i := by
  let f := coefficient V
  let W (i : Fin 5) : Field := fun q => f i q • projected q i
  have hX (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (projected q i)) :=
    S4TwistedDiracSmooth.projected_constant_field_smooth (coordinate i)
  have hW (i : Fin 5) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q : S4 => Bundle.TotalSpace.mk' E4 q (W i q)) :=
    (hf i).smul_section (hX i)
  have hEval (i : Fin 5) :
      conn (W i) p v =
        mvfderiv (𝓡 4) (f i) p v • projected p i + (-(radial p i * f i p)) • v := by
    have hLeibniz := conn.isCovariantDerivativeOnUniv.leibniz
      (σ := fun q => projected q i) (g := f i) (x := p)
      ((hX i).mdifferentiableAt (by simp)) ((hf i).mdifferentiableAt (by simp))
    have hAt := congrArg (fun L : Tangent p →L[ℝ] Tangent p => L v) hLeibniz
    change conn (W i) p v =
      f i p • conn (fun q => projected q i) p v +
        mvfderiv (𝓡 4) (f i) p v • projected p i at hAt
    have hFrame : conn (fun q => projected q i) p v = -(radial p i) • v :=
      S4ProjectedCoordinateCovariantDerivative.projectedField_covariantDerivative (coordinate i) p v
    rw [hAt, hFrame, smul_smul, mul_neg, mul_comm (f i p) (radial p i), add_comm]
  calc
    conn V p v = conn (fun q => ∑ i : Fin 5, W i q) p v :=
      congrArg (fun F : Field => conn F p v) (funext hReconstruction).symm
    _ = ∑ i : Fin 5, conn (W i) p v := by
      rw [smooth_connection_sum Finset.univ W hW p, sum_apply]
    _ = ∑ i : Fin 5, mvfderiv (𝓡 4) (f i) p v • projected p i := by
      have hRad : (∑ i : Fin 5, radial p i * f i p) = 0 := hRadial p
      simp only [hEval, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_neg_distrib,
        hRad, neg_zero, zero_smul, add_zero]

run_cmd recordBoundary "NATIVE_RECONSTRUCTION_DIFFERENTIATED"

theorem round_divergence_projected_coefficient_laws :
    ∀ (V : (p : S4) → TangentSpace (𝓡 4) p),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞
          (fun p : S4 => Bundle.TotalSpace.mk' E4 p (V p)) →
        let X := fun (p : S4) (i : Fin 5) =>
          S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
        let c := fun (p : S4) (i : Fin 5) =>
          inner ℝ (p : E5) (EuclideanSpace.single i (1 : ℝ));
        let f := fun (i : Fin 5) (p : S4) => roundInner p (X p i) (V p);
        (∀ i : Fin 5, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
        (∀ p : S4, (∑ i : Fin 5, f i p • X p i) = V p ∧
          (∑ i : Fin 5, c p i * f i p) = 0) ∧
        (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          S4NativeProjectedConnection.projectedConnection V p v =
            ∑ i : Fin 5, mvfderiv (𝓡 4) (f i) p v • X p i) ∧
        (∀ p : S4, S4RoundWeightedDivergence.roundDivergence V p =
          ∑ i : Fin 5, (mvfderiv (𝓡 4) (f i) p (X p i) - 4 * c p i * f i p)) := by
  intro V hV
  let f := coefficient V
  have hf (i : Fin 5) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f i) := by
    have hEq : f i = fun p => inner ℝ (coordinate i) (S4NativeProjectedConnection.ambientField V p) :=
      funext (projected_coefficient_ambient V i)
    rw [hEq]
    exact (innerSL ℝ (coordinate i)).contMDiff.comp (ambient_field_smooth V hV)
  have hFrame (p : S4) := S4ProjectedCoordinateCovariantDerivative.projectedCoordinates_radial_and_parseval p
  have hReconstruct (p : S4) : (∑ i : Fin 5, f i p • projected p i) = V p :=
    (hFrame p).2 (V p)
  have hRadial (p : S4) : (∑ i : Fin 5, radial p i * f i p) = 0 := by
    have h := congrArg (roundFunctional p (V p)) (hFrame p).1
    change roundFunctional p (V p) (∑ i : Fin 5, radial p i • projected p i) =
      roundFunctional p (V p) 0 at h
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul, roundFunctional_apply] using h
  have hConn (p : S4) (v : Tangent p) :
      conn V p v = ∑ i : Fin 5, mvfderiv (𝓡 4) (f i) p v • projected p i :=
    differentiated_reconstruction V hf hReconstruct hRadial p v
  refine ⟨hf, fun p => ⟨hReconstruct p, hRadial p⟩, hConn, ?_⟩
  intro p
  let d (i : Fin 5) : Tangent p →L[ℝ] ℝ := mvfderiv (𝓡 4) (f i) p
  have hFrame' (i : Fin 5) :
      (∑ j : Fin 5, roundInner p (projected p i) (projected p j) • projected p j) = projected p i := by
    simpa only [round_inner_comm p (projected p i)] using (hFrame p).2 (projected p i)
  change S4RoundWeightedDivergence.roundDivergence V p =
    ∑ i : Fin 5, (d i (projected p i) - 4 * radial p i * f i p)
  calc
    S4RoundWeightedDivergence.roundDivergence V p =
        ∑ j : Fin 5, ∑ i : Fin 5, d i (projected p j) *
          roundInner p (projected p i) (projected p j) := by
      rw [(S4RoundWeightedDivergence.roundDivergence_exact V).1 p]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hConn]
      change roundInner p (∑ i : Fin 5, d i (projected p j) • projected p i) (projected p j) = _
      simp only [← roundFunctional_apply, map_sum, map_smul, smul_eq_mul]
    _ = ∑ i : Fin 5, d i (projected p i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg (d i) (hFrame' i)
    _ = ∑ i : Fin 5, (d i (projected p i) - 4 * radial p i * f i p) := by
      simp_rw [mul_assoc (4 : ℝ)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hRadial p, mul_zero, sub_zero]

run_cmd recordBoundary "EXACT_ROUND_DIVERGENCE_TRACE_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4RoundDivergenceOfProjectedCoefficients
