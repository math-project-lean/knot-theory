import KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition

/-!
Continuity of the literal original SmoothMetric on the Euclidean base.

The tensor is evaluated through the original fromTangentSpace maps.  Its
continuity is derived from the original coefficients_smooth field in the
actual self chart, then finite basis expansion.  No tensor-continuity or
desired metric-limit hypothesis is added to the geometric contract.

This candidate supplies the base-tensor part of the actual axis metric
limit.  It does not assert any vanishing chart jet or connection identity.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalTransition

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The original coefficient smoothness, in the actual Euclidean self chart.
The derivative of that self chart retains exactly the original tangent
identification rather than introducing a different bilinear tensor. -/
theorem euclideanMetric_coefficient_continuous
    (b : SmoothMetric (n := 2) (Model 2)) (i j : Fin 2) :
    Continuous (fun x : Model 2 => b.tensor x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e j))) := by
  have h := b.coefficients_smooth (0 : Model 2) i j
  have hs : ContDiff ℝ ∞ (fun x : Model 2 => b.tensor x
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e j))) := by
    apply contDiffOn_univ.mp
    simpa [chartFrame] using h
  exact hs.continuous

/-- Finite expansion of the SAME original tangent tensor, with all actual
tangent identifications explicit. -/
theorem euclideanMetric_tensor_coordinates
    (b : SmoothMetric (n := 2) (Model 2)) (x u v : Model 2) :
    b.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) =
      u 0 * v 0 * b.tensor x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 0))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 0)) +
      u 0 * v 1 * b.tensor x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 0))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 1)) +
      u 1 * v 0 * b.tensor x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 1))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 0)) +
      u 1 * v 1 * b.tensor x
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 1))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e 1)) := by
  let T := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm
  have hu : T u = u 0 • T (e 0) + u 1 • T (e 1) := by
    conv_lhs => rw [basis_decomposition u]
    simp only [map_add, map_smul]
  have hv : T v = v 0 • T (e 0) + v 1 • T (e 1) := by
    conv_lhs => rw [basis_decomposition v]
    simp only [map_add, map_smul]
  change b.tensor x (T u) (T v) = _
  rw [hu, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Joint scalar continuity for the original metric evaluated on two actual
moving base tangent vectors.  It follows from the original coefficient
smoothness and ordinary finite-dimensional bilinearity. -/
theorem euclideanMetric_tensor_tendsto
    {ι : Type*} (l : Filter ι) (b : SmoothMetric (n := 2) (Model 2))
    (X U V : ι → Model 2) (x u v : Model 2)
    (hX : Tendsto X l (𝓝 x)) (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun k => b.tensor (X k)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (X k)).symm (U k))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (X k)).symm (V k))) l
      (𝓝 (b.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v))) := by
  have huc (i : Fin 2) : Tendsto (fun k => U k i) l (𝓝 (u i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).tendsto u).comp hU
  have hvc (i : Fin 2) : Tendsto (fun k => V k i) l (𝓝 (v i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).tendsto v).comp hV
  have hbc (i j : Fin 2) : Tendsto (fun k => b.tensor (X k)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (X k)).symm (e i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (X k)).symm (e j))) l
      (𝓝 (b.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (e j)))) :=
    ((euclideanMetric_coefficient_continuous b i j).tendsto x).comp hX
  have hsum :=
    (((((huc 0).mul (hvc 0)).mul (hbc 0 0)).add
      (((huc 0).mul (hvc 1)).mul (hbc 0 1))).add
      (((huc 1).mul (hvc 0)).mul (hbc 1 0))).add
      (((huc 1).mul (hvc 1)).mul (hbc 1 1))
  convert hsum using 1
  · funext k
    exact euclideanMetric_tensor_coordinates b (X k) (U k) (V k)
  · rw [euclideanMetric_tensor_coordinates b x u v]

end KnotHolonomy.ContractRevision20261025.NativeEuclideanBaseMetric
