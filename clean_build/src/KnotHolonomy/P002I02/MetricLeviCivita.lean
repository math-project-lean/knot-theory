import KnotHolonomy.P002I02.MetricChristoffelIntrinsic

/-!
The Christoffel field constructed from the same metric is torsion free and
metric compatible. These properties, including uniqueness, are consequences
of its proved Koszul formula. They are not extra inputs to the construction.
The statement is in the literal native coordinate and tensor-slot convention.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff

namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306

universe u
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
variable (g : NativeMetricData A)

/-- The coordinate torsion vanishes for the constructed metric connection. -/
theorem metricChristoffel_torsionFree (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (u v : A.Model) :
    metricChristoffel g i x u v = metricChristoffel g i x v u := by
  apply nativeMetric_eq_of_pairing g i x hx
  intro w
  rw [metricChristoffel_Koszul g i x hx, metricChristoffel_Koszul g i x hx,
    nativeMetricDerivative_symmetric g i x hx w u v]
  ring

/-- Metric compatibility is derived, with the derivative direction in the
first slot of the same Christoffel coefficient. -/
theorem metricChristoffel_metricCompatible (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i) (u v w : A.Model) :
    (fderiv ℝ (g.tensor i) x u) v w =
      g.tensor i x (metricChristoffel g i x u v) w +
        g.tensor i x v (metricChristoffel g i x u w) := by
  rw [g.symmetric i x hx v (metricChristoffel g i x u w),
    metricChristoffel_Koszul g i x hx, metricChristoffel_Koszul g i x hx,
    nativeMetricDerivative_symmetric g i x hx u w v]
  ring

/-- At every point the two Levi-Civita properties force the exact constructed
coefficient. No isometry, independent connection, or smoothness assumption
is used to choose a competing coefficient. -/
theorem metricChristoffel_unique_at (i : A.Chart) (x : A.Model)
    (hx : x ∈ A.domain i)
    (Gamma : A.Model →L[ℝ] A.Model →L[ℝ] A.Model)
    (htorsion : ∀ u v, Gamma u v = Gamma v u)
    (hmetric : ∀ u v w, (fderiv ℝ (g.tensor i) x u) v w =
      g.tensor i x (Gamma u v) w + g.tensor i x v (Gamma u w)) :
    Gamma = metricChristoffel g i x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply nativeMetric_eq_of_pairing g i x hx
  intro w
  rw [metricChristoffel_Koszul g i x hx]
  have hu := hmetric u v w
  have hv := hmetric v u w
  have hw := hmetric w u v
  rw [g.symmetric i x hx v (Gamma u w)] at hu
  rw [htorsion v u, g.symmetric i x hx u (Gamma v w)] at hv
  rw [htorsion w u, htorsion w v, g.symmetric i x hx u (Gamma v w)] at hw
  linarith

/-- The given metric determines one and only one torsion-free, compatible
coefficient on each of its original native chart domains. -/
theorem metricChristoffel_unique
    (Gamma : A.Chart → A.Model → A.Model →L[ℝ] A.Model →L[ℝ] A.Model)
    (htorsion : ∀ i x, x ∈ A.domain i → ∀ u v, Gamma i x u v = Gamma i x v u)
    (hmetric : ∀ i x, x ∈ A.domain i → ∀ u v w,
      (fderiv ℝ (g.tensor i) x u) v w =
        g.tensor i x (Gamma i x u v) w + g.tensor i x v (Gamma i x u w))
    (i : A.Chart) :
    EqOn (Gamma i) (metricChristoffel g i) (A.domain i) := by
  intro x hx
  exact metricChristoffel_unique_at g i x hx (Gamma i x)
    (htorsion i x hx) (hmetric i x hx)

#print axioms metricChristoffel_torsionFree
#print axioms metricChristoffel_metricCompatible
#print axioms metricChristoffel_unique_at
#print axioms metricChristoffel_unique

end KnotHolonomy.P002I02
