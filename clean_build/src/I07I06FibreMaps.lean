import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I06
import I07WeightDensityTransport

/-!
The accepted I06 localizations, as maps on the same chart. The target is
forgotten only into its actual scalar/alternating tensor carrier, so a
derivative can be taken in a fixed ambient vector space. Its star-fixed
property is retained by a separate theorem; it is not replaced by an
unrestricted array. Source and target coordinate ranks remain independent.

The zero extension below is solely a total representative of a map defined
on an open chart. All geometric readbacks are stated at points of that chart.
No original coefficient or formal-adjoint equality is a hypothesis here.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07I06FibreMaps
open NativeChartLocalization I07FirstOrderTransport

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
  (D : I06Data A V B H g)

abbrev SourceCoordinates (i : A.Chart) := EuclideanSpace ℝ (Fin (D.sourceDimension i))
abbrev TargetCoordinates (i : A.Chart) := EuclideanSpace ℝ (Fin (D.targetDimension i))
abbrev RawTarget (i : A.Chart) := V i × NativeAlternating A.dimension 2 (V i)

/-- Literal inclusion of the original genuine target into its tensor carrier. -/
def forgetTarget (i : A.Chart) (x : A.domain i) :
    genuineTargetFibre H g B i x →ₗ[ℝ] RawTarget (V := V) i where
  toFun p := (p.1, p.2.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- I06's actual source localization, with its actual metric density. -/
def sourceAt (i : A.Chart) (x : A.domain i) :
    NativeOrdered A.dimension 1 (V i) →L[ℝ] SourceCoordinates D i :=
  localizeCLM (I06.density D i x) (D.sourceFrame i x)

def sourceInverseAt (i : A.Chart) (x : A.domain i) :
    SourceCoordinates D i →L[ℝ] NativeOrdered A.dimension 1 (V i) :=
  unlocalizeCLM (I06.density D i x) (D.sourceFrame i x)

/-- The genuine target inverse, followed by its literal tensor inclusion.
Continuity follows from its finite-dimensional coordinate domain. -/
def targetInverseAt (i : A.Chart) (x : A.domain i) :
    TargetCoordinates D i →L[ℝ] RawTarget (V := V) i :=
  LinearMap.toContinuousLinearMap
    ((forgetTarget (H := H) (g := g) (B := B) i x).comp
      (unlocalizeCLM (I06.density D i x) (D.targetFrame i x)).toLinearMap)

theorem sourceAt_apply (i : A.Chart) (x : A.domain i)
    (u : NativeOrdered A.dimension 1 (V i)) :
    sourceAt D i x u = localizeFibre (I06.density D i x) (D.sourceFrame i x) u := rfl

theorem targetInverseAt_apply (i : A.Chart) (x : A.domain i)
    (u : TargetCoordinates D i) :
    targetInverseAt D i x u =
      forgetTarget (H := H) (g := g) (B := B) i x
        (unlocalizeFibre (I06.density D i x) (D.targetFrame i x) u) := by
  change forgetTarget (H := H) (g := g) (B := B) i x
      (unlocalizeCLM (I06.density D i x) (D.targetFrame i x) u) = _
  rw [unlocalizeCLM_apply]
  rfl

theorem sourceAt_sourceInverseAt (i : A.Chart) (x : A.domain i)
    (u : SourceCoordinates D i) : sourceAt D i x (sourceInverseAt D i x u) = u := by
  rw [sourceAt_apply]
  change localizeFibre _ _ (unlocalizeCLM _ _ u) = u
  rw [unlocalizeCLM_apply]
  exact localize_unlocalize _ (I06956.metricDensity_positive g i x x.property) _ u

theorem sourceInverseAt_sourceAt (i : A.Chart) (x : A.domain i)
    (u : NativeOrdered A.dimension 1 (V i)) :
    sourceInverseAt D i x (sourceAt D i x u) = u := by
  change unlocalizeCLM _ _ (sourceAt D i x u) = u
  rw [unlocalizeCLM_apply, sourceAt_apply]
  exact unlocalize_localize _ (I06956.metricDensity_positive g i x x.property) _ u

theorem targetInverseAt_selfDual (i : A.Chart) (x : A.domain i)
    (u : TargetCoordinates D i) :
    H.star i x (targetInverseAt D i x u).2 = (targetInverseAt D i x u).2 := by
  rw [targetInverseAt_apply]
  exact (unlocalizeFibre (I06.density D i x) (D.targetFrame i x) u).2.property

/-- The same original source core and the same original chart. -/
theorem sourceAt_core (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) (s : ActualNativeCores.Source A V B R1) (x : A.domain i) :
    sourceAt D i x (s.val i x) =
      sourceCoreLocalization R1 i (I06.density D i) (D.sourceFrame i) s x := rfl

/-- Inverse target localization recovers the actual scalar and genuine SD tensor. -/
theorem targetInverseAt_core (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (i : A.Chart)
    (s : ActualNativeCores.Target A V B Ra H R0) (x : A.domain i) :
    targetInverseAt D i x
      (targetCoreLocalization R0 Ra H g i (I06.density D i) (D.targetFrame i) s x) =
      ((s.1.val i x) Fin.elim0, s.2.val.val i x) := by
  rw [targetInverseAt_apply,
    targetCoreLocalization_inverse R0 Ra H g i _ _ s x
      (I06956.metricDensity_positive g i x x.property)]
  rfl

def source (i : A.Chart) (x : A.Model) :
    NativeOrdered A.dimension 1 (V i) →L[ℝ] SourceCoordinates D i := by
  classical
  exact if hx : x ∈ A.domain i then sourceAt D i ⟨x, hx⟩ else 0

def targetInverse (i : A.Chart) (x : A.Model) :
    TargetCoordinates D i →L[ℝ] RawTarget (V := V) i := by
  classical
  exact if hx : x ∈ A.domain i then targetInverseAt D i ⟨x, hx⟩ else 0

theorem source_on_chart (i : A.Chart) (x : A.domain i) :
    source D i x = sourceAt D i x := by simp [source, x.property]

theorem targetInverse_on_chart (i : A.Chart) (x : A.domain i) :
    targetInverse D i x = targetInverseAt D i x := by simp [targetInverse, x.property]

theorem density_original : I06.density D = NativeChartWeakJets.nativeMetricDensity g := rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07I06FibreMaps
