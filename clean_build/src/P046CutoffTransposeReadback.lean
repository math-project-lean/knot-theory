import P046CutoffCoefficientData

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Function Filter
open scoped Topology ContDiff BigOperators InnerProductSpace SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 P038.Cutoffs

namespace P046.LocalTranspose

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r : ℕ}
  (c : NestedCutoffs A i K)

/-- A test supported in the middle carrier sees exactly the original
coefficient-adjoint product, even outside the chart and across its boundary. -/
theorem cutoff_adjoint_product_eq
    (C : A.Model → NativeE r →L[ℝ] NativeE r)
    (hC : ContDiffOn ℝ ∞ C (A.domain i))
    (g : Test A.dimension r) (hg : tsupport g ⊆ c.middle.carrier) :
    (fun x => ((cutoffCoefficient c.outer C hC).value x).adjoint (g x)) =
      (fun x => (C x).adjoint (g x)) := by
  funext x
  by_cases hx : x ∈ c.middle.carrier
  · rw [cutoffCoefficient_on_plateau c.outer C hC x (c.outer.contains hx)]
  · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hg h))
    simp only [hg0,map_zero]

theorem cutoff_adjoint_product_fderiv_eq
    (C : A.Model → NativeE r →L[ℝ] NativeE r)
    (hC : ContDiffOn ℝ ∞ C (A.domain i))
    (g : Test A.dimension r) (hg : tsupport g ⊆ c.middle.carrier) (x : A.Model) :
    fderiv ℝ (fun y => ((cutoffCoefficient c.outer C hC).value y).adjoint (g y)) x =
      fderiv ℝ (fun y => (C y).adjoint (g y)) x := by
  rw [cutoff_adjoint_product_eq c C hC g hg]

def originalDifferential
    (C : Fin A.dimension → A.Model → NativeE r →L[ℝ] NativeE r)
    (C₀ : A.Model → NativeE r →L[ℝ] NativeE r)
    (u : A.Model → NativeE r) (x : A.Model) : NativeE r :=
  (∑ j, C j x (fderiv ℝ u x (EuclideanSpace.single j 1))) + C₀ x (u x)

/-- The literal variable-coefficient divergence-form adjoint. In particular,
the derivative of the leading coefficient has not been dropped. -/
def originalFormalTranspose
    (C : Fin A.dimension → A.Model → NativeE r →L[ℝ] NativeE r)
    (C₀ : A.Model → NativeE r →L[ℝ] NativeE r)
    (g : A.Model → NativeE r) (x : A.Model) : NativeE r :=
  (C₀ x).adjoint (g x) -
    ∑ j, fderiv ℝ (fun y => (C j y).adjoint (g y)) x (EuclideanSpace.single j 1)

theorem cutoff_formalTranspose_eq_original
    (C : Fin A.dimension → A.Model → NativeE r →L[ℝ] NativeE r)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
    (C₀ : A.Model → NativeE r →L[ℝ] NativeE r)
    (hC₀ : ContDiffOn ℝ ∞ C₀ (A.domain i))
    (g : Test A.dimension r) (hg : tsupport g ⊆ c.middle.carrier) (x : A.Model) :
    formalTranspose (fun j => cutoffCoefficient c.outer (C j) (hC j))
      (cutoffCoefficient c.outer C₀ hC₀) g x = originalFormalTranspose C C₀ g x := by
  rw [formalTranspose_apply]
  rw [congrFun (cutoff_adjoint_product_eq c C₀ hC₀ g hg) x]
  unfold originalFormalTranspose
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [cutoff_adjoint_product_eq c (C j) (hC j) g hg]

/-- Actual local IBP for the original coefficients. Only the test has to be
supported in the E16 middle carrier. The original field is any C1 field.
This is the metric/density-normalized d-to-delta port: the local chart volume
and the physical inner-product readback can be substituted directly. -/
theorem integral_original_differential_formalTranspose
    (C : Fin A.dimension → A.Model → NativeE r →L[ℝ] NativeE r)
    (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
    (C₀ : A.Model → NativeE r →L[ℝ] NativeE r)
    (hC₀ : ContDiffOn ℝ ∞ C₀ (A.domain i))
    (u : A.Model → NativeE r) (hu : Differentiable ℝ u)
    (hdu : Continuous (fderiv ℝ u))
    (g : Test A.dimension r) (hg : tsupport g ⊆ c.middle.carrier) :
    (∫ x, inner ℝ (originalDifferential C C₀ u x) (g x)) =
      ∫ x, inner ℝ (u x) (originalFormalTranspose C C₀ g x) := by
  let Cp := fun j => cutoffCoefficient c.outer (C j) (hC j)
  let Zp := cutoffCoefficient c.outer C₀ hC₀
  have he (x : A.Model) :
      inner ℝ (originalDifferential C C₀ u x) (g x) =
        inner ℝ (differential Cp Zp u x) (g x) := by
    by_cases hx : x ∈ c.middle.carrier
    · have hj (j : Fin A.dimension) : (Cp j).value x = C j x :=
        cutoffCoefficient_on_plateau c.outer (C j) (hC j) x (c.outer.contains hx)
      have hz : Zp.value x = C₀ x :=
        cutoffCoefficient_on_plateau c.outer C₀ hC₀ x (c.outer.contains hx)
      simp only [originalDifferential,differential,hj,hz]
    · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hg h))
      simp only [hg0,inner_zero_right]
  calc
    _ = ∫ x, inner ℝ (differential Cp Zp u x) (g x) :=
      integral_congr_ae (Eventually.of_forall he)
    _ = ∫ x, inner ℝ (u x) (formalTranspose Cp Zp g x) :=
      integral_differential_formalTranspose Cp Zp u hu hdu g
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => congrArg (inner ℝ (u x))
        (cutoff_formalTranspose_eq_original c C hC C₀ hC₀ g hg x)

end P046.LocalTranspose
