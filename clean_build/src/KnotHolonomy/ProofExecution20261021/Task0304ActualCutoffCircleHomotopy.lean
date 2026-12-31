import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Abel

/-!
SOURCE_ONLY_NOT_LEAN_CHECKED.

A genuine weighted zero extension and its explicit additive-circle homotopy.
The domain is an arbitrary topological space. The open set and continuous
cutoff are GIVEN, with tsupport rho contained in that open set. No compactness,
separation, metrizability, normality, or existence of a cutoff is assumed.

The optional final specialization assumes only the displayed local logarithm
identity. It does not construct a logarithm, cutoff, or normal-circle map for
any original packet. No native Lean execution, kernel credit, registration,
canonical adoption, local normal form, framing, W, or Gauss claim is made.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open Set unitInterval

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy

/-- Literal product on U, and literal zero outside U. -/
private def zeroProduct {X : Type u} [TopologicalSpace X] {U : Set X}
    (rho : C(X, ℝ)) (h : C(U, ℝ)) : X → ℝ := by
  classical
  exact fun x => if hx : x ∈ U then rho x * h ⟨x,hx⟩ else 0

private theorem zeroProduct_on {X : Type u} [TopologicalSpace X] {U : Set X}
    (rho : C(X, ℝ)) (h : C(U, ℝ)) (x : U) :
    zeroProduct rho h x = rho x * h x := by
  classical
  simp [zeroProduct, x.property]

private theorem zeroProduct_off {X : Type u} [TopologicalSpace X] {U : Set X}
    (rho : C(X, ℝ)) (h : C(U, ℝ)) (x : X) (hx : x ∉ U) :
    zeroProduct rho h x = 0 := by
  classical
  simp [zeroProduct, hx]

private theorem zeroProduct_zero {X : Type u} [TopologicalSpace X] {U : Set X}
    (rho : C(X, ℝ)) (h : C(U, ℝ)) (x : X) (hx : rho x = 0) :
    zeroProduct rho h x = 0 := by
  classical
  by_cases hU : x ∈ U <;> simp [zeroProduct, hU, hx]

private theorem zeroProduct_tsupport {X : Type u} [TopologicalSpace X] {U : Set X}
    (rho : C(X, ℝ)) (h : C(U, ℝ)) :
    tsupport (zeroProduct rho h) ⊆ tsupport (rho : X → ℝ) := by
  apply closure_mono
  intro x hx
  change zeroProduct rho h x ≠ 0 at hx
  change rho x ≠ 0
  intro hrho
  exact hx (zeroProduct_zero rho h x hrho)

/-- Continuity is checked only where H has topological support. There H lies
inside U and pulls back to the actual continuous product. Outside tsupport H,
the existing support theorem uses local equality to the zero function. -/
private theorem continuous_zeroProduct {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) :
    Continuous (zeroProduct rho h) := by
  have hpull : zeroProduct rho h ∘ (Subtype.val : U → X) =
      fun z : U => rho z.val * h z := by
    funext z
    exact zeroProduct_on rho h z
  have hcont : Continuous (zeroProduct rho h ∘ (Subtype.val : U → X)) := by
    rw [hpull]
    exact (rho.continuous.comp continuous_subtype_val).mul h.continuous
  apply continuous_of_tsupport
  intro x hx
  have hxU : x ∈ U := hsupport (zeroProduct_tsupport rho h hx)
  exact ((hU.isOpenEmbedding_subtypeVal).continuousAt_iff
    (x := (⟨x,hxU⟩ : U))).mp hcont.continuousAt

/-- The actual continuous weighted zero extension; the continuity proof uses
only openness and the stated support inclusion. -/
def cutoffRealExtension {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) : C(X, ℝ) where
  toFun := zeroProduct rho h
  continuous_toFun := continuous_zeroProduct hU rho h hsupport

theorem cutoffRealExtension_on {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (x : U) :
    cutoffRealExtension hU rho h hsupport x = rho x * h x :=
  zeroProduct_on rho h x

theorem cutoffRealExtension_off {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (x : X) (hx : x ∉ U) :
    cutoffRealExtension hU rho h hsupport x = 0 :=
  zeroProduct_off rho h x hx

theorem cutoffRealExtension_zero {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (x : X) (hx : rho x = 0) :
    cutoffRealExtension hU rho h hsupport x = 0 :=
  zeroProduct_zero rho h x hx

theorem cutoffRealExtension_tsupport {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) :
    tsupport (cutoffRealExtension hU rho h hsupport : X → ℝ) ⊆
      tsupport (rho : X → ℝ) :=
  zeroProduct_tsupport rho h

/-- The literal endpoint F - q(H), where q is the standard real quotient. -/
def cutoffCircleEndpoint {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) : C(X, AddCircle (1 : ℝ)) where
  toFun x := F x - (cutoffRealExtension hU rho h hsupport x : AddCircle (1 : ℝ))
  continuous_toFun := F.continuous.sub
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (cutoffRealExtension hU rho h hsupport).continuous)

/-- A genuine jointly continuous homotopy, with the actual product t * H.
No homotopy provider is among its inputs. -/
def cutoffCircleHomotopy {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) :
    F.Homotopy (cutoffCircleEndpoint hU F rho h hsupport) where
  toFun z := F z.2 -
    (((z.1 : ℝ) * cutoffRealExtension hU rho h hsupport z.2 : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := (F.continuous.comp continuous_snd).sub
    ((AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_subtype_val.comp continuous_fst).mul
        ((cutoffRealExtension hU rho h hsupport).continuous.comp continuous_snd)))
  map_zero_left x := by
    change F x - (((0 : ℝ) * cutoffRealExtension hU rho h hsupport x : ℝ) :
      AddCircle (1 : ℝ)) = F x
    simp only [zero_mul, AddCircle.coe_zero, sub_zero]
  map_one_left x := by
    change F x - (((1 : ℝ) * cutoffRealExtension hU rho h hsupport x : ℝ) :
      AddCircle (1 : ℝ)) =
        F x - (cutoffRealExtension hU rho h hsupport x : AddCircle (1 : ℝ))
    rw [one_mul]

theorem cutoffCircleHomotopy_formula {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (t : I) (x : X) :
    cutoffCircleHomotopy hU F rho h hsupport (t,x) =
      F x - (((t : ℝ) * cutoffRealExtension hU rho h hsupport x : ℝ) :
        AddCircle (1 : ℝ)) := rfl

theorem cutoffCircleHomotopy_fixed {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (x : X) (hx : rho x = 0) (t : I) :
    cutoffCircleHomotopy hU F rho h hsupport (t,x) = F x := by
  rw [cutoffCircleHomotopy_formula, cutoffRealExtension_zero hU rho h hsupport x hx,
    mul_zero, AddCircle.coe_zero, sub_zero]

theorem cutoffCircleEndpoint_fixed {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (x : X) (hx : rho x = 0) :
    cutoffCircleEndpoint hU F rho h hsupport x = F x := by
  change F x - (cutoffRealExtension hU rho h hsupport x : AddCircle (1 : ℝ)) = F x
  rw [cutoffRealExtension_zero hU rho h hsupport x hx, AddCircle.coe_zero, sub_zero]

theorem cutoffCircleEndpoint_one {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U) (x : X) (hx : x ∈ U) (hrho : rho x = 1) :
    cutoffCircleEndpoint hU F rho h hsupport x =
      F x - (h ⟨x,hx⟩ : AddCircle (1 : ℝ)) := by
  have hH : cutoffRealExtension hU rho h hsupport x = h ⟨x,hx⟩ := by
    simpa only [hrho, one_mul] using
      cutoffRealExtension_on hU rho h hsupport (⟨x,hx⟩ : U)
  change F x - (cutoffRealExtension hU rho h hsupport x : AddCircle (1 : ℝ)) = _
  rw [hH]

/-- Optional pointwise logarithm specialization. No continuity assumption on
 theta is needed for this equality, and no logarithm/cutoff is supplied for P. -/
theorem cutoffCircleEndpoint_log {X : Type u} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
    (rho : C(X, ℝ)) (h : C(U, ℝ))
    (hsupport : tsupport (rho : X → ℝ) ⊆ U)
    (theta : U → AddCircle (1 : ℝ))
    (hlog : ∀ z : U, F z - theta z = (h z : AddCircle (1 : ℝ)))
    (x : X) (hx : x ∈ U) (hrho : rho x = 1) :
    cutoffCircleEndpoint hU F rho h hsupport x = theta ⟨x,hx⟩ := by
  rw [cutoffCircleEndpoint_one hU F rho h hsupport x hx hrho]
  have Hlog : F x - theta ⟨x,hx⟩ = (h ⟨x,hx⟩ : AddCircle (1 : ℝ)) := hlog ⟨x,hx⟩
  rw [← Hlog]
  abel

-- Named full-context type guards for the three actual public DATA objects.
theorem cutoffRealExtension_DATA_GUARD :
    ((@cutoffRealExtension : ∀ {X : Type u} [TopologicalSpace X] {U : Set X},
      IsOpen U → (rho : C(X, ℝ)) → C(U, ℝ) →
        tsupport (rho : X → ℝ) ⊆ U → C(X, ℝ)) = @cutoffRealExtension) := rfl

theorem cutoffCircleEndpoint_DATA_GUARD :
    ((@cutoffCircleEndpoint : ∀ {X : Type u} [TopologicalSpace X] {U : Set X},
      IsOpen U → C(X, AddCircle (1 : ℝ)) → (rho : C(X, ℝ)) → C(U, ℝ) →
        tsupport (rho : X → ℝ) ⊆ U → C(X, AddCircle (1 : ℝ))) =
          @cutoffCircleEndpoint) := rfl

theorem cutoffCircleHomotopy_DATA_GUARD :
    ((@cutoffCircleHomotopy : ∀ {X : Type u} [TopologicalSpace X] {U : Set X}
      (hU : IsOpen U) (F : C(X, AddCircle (1 : ℝ)))
      (rho : C(X, ℝ)) (h : C(U, ℝ)) (hsupport : tsupport (rho : X → ℝ) ⊆ U),
      F.Homotopy (cutoffCircleEndpoint hU F rho h hsupport)) =
        @cutoffCircleHomotopy) := rfl

end KnotHolonomy.ProofExecution20261021.Task0304ActualCutoffCircleHomotopy
