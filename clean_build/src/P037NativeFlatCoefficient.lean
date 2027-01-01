import P037OriginalSignedFlat
import P026MetricLie
import P026TensorTransport

/-! Actual constant initial-fibre coefficients for a full-native auxiliary
atlas. Local changes of trivialization are the literal identity on V; the
nontrivial original positive finite action is retained separately as
signedTransport. The zero coefficient connection is assembled into a genuine
compactly supported exterior operator, with true native base derivatives in
all alternating slots. The final GG43 export instantiates this construction
on the four literal auxiliary atlases and their physical comparison maps. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter
open scoped ContDiff Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre Geometry.GG17
open GG28Construction GG29Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
variable {M : Type v} [TopologicalSpace M] (A : NativeAtlasData M)

/-- All native charts use the one original physical initial fibre. -/
abbrev nativeFibres : A.Chart → Type u := fun _ => InitialFibre x d S hS hAb anchor

/-- The actual initial metric-Lie data and original orientation, with the
identity coefficient readback in every full-native local chart. -/
def nativeCoefficients : NativeAdjointData A (nativeFibres x d S hS hAb anchor A) where
  finiteDimensional _ := inferInstance
  dimension _ := cap_rank_three S hS hAb anchor
  bracket _ := capBracket S hS hAb anchor
  bracket_skew _ := capBracket_skew S hS hAb anchor
  bracket_jacobi _ := capBracket_jacobi S hS hAb anchor
  deck _ _ := ContinuousLinearEquiv.refl ℝ _
  deck_zero _ _ := rfl
  deck_add _ _ _ _ := rfl
  deck_inner _ _ _ _ := rfl
  deck_bracket _ _ _ _ := rfl
  orientationForm _ := capOrientation S hS hAb anchor
  orientation_nonzero _ := capOrientation_nonzero S hS hAb anchor
  deck_orientation _ _ _ := rfl
  transition _ _ := ContinuousLinearEquiv.refl ℝ _
  transition_smooth _ := contDiffOn_const
  transition_inner _ _ _ _ _ := rfl
  transition_bracket _ _ _ _ _ := rfl

theorem nativeFibres_cast {i j : A.Chart} (h : i = j)
    (v : nativeFibres x d S hS hAb anchor A i) :
    nativeFibreCast (nativeFibres x d S hS hAb anchor A) h v = v := by
  cases h
  rfl

/-- The coefficient laws are proved for every actual atlas law packet. -/
def nativeCoefficientLaws (L : NativeAtlasLaws A) :
    NativeAdjointLaws A L (nativeFibres x d S hS hAb anchor A)
      (nativeCoefficients x d S hS hAb anchor A) where
  identity i z hz v := by
    simp only [nativeFibres_cast]
    rfl
  inverse a z hz v := by
    simp only [nativeFibres_cast]
    rfl
  compose a b h z hz hw v := by
    simp only [nativeFibres_cast]
    rfl
  deck i g z hz v := by
    simp only [nativeFibres_cast]
    rfl
  orientation a z hz v := rfl

/-- Every actual overlap of this constructed trivialization is parallel.
No parallel-arrow hypothesis is added to the construction. -/
theorem nativeCoefficients_parallel :
    ∀ (a : A.Arrow) (z : A.Model), z ∈ A.arrowDomain a →
      fderiv ℝ (fun y => ((nativeCoefficients x d S hS hAb anchor A).transition a y).toContinuousLinearMap) z = 0 := by
  intro a z hz
  simp [nativeCoefficients]

/-- The genuine inverse base differential acts in each alternating slot. -/
def nativeAlternating (k : ℕ) :
    NativeAlternatingTensorData A (nativeFibres x d S hS hAb anchor A)
      (nativeCoefficients x d S hS hAb anchor A) k :=
  alternatingData A _ (nativeCoefficients x d S hS hAb anchor A) k

theorem nativeAlternating_arrow_all_slots (k : ℕ) (a : A.Arrow) (z : A.Model)
    (hz : z ∈ A.arrowDomain a)
    (t : NativeAlternating A.dimension k (InitialFibre x d S hS hAb anchor))
    (w : Fin k → A.Model) :
    ((nativeAlternating x d S hS hAb anchor A k).toNativeLinearTransport.overlap a z t) w =
      t (fun j => (A.derivative a z).symm (w j)) := by
  rw [(nativeAlternating x d S hS hAb anchor A k).overlap_apply a z hz]
  rfl

theorem nativeAlternating_deck_all_slots (k : ℕ) (i : A.Chart)
    (g : ZMod (A.order i)) (z : A.Model) (hz : z ∈ A.domain i)
    (t : NativeAlternating A.dimension k (InitialFibre x d S hS hAb anchor))
    (w : Fin k → A.Model) :
    ((nativeAlternating x d S hS hAb anchor A k).toNativeLinearTransport.deck i g z t) w =
      t (fun j => (A.deckDerivative i g z).symm (w j)) := by
  rw [(nativeAlternating x d S hS hAb anchor A k).deck_apply i g z hz]
  rfl

/-- The full original finite action preserves the same native orientation.
Its local chart representation is not confused with the local order-one
chart deck group. -/
theorem global_positive_deck_orientation (g : ZMod n)
    (v : Fin 3 → InitialFibre x d S hS hAb anchor) :
    capOrientation S hS hAb anchor
      (fun j => signedTransport x d S hS hAb anchor D26 g (v j)) =
        capOrientation S hS hAb anchor v := by
  rw [capOrientation_original, capOrientation_original]
  exact D26.orientation g _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
