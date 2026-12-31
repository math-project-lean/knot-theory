import KnotHolonomy.Dots.Development.ReferenceConnection.SourceForm
import KnotHolonomy.Dots.Development.ReferenceConnection.TubeGeometry

/-!
# A genuine smooth reference connection form on the fixed open knot complement

The source cutoff angular form is pulled through the actual smooth tube inverse.
It is extended by zero outside the actual tube. The strict cutoff margin supplies
identically-zero neighborhoods across the tube edge; no smooth inverse outside
its proved target is used. Support is contained in a smaller punctured tube and
is not asserted compact in the complement.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold Bundle

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections

attribute [local instance] LieRing.ofAssociativeRing

/-- Pull the constructed form through the actual inverse tube tangent map. -/
def tubeReferenceForm (K : Representative) (omega : ℝ) :
    TangentMatrixForm (𝓡 3) (M := Complement K) :=
  manifoldPullback (𝓡 3) sourceModel (sourceReferenceForm K omega) (tubeInverse K)

/-- The actual reference form on the existing open complement, extended by zero. -/
def referenceConnection (K : Representative) (omega : ℝ) :
    TangentMatrixForm (𝓡 3) (M := Complement K) := by
  classical
  exact fun p => if p ∈ puncturedTube K then tubeReferenceForm K omega p else 0

/-- Inside the genuine tube the definition is exactly the actual inverse-tube pullback. -/
theorem referenceConnection_eq_tube (K : Representative) (omega : ℝ) {p : Complement K}
    (hp : p ∈ puncturedTube K) : referenceConnection K omega p = tubeReferenceForm K omega p := by
  simp only [referenceConnection, hp, ↓reduceIte]

/-- The reference form vanishes outside the actual tube by construction. -/
theorem referenceConnection_eq_zero_of_notMem_tube (K : Representative) (omega : ℝ)
    {p : Complement K} (hp : p ∉ puncturedTube K) : referenceConnection K omega p = 0 := by
  simp only [referenceConnection, hp, ↓reduceIte]

/-- Every actual reference coefficient lies in the original real su(2) algebra. -/
theorem referenceConnection_mem_su2 (K : Representative) (omega : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) : referenceConnection K omega p u ∈ su2 := by
  by_cases hp : p ∈ puncturedTube K
  · rw [referenceConnection_eq_tube K omega hp]
    exact sourceReferenceForm_mem_su2 K omega _ _
  · rw [referenceConnection_eq_zero_of_notMem_tube K omega hp, zero_apply]
    exact su2.zero_mem

/-- Vanishing already outside the smaller closed cutoff region supplies the edge collar. -/
theorem referenceConnection_eq_zero_outside_cutoff (K : Representative) (omega : ℝ)
    {p : Complement K} (hp : p ∉ cutoffRegion K) : referenceConnection K omega p = 0 := by
  by_cases ht : p ∈ puncturedTube K
  · rw [referenceConnection_eq_tube K omega ht]
    apply ContinuousLinearMap.ext
    intro u
    change radialCutoff K (tubeInverse K p).2 •
      (sourceAngularForm (tubeInverse K p) (mfderiv (𝓡 3) sourceModel (tubeInverse K) p u) •
        (-omega • H)) = 0
    rw [radialCutoff_tubeInverse_eq_zero K ht hp, zero_smul]
  · exact referenceConnection_eq_zero_of_notMem_tube K omega ht

/-- A careful base-support statement on the punctured complement; compactness is not asserted. -/
theorem referenceConnection_support_subset (K : Representative) (omega : ℝ) :
    {p : Complement K | referenceConnection K omega p ≠ 0} ⊆ cutoffRegion K := by
  intro p hp
  by_contra hc
  exact hp (referenceConnection_eq_zero_outside_cutoff K omega hc)

/-- Actual smoothness of the inverse-tube pullback on its genuine punctured domain. -/
theorem tubeReferenceForm_contMDiffOn (K : Representative) (omega : ℝ) :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => tubeReferenceForm K omega u.proj u.2)
      {u | u.proj ∈ puncturedTube K} :=
  manifoldPullback_contMDiffOn (𝓡 3) sourceModel (sourceReferenceForm K omega) (tubeInverse K)
    (puncturedTube_isOpen K) (tubeInverse_contMDiffOn K)
    (fun _ hp => tubeInverse_normal_ne_zero K hp) (sourceReferenceForm_contMDiffOn K omega)

/-- The reference form is genuinely globally smooth on the actual complement tangent bundle. -/
theorem referenceConnection_contMDiff (K : Representative) (omega : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => referenceConnection K omega u.proj u.2) := by
  have hproj : ContMDiff (𝓡 3).tangent (𝓡 3) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => u.proj) := contMDiff_proj _
  intro u
  by_cases hp : u.proj ∈ puncturedTube K
  · have ho : IsOpen {v : TangentBundle (𝓡 3) (Complement K) | v.proj ∈ puncturedTube K} :=
      (puncturedTube_isOpen K).preimage hproj.continuous
    have hloc := (tubeReferenceForm_contMDiffOn K omega u hp).contMDiffAt (ho.mem_nhds hp)
    apply hloc.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hp] with v hv
    rw [referenceConnection_eq_tube K omega hv]
  · have hc : u.proj ∉ cutoffRegion K := fun h => hp (cutoffRegion_subset_puncturedTube K h)
    have ho : IsOpen {v : TangentBundle (𝓡 3) (Complement K) | v.proj ∉ cutoffRegion K} :=
      (cutoffRegion_isClosed K).isOpen_compl.preimage hproj.continuous
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hc] with v hv
    rw [referenceConnection_eq_zero_outside_cutoff K omega hv, zero_apply]

/-- The literal near-knot normal form, with the actual inverse tangent map shown. -/
theorem referenceConnection_near (K : Representative) (omega : ℝ) {p : Complement K}
    (hp : p ∈ puncturedTube K) (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K)
    (u : TangentSpace (𝓡 3) p) :
    referenceConnection K omega p u =
      sourceAngularForm (tubeInverse K p) (mfderiv (𝓡 3) sourceModel (tubeInverse K) p u) •
        (-omega • H) := by
  rw [referenceConnection_eq_tube K omega hp]
  change sourceReferenceForm K omega (tubeInverse K p)
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) p u) = _
  rw [sourceReferenceForm_near K omega _ hr]
  rfl

end KnotHolonomy.Dots.Development.ReferenceConnection
