import KnotHolonomy.Handoff20261011.BirthGlobalGaugeFromBaseline
import KnotHolonomy.Handoff20261011.BirthTargetRepresentationSmooth

/-!
# The full target representation realized from the retained native baseline

The original native reconstruction is applied on the proved full convex
parameter interval.  Its initial form is literally the caller's D.form.
This constructs the whole original flat family.  A whole-interval collar
normalizing gauge and its singular L2 properties are separate obligations.
No equality with the old, independently parameterized local reconstruction
away from birth is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence

namespace KnotHolonomy.Handoff20261011

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (m : ℕ) (hm : 2 ≤ m)
  (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
  (D : BirthAbelianBaseline K b m hm e)

/-- The genuine full representation on the unchanged based complement group. -/
def fullComplementRepresentation (t : fullBirthParameterOpen m hm) :
    FundamentalGroup (Complement K) b →* SU2 :=
  (fullBirthRepresentation m hm t).comp e.toMonoidHom

theorem fullComplementRepresentation_word_contMDiff
    (γ : FundamentalGroup (Complement K) b) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : fullBirthParameterOpen m hm =>
        (fullComplementRepresentation K b m hm e t γ : Matrix2)) :=
  fullBirthRepresentation_word_contMDiff m hm (e γ)

theorem fullComplementRepresentation_initial :
    fullComplementRepresentation K b m hm e ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
      birthComplementRepresentation K b m hm e (birthParameterZero m hm) := by
  unfold fullComplementRepresentation
  rw [fullBirthRepresentation_zero, birthComplementRepresentation_zero]

theorem baseline_fullRepresentation_holonomy_initial :
    complementFlatHolonomy K D.form D.mem_su2 D.smooth D.flat b =
      fullComplementRepresentation K b m hm e ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ := by
  rw [fullComplementRepresentation_initial]
  exact D.holonomy

/-- The whole original form is constructed with the same literal D.form. -/
def baselineFullOriginalForm (t : fullBirthParameterOpen m hm) :
    TangentMatrixForm (𝓡 3) (M := Complement K) :=
  complementBasedFamilyForm K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat t

theorem baselineFullOriginalForm_mem_su2 (t : fullBirthParameterOpen m hm)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    baselineFullOriginalForm K b p m hm e D t x v ∈ su2 :=
  complementBasedFamilyForm_su2 K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat t x v

theorem baselineFullOriginalForm_contMDiff (t : fullBirthParameterOpen m hm) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        baselineFullOriginalForm K b p m hm e D t z.proj z.2) :=
  complementBasedFamilyForm_contMDiff K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat (baseline_fullRepresentation_holonomy_initial K b m hm e D) t

theorem baselineFullOriginalForm_flat (t : fullBirthParameterOpen m hm) (x : Complement K) :
    complementCurvature K (baselineFullOriginalForm K b p m hm e D t) x = 0 :=
  complementBasedFamilyForm_flat K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat (baseline_fullRepresentation_holonomy_initial K b m hm e D) t x

theorem baselineFullOriginalForm_joint_contMDiff :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × fullBirthParameterOpen m hm =>
        baselineFullOriginalForm K b p m hm e D z.2 z.1.proj z.1.2) :=
  complementBasedFamilyForm_joint_contMDiff K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat (baseline_fullRepresentation_holonomy_initial K b m hm e D)

theorem baselineFullOriginalForm_holonomy (t : fullBirthParameterOpen m hm) :
    complementFlatHolonomy K (baselineFullOriginalForm K b p m hm e D t)
      (baselineFullOriginalForm_mem_su2 K b p m hm e D t)
      (baselineFullOriginalForm_contMDiff K b p m hm e D t)
      (baselineFullOriginalForm_flat K b p m hm e D t) b =
        fullComplementRepresentation K b m hm e t :=
  complementBasedFamilyForm_holonomy K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat (baseline_fullRepresentation_holonomy_initial K b m hm e D) t

theorem baselineFullOriginalForm_initial :
    baselineFullOriginalForm K b p m hm e D ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ = D.form :=
  complementBasedFamilyForm_initial K b p (fullBirthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_fullBirthParameterOpen m hm) (fullComplementRepresentation K b m hm e)
    (fullComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat (baseline_fullRepresentation_holonomy_initial K b m hm e D)

end KnotHolonomy.Handoff20261011
