import KnotHolonomy.Handoff20261011.ActualTargetFullRepresentation
import KnotHolonomy.Handoff20261011.BirthTargetOriginalFamily

/-!
# The full original connection on the literal target

Only m and 2 ≤ m are supplied. The previously constructed canonical target,
paths, positive presentation and one permanent P.toBaseline are retained.
The initial native form is literally D.form. Whole-interval collar
normalization and singular analytic domain properties are not asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention

def targetFullOriginalForm (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    TangentMatrixForm (𝓡 3) (M := Complement (targetRepresentative m)) :=
  baselineFullOriginalForm (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm) t

theorem targetFullOriginalForm_mem_su2 (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) (x : Complement (targetRepresentative m))
    (v : TangentSpace (𝓡 3) x) : targetFullOriginalForm m hm t x v ∈ su2 :=
  baselineFullOriginalForm_mem_su2 (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm) t x v

theorem targetFullOriginalForm_contMDiff (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) =>
        targetFullOriginalForm m hm t z.proj z.2) :=
  baselineFullOriginalForm_contMDiff (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm) t

theorem targetFullOriginalForm_joint_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) × fullBirthParameterOpen m hm =>
        targetFullOriginalForm m hm z.2 z.1.proj z.1.2) :=
  baselineFullOriginalForm_joint_contMDiff (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm)

theorem targetFullOriginalForm_flat (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) (x : Complement (targetRepresentative m)) :
    complementCurvature (targetRepresentative m) (targetFullOriginalForm m hm t) x = 0 :=
  baselineFullOriginalForm_flat (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm) t x

theorem targetFullOriginalForm_holonomy (m : ℕ) (hm : 2 ≤ m)
    (t : fullBirthParameterOpen m hm) :
    complementFlatHolonomy (targetRepresentative m) (targetFullOriginalForm m hm t)
      (targetFullOriginalForm_mem_su2 m hm t) (targetFullOriginalForm_contMDiff m hm t)
      (targetFullOriginalForm_flat m hm t) (targetBasepoint m) = targetFullRepresentation m hm t :=
  baselineFullOriginalForm_holonomy (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm) t

theorem targetFullOriginalForm_birth (m : ℕ) (hm : 2 ≤ m) :
    targetFullOriginalForm m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
      (targetBaseline m hm).form :=
  baselineFullOriginalForm_initial (targetRepresentative m) (targetBasepoint m)
    (targetReferencePaths m) m hm (targetPresentation m hm) (targetBaseline m hm)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
