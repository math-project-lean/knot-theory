import KnotHolonomy.Handoff20261011.ActualTargetFullNative

/-!
# One fixed choice of the already constructed full actual native family

Every choice below comes from the proved whole-interval existence theorem.
Only m and m >= 2 are inputs. The same chosen beta, gauge and radius are used
in every result; no new baseline, representation or analytical carrier is
introduced. These ordinary smooth forms do not identify the singular Hodge
kernel or the CS/absolute-grading lift.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone hiding H

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention

def targetFullNativeBeta (m : ℕ) (hm : 2 ≤ m) :
    fullBirthParameterOpen m hm → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  (exists_targetFull_jointRegularNativeFamily m hm).choose

def targetFullNativeGauge (m : ℕ) (hm : 2 ≤ m) :
    Complement (targetRepresentative m) × fullBirthParameterOpen m hm → SU2 :=
  (exists_targetFull_jointRegularNativeFamily m hm).choose_spec.choose

def targetFullNativeRadius (m : ℕ) (hm : 2 ≤ m) : ℝ :=
  (exists_targetFull_jointRegularNativeFamily m hm).choose_spec.choose_spec.choose

private theorem targetFullNative_choice_spec (m : ℕ) (hm : 2 ≤ m) :
    let β := targetFullNativeBeta m hm
    let G := targetFullNativeGauge m hm
    let R := targetFullNativeRadius m hm
    0 < R ∧ R ≤ innerRadius (targetRepresentative m) ∧
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × fullBirthParameterOpen m hm => β z.2 z.1.proj z.1.2) ∧
      β ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ = (targetBaseline m hm).beta ∧
      ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2)) ∧
      (∀ t, G (targetBasepoint m, t) = 1) ∧
      (∀ x, G (x, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩) = 1) ∧
      targetFullNativeNormalizedForm m hm G ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
        (targetBaseline m hm).form ∧
      ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) × fullBirthParameterOpen m hm =>
          targetFullNativeNormalizedForm m hm G z.2 z.1.proj z.1.2) ∧
      ∃ hB : ∀ t x v, targetFullNativeNormalizedForm m hm G t x v ∈ su2,
      ∃ hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) =>
          targetFullNativeNormalizedForm m hm G t z.proj z.2),
      ∃ hflat : ∀ t x,
        complementCurvature (targetRepresentative m) (targetFullNativeNormalizedForm m hm G t) x = 0,
        (∀ t, complementFlatHolonomy (targetRepresentative m) (targetFullNativeNormalizedForm m hm G t)
          (hB t) (hreg t) (hflat t) (targetBasepoint m) = targetFullRepresentation m hm t) ∧
        ∀ t, NativeCollarNormalForm (targetRepresentative m) (targetFullNativeNormalizedForm m hm G t)
          (birthPhaseAngle m t.val / (2 * Real.pi)) (β t) R :=
  (exists_targetFull_jointRegularNativeFamily m hm).choose_spec.choose_spec.choose_spec

def targetFullNativeForm (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    TangentMatrixForm (𝓡 3) (M := Complement (targetRepresentative m)) :=
  targetFullNativeNormalizedForm m hm (targetFullNativeGauge m hm) t

theorem targetFullNativeRadius_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < targetFullNativeRadius m hm := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hR

theorem targetFullNativeRadius_le_inner (m : ℕ) (hm : 2 ≤ m) :
    targetFullNativeRadius m hm ≤ innerRadius (targetRepresentative m) := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hRi

theorem targetFullNativeBeta_joint_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle × fullBirthParameterOpen m hm =>
        targetFullNativeBeta m hm z.2 z.1.proj z.1.2) := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hβ

theorem targetFullNativeBeta_birth (m : ℕ) (hm : 2 ≤ m) :
    targetFullNativeBeta m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
      (targetBaseline m hm).beta := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hβ0

theorem targetFullNativeGauge_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z => (targetFullNativeGauge m hm z : Matrix2)) := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hG

theorem targetFullNativeGauge_based (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    targetFullNativeGauge m hm (targetBasepoint m, t) = 1 := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hGb t

theorem targetFullNativeGauge_birth (m : ℕ) (hm : 2 ≤ m) (x : Complement (targetRepresentative m)) :
    targetFullNativeGauge m hm (x, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩) = 1 := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hG0 x

theorem targetFullNativeForm_birth (m : ℕ) (hm : 2 ≤ m) :
    targetFullNativeForm m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ =
      (targetBaseline m hm).form := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hA0

theorem targetFullNativeForm_joint_contMDiff (m : ℕ) (hm : 2 ≤ m) :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) × fullBirthParameterOpen m hm =>
        targetFullNativeForm m hm z.2 z.1.proj z.1.2) := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hjoint

theorem targetFullNativeForm_mem_su2 (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    (x : Complement (targetRepresentative m)) (v : TangentSpace (𝓡 3) x) :
    targetFullNativeForm m hm t x v ∈ su2 := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hB t x v

theorem targetFullNativeForm_contMDiff (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement (targetRepresentative m)) =>
        targetFullNativeForm m hm t z.proj z.2) := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hreg t

theorem targetFullNativeForm_flat (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm)
    (x : Complement (targetRepresentative m)) :
    complementCurvature (targetRepresentative m) (targetFullNativeForm m hm t) x = 0 := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hflat t x

theorem targetFullNativeForm_holonomy (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    complementFlatHolonomy (targetRepresentative m) (targetFullNativeForm m hm t)
      (targetFullNativeForm_mem_su2 m hm t) (targetFullNativeForm_contMDiff m hm t)
      (targetFullNativeForm_flat m hm t) (targetBasepoint m) = targetFullRepresentation m hm t := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hHol t

theorem targetFullNativeForm_collar (m : ℕ) (hm : 2 ≤ m) (t : fullBirthParameterOpen m hm) :
    NativeCollarNormalForm (targetRepresentative m) (targetFullNativeForm m hm t)
      (birthPhaseAngle m t.val / (2 * Real.pi)) (targetFullNativeBeta m hm t)
      (targetFullNativeRadius m hm) := by
  obtain ⟨hR, hRi, hβ, hβ0, hG, hGb, hG0, hA0, hjoint, hB, hreg, hflat, hHol, hNF⟩ :=
    targetFullNative_choice_spec m hm
  exact hNF t

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
