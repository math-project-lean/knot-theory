import KnotHolonomy.Handoff20261011.ActualTargetFullCollar

/-!
# A whole-interval native normalized family on the literal target

The full parameter interval, one permanent P.toBaseline form and complete
longitude covector are retained. Every gauge and normal-form assertion below
is an output of the actual reconstruction and actual Circle lift. Singular
L2 gauge membership, Hodge theory and the CS/absolute-grading lift are not
conclusions of this ordinary native smooth construction.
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
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone hiding H
open KnotHolonomy.Handoff20261011.BirthGlobalGauge

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention

/-- The pointwise baseline/phase calculation is factored from the existential
construction. Its baseline, full phase and longitude are the original data. -/
theorem targetFull_baselinePhaseDifference_normalForm (m : ℕ) (hm : 2 ≤ m)
    (α : fullBirthParameterOpen m hm → ℝ) (t : fullBirthParameterOpen m hm)
    (x : collarSourceOpen (innerRadius (targetRepresentative m)))
    (hx : ‖x.val.2‖ < collarExtensionInnerRadius (targetRepresentative m))
    (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3) (targetBaseline m hm).form
        (collarTubeMap (targetRepresentative m)) x v -
      collarPhaseDifferenceCovector (innerRadius (targetRepresentative m))
        (⟨0, zero_mem_fullBirthParameterOpen m hm⟩ : fullBirthParameterOpen m hm)
        (fun t : fullBirthParameterOpen m hm => birthPhaseAngle m t.val) α t x v • H =
      manifoldPullback sourceModel sourceModel
        (sourceReferenceForm (targetRepresentative m) (birthPhaseAngle m t.val / (2 * Real.pi)))
        (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => y.val) x v +
      collarUpdatedLongitude (⟨0, zero_mem_fullBirthParameterOpen m hm⟩ : fullBirthParameterOpen m hm)
        α (targetBaseline m hm).beta t (collarClock (innerRadius (targetRepresentative m)) x)
        (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius (targetRepresentative m))) x v) • H := by
  let D := targetBaseline m hm
  let t0 : fullBirthParameterOpen m hm := ⟨0, zero_mem_fullBirthParameterOpen m hm⟩
  let θ : fullBirthParameterOpen m hm → ℝ := fun t => birthPhaseAngle m t.val
  have hbase := D.collar x hx v
  rw [collarReferencePullback_eq, ← add_smul] at hbase
  have he := collarPhaseDifferenceCovector_normalForm (innerRadius (targetRepresentative m))
    t0 θ α D.beta (birthReferenceFrequency m)
    (manifoldPullback sourceModel (𝓡 3) D.form (collarTubeMap (targetRepresentative m))) t x v hbase
  have hphase : birthReferenceFrequency m + (θ t - θ t0) / (2 * Real.pi) =
      birthPhaseAngle m t.val / (2 * Real.pi) := by
    dsimp [birthReferenceFrequency, θ, t0]
    ring
  rw [hphase] at he
  rw [collarReferencePullback_eq]
  simpa only [add_smul, collarNativeAngularForm, ContinuousLinearMap.comp_apply] using he

theorem exists_targetFull_sourceNormalGauge (m : ℕ) (hm : 2 ≤ m) :
    ∃ β : fullBirthParameterOpen m hm → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ g : collarSourceOpen (innerRadius (targetRepresentative m)) × fullBirthParameterOpen m hm → SU2,
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × fullBirthParameterOpen m hm => β z.2 z.1.proj z.1.2) ∧
      β ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ = (targetBaseline m hm).beta ∧
      ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) ∧
      (∀ x, g (x, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩) = 1) ∧
      ∀ (t : fullBirthParameterOpen m hm)
        (x : collarSourceOpen (innerRadius (targetRepresentative m))),
        ‖x.val.2‖ < collarExtensionInnerRadius (targetRepresentative m) →
        ∀ v : TangentSpace sourceModel x,
        manifoldGaugeTransform sourceModel
          (manifoldPullback sourceModel (𝓡 3) (targetFullOriginalForm m hm t)
            (collarTubeMap (targetRepresentative m))) (fun y => g (y, t)) x v =
          manifoldPullback sourceModel sourceModel
            (sourceReferenceForm (targetRepresentative m) (birthPhaseAngle m t.val / (2 * Real.pi)))
            (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => y.val) x v +
          β t (collarClock (innerRadius (targetRepresentative m)) x)
            (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius (targetRepresentative m))) x v) • H := by
  obtain ⟨α, g, hα, _, hg, hg0, hnormal⟩ := exists_targetFull_relativeCollarGauge m hm
  let D := targetBaseline m hm
  let t0 : fullBirthParameterOpen m hm := ⟨0, zero_mem_fullBirthParameterOpen m hm⟩
  let β := collarUpdatedLongitude t0 α D.beta
  refine ⟨β, g, collarUpdatedLongitude_joint_contMDiff t0 α D.beta 𝓘(ℝ, ℝ) hα D.beta_smooth,
    funext (collarUpdatedLongitude_initial t0 α D.beta), hg, hg0, ?_⟩
  intro t x hx v
  exact (hnormal t x v).trans (targetFull_baselinePhaseDifference_normalForm m hm α t x hx v)

/-- The unchanged relative gauge extension has the same pulled-back native
gauge transform on the actual open inner collar.  This generic calculation is
separated from the actual existential consumer to avoid duplicating its large
dependent proof term. -/
theorem extendedRelativeGauge_pullback_on_inner
    (K : Representative) (L : ℝ) (hL : 4 ≤ L)
    (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
    (g : collarSourceOpen (innerRadius K) × S → SU2)
    (hg : ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z => (g z : Matrix2)))
    (hg0 : ∀ x, g (x, ⟨0, h0⟩) = 1)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (t : S)
    (x : collarSourceOpen (innerRadius K)) (hx : ‖x.val.2‖ < innerSupportRadius K L)
    (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3)
        (manifoldGaugeTransform (𝓡 3) A
          (fun y => extendRelativeGauge K L S hS h0 g (y, t)))
        (collarTubeMap K) x v =
      manifoldGaugeTransform sourceModel
        (manifoldPullback sourceModel (𝓡 3) A (collarTubeMap K))
        (fun y => g (y, t)) x v := by
  have hG := extendRelativeGauge_contMDiff K L hL S hS h0 g hg hg0
  have hGt : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun y => (extendRelativeGauge K L S hS h0 g (y, t) : Matrix2)) :=
    hG.comp (contMDiff_id.prodMk contMDiff_const)
  rw [manifoldGaugeTransform_pullback sourceModel (𝓡 3) _ _ _
    (hGt _ |>.mdifferentiableAt (by simp))
    ((collarTubeMap_contMDiff K x).mdifferentiableAt (by simp))]
  exact manifoldGaugeTransform_congr_germ sourceModel _ _ _
    (extendRelativeGauge_tube_germ K L hL S hS h0 g t hx) v

/-- The already general parameter-cutoff extension produces a based global
gauge on this entire fixed interval, with no new parameter shrink. -/
theorem exists_targetFull_globalNormalGauge (m : ℕ) (hm : 2 ≤ m) :
    ∃ β : fullBirthParameterOpen m hm → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ G : Complement (targetRepresentative m) × fullBirthParameterOpen m hm → SU2,
    ∃ R : ℝ, 0 < R ∧
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × fullBirthParameterOpen m hm => β z.2 z.1.proj z.1.2) ∧
      β ⟨0, zero_mem_fullBirthParameterOpen m hm⟩ = (targetBaseline m hm).beta ∧
      ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2)) ∧
      (∀ t, G (targetBasepoint m, t) = 1) ∧
      (∀ x, G (x, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩) = 1) ∧
      ∀ (t : fullBirthParameterOpen m hm)
        (x : collarSourceOpen (innerRadius (targetRepresentative m))), ‖x.val.2‖ < R →
        ∀ v : TangentSpace sourceModel x,
        manifoldPullback sourceModel (𝓡 3)
          (manifoldGaugeTransform (𝓡 3) (targetFullOriginalForm m hm t) (fun y => G (y, t)))
          (collarTubeMap (targetRepresentative m)) x v =
          manifoldPullback sourceModel sourceModel
            (sourceReferenceForm (targetRepresentative m) (birthPhaseAngle m t.val / (2 * Real.pi)))
            (fun y : collarSourceOpen (innerRadius (targetRepresentative m)) => y.val) x v +
          β t (collarClock (innerRadius (targetRepresentative m)) x)
            (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius (targetRepresentative m))) x v) • H := by
  obtain ⟨β, g, hβ, hβ0, hg, hg0, hnormal⟩ := exists_targetFull_sourceNormalGauge m hm
  let K := targetRepresentative m
  let S := fullBirthParameterOpen m hm
  have hS : Convex ℝ (S : Set ℝ) := convex_Ioo _ _
  have h0 : (0 : ℝ) ∈ S := zero_mem_fullBirthParameterOpen m hm
  obtain ⟨L, hL, hb⟩ := exists_supportScale_avoiding K (targetBasepoint m)
  let G := extendRelativeGauge K L S hS h0 g
  have hG := extendRelativeGauge_contMDiff K L hL S hS h0 g hg hg0
  refine ⟨β, G, innerSupportRadius K L, innerSupportRadius_pos K hL,
    hβ, hβ0, hG, ?_, ?_, ?_⟩
  · intro t
    exact extendRelativeGauge_eq_one_outside_region K L hL S hS h0 g hg0 hb t
  · exact extendRelativeGauge_initial K L S hS h0 g hg0
  · intro t x hx v
    exact (extendedRelativeGauge_pullback_on_inner K L hL S hS h0 g hg hg0
      (targetFullOriginalForm m hm t) t x hx v).trans
      (hnormal t x (hx.trans_le (innerSupportRadius_le_extension K hL)) v)

def targetFullNativeNormalizedForm (m : ℕ) (hm : 2 ≤ m)
    (G : Complement (targetRepresentative m) × fullBirthParameterOpen m hm → SU2)
    (t : fullBirthParameterOpen m hm) :
    TangentMatrixForm (𝓡 3) (M := Complement (targetRepresentative m)) :=
  manifoldGaugeTransform (𝓡 3) (targetFullOriginalForm m hm t) (fun y => G (y, t))

/-- Actual whole-interval consumer. All data are produced from m and hm;
the native form, complete beta, based holonomy and signed birth are literal. -/
theorem exists_targetFull_jointRegularNativeFamily (m : ℕ) (hm : 2 ≤ m) :
    ∃ β : fullBirthParameterOpen m hm → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ G : Complement (targetRepresentative m) × fullBirthParameterOpen m hm → SU2,
    ∃ R : ℝ, 0 < R ∧ R ≤ innerRadius (targetRepresentative m) ∧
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
          (birthPhaseAngle m t.val / (2 * Real.pi)) (β t) R := by
  obtain ⟨β, G, ρ, hρ, hβ, hβ0, hG, hGb, hG0, hsource⟩ := exists_targetFull_globalNormalGauge m hm
  let K := targetRepresentative m
  let A := targetFullNativeNormalizedForm m hm G
  have hGt (t : fullBirthParameterOpen m hm) :
      ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun y => (G (y, t) : Matrix2)) :=
    hG.comp (contMDiff_id.prodMk contMDiff_const)
  have hB : ∀ t x v, A t x v ∈ su2 := by
    intro t x v
    exact manifoldGaugeTransform_mem_su2 (𝓡 3) (targetFullOriginalForm m hm t)
      (fun y => G (y, t)) x v (targetFullOriginalForm_mem_su2 m hm t x v)
      ((hGt t x).mdifferentiableAt (by simp))
  have hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A t z.proj z.2) := by
    intro t
    exact manifoldGaugeTransform_contMDiff (𝓡 3) (targetFullOriginalForm m hm t)
      (fun y => G (y, t)) (targetFullOriginalForm_contMDiff m hm t) (hGt t)
  have hflat : ∀ t x, complementCurvature K (A t) x = 0 := by
    intro t x
    exact globalNormalizedMember_flat K (targetFullOriginalForm m hm t)
      (targetFullOriginalForm_mem_su2 m hm t) (targetFullOriginalForm_contMDiff m hm t)
      (targetFullOriginalForm_flat m hm t) (fun y => G (y, t)) (hGt t) x
  refine ⟨β, G, nativeCollarCommonRadius K ρ,
    nativeCollarCommonRadius_pos K ρ hρ, nativeCollarCommonRadius_le_inner K ρ,
    hβ, hβ0, hG, hGb, hG0, ?_, ?_, hB, hreg, hflat, ?_, ?_⟩
  · change manifoldGaugeTransform (𝓡 3)
      (targetFullOriginalForm m hm ⟨0, zero_mem_fullBirthParameterOpen m hm⟩)
      (fun y => G (y, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩)) = _
    rw [targetFullOriginalForm_birth]
    have he : (fun y => G (y, ⟨0, zero_mem_fullBirthParameterOpen m hm⟩)) = fun _ => 1 := funext hG0
    rw [he, manifoldGaugeTransform_one]
  · exact manifoldGaugeTransform_family_joint_contMDiff (𝓡 3) 𝓘(ℝ, ℝ)
      (targetFullOriginalForm m hm) G (targetFullOriginalForm_joint_contMDiff m hm) hG
  · intro t
    calc
      _ = complementFlatHolonomy K (targetFullOriginalForm m hm t)
          (targetFullOriginalForm_mem_su2 m hm t) (targetFullOriginalForm_contMDiff m hm t)
          (targetFullOriginalForm_flat m hm t) (targetBasepoint m) :=
        globalNormalizedMember_holonomy K (targetBasepoint m) (targetFullOriginalForm m hm t)
          (targetFullOriginalForm_mem_su2 m hm t) (targetFullOriginalForm_contMDiff m hm t)
          (targetFullOriginalForm_flat m hm t) (fun y => G (y, t)) (hGt t) (hGb t)
      _ = _ := targetFullOriginalForm_holonomy m hm t
  · intro t
    exact nativeCollarNormalForm_of_sourcePullback K (A t)
      (birthPhaseAngle m t.val / (2 * Real.pi)) (β t) ρ (nativeCollarCommonRadius K ρ)
      (nativeCollarCommonRadius_le_inner K ρ) (nativeCollarCommonRadius_le_source K ρ) (hsource t)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
