import KnotHolonomy.Handoff20261011.BirthAbelianReference
import KnotHolonomy.Handoff20261011.BirthGlobalGauge

/-!
The actual birth original family and its global based collar normalization
are constructed from the caller's literal proved abelian baseline. There is
no comparison with an independently chosen baseline. A richer baseline with
closed original periods can pass its `toBaseline` output to this module while
retaining the same original native form at birth.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Handoff20261011.BirthGlobalGauge

namespace KnotHolonomy.Handoff20261011

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (m : ℕ) (hm : 2 ≤ m)
  (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
  (D : BirthAbelianBaseline K b m hm e)

/-- The original native form is built with exactly the supplied D.form. -/
def baselineBirthOriginalForm : birthParameterOpen m hm → TangentMatrixForm (𝓡 3) (M := Complement K) :=
  birthBasedOriginalForm K b p m hm e D.form D.mem_su2 D.smooth D.flat

theorem baselineBirthOriginalForm_mem_su2 (t : birthParameterOpen m hm)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    baselineBirthOriginalForm K b p m hm e D t x v ∈ su2 :=
  complementBasedFamilyForm_su2 K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat t x v

theorem baselineBirthOriginalForm_contMDiff (t : birthParameterOpen m hm) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        baselineBirthOriginalForm K b p m hm e D t z.proj z.2) :=
  complementBasedFamilyForm_contMDiff K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat D.holonomy t

theorem baselineBirthOriginalForm_flat (t : birthParameterOpen m hm) (x : Complement K) :
    complementCurvature K (baselineBirthOriginalForm K b p m hm e D t) x = 0 :=
  complementBasedFamilyForm_flat K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat D.holonomy t x

theorem baselineBirthOriginalForm_joint_contMDiff :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × birthParameterOpen m hm =>
        baselineBirthOriginalForm K b p m hm e D z.2 z.1.proj z.1.2) :=
  complementBasedFamilyForm_joint_contMDiff K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat D.holonomy

theorem baselineBirthOriginalForm_holonomy (t : birthParameterOpen m hm) :
    complementFlatHolonomy K (baselineBirthOriginalForm K b p m hm e D t)
      (baselineBirthOriginalForm_mem_su2 K b p m hm e D t)
      (baselineBirthOriginalForm_contMDiff K b p m hm e D t)
      (baselineBirthOriginalForm_flat K b p m hm e D t) b =
      birthComplementRepresentation K b m hm e t :=
  complementBasedFamilyForm_holonomy K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat D.holonomy t

/-- The native birth form is literally D.form, not only gauge equivalent. -/
theorem baselineBirthOriginalForm_initial :
    baselineBirthOriginalForm K b p m hm e D (birthParameterZero m hm) = D.form :=
  complementBasedFamilyForm_initial K b p (birthParameterOpen m hm) (convex_Ioo _ _)
    (zero_mem_birthParameterInterval m hm) (birthComplementRepresentation K b m hm e)
    (birthComplementRepresentation_word_contMDiff K b m hm e)
    D.form D.mem_su2 D.smooth D.flat D.holonomy

/-- The supplied proved diagonal baseline commutes with the actual H matrix. -/
theorem BirthAbelianBaseline.form_commutes_H (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    D.form x v * H = H * D.form x v := by
  obtain ⟨a, ha⟩ := D.diagonal x v
  rw [ha]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

variable (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
  (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m)

include hμ in
/-- The genuine local gauge is constructed from the caller's same original
baseline. Its complete initial longitude covector is retained. -/
theorem exists_baseline_localNativeCollarGauge :
    ∃ V : TopologicalSpace.Opens (birthParameterOpen m hm),
    ∃ h0V : birthParameterZero m hm ∈ V,
    ∃ β : V → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ g : collarSourceOpen (innerRadius K) × V → SU2,
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × V => β z.2 z.1.proj z.1.2) ∧
      β ⟨birthParameterZero m hm, h0V⟩ = D.beta ∧
      ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) ∧
      (∀ x, g (x, ⟨birthParameterZero m hm, h0V⟩) = 1) ∧
      ∀ (t : V) (x : collarSourceOpen (innerRadius K)), ‖x.val.2‖ < collarExtensionInnerRadius K →
        ∀ v : TangentSpace sourceModel x,
        manifoldGaugeTransform sourceModel
          (manifoldPullback sourceModel (𝓡 3)
            (baselineBirthOriginalForm K b p m hm e D t.val) (collarTubeMap K))
          (fun y => g (y, t)) x v =
          manifoldPullback sourceModel sourceModel
            (sourceReferenceForm K (birthPhaseAngle m t.val.val / (2 * Real.pi)))
            (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
          β t (collarClock (innerRadius K) x)
            (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H := by
  obtain ⟨V, h0V, α, g, hαs, hαval, hgs, hg0, hg⟩ :=
    exists_birth_relativeCollarGauge K b p m hm e D.form D.mem_su2 D.smooth D.flat D.holonomy
      hμ (BirthAbelianBaseline.form_commutes_H K b m hm e D)
  let t0 : V := ⟨birthParameterZero m hm, h0V⟩
  let a : V → ℝ := fun t => α t.val
  let θ : V → ℝ := fun t => birthPhaseAngle m t.val.val
  let β := collarUpdatedLongitude t0 a D.beta
  refine ⟨V, h0V, β, g,
    collarUpdatedLongitude_joint_contMDiff t0 a D.beta 𝓘(ℝ, ℝ) hαs D.beta_smooth,
    funext (collarUpdatedLongitude_initial t0 a D.beta), hgs, hg0, ?_⟩
  intro t x hx v
  change manifoldGaugeTransform sourceModel
    (manifoldPullback sourceModel (𝓡 3)
      (birthBasedOriginalForm K b p m hm e D.form D.mem_su2 D.smooth D.flat t.val)
      (collarTubeMap K)) (fun y => g (y, t)) x v = _
  rw [hg t x v, collarReferencePullback_eq]
  have hbase := D.collar x hx v
  rw [collarReferencePullback_eq, ← add_smul] at hbase
  have he := collarPhaseDifferenceCovector_normalForm (innerRadius K) t0 θ a D.beta
    (birthReferenceFrequency m)
    (manifoldPullback sourceModel (𝓡 3) D.form (collarTubeMap K)) t x v hbase
  have hphase : birthReferenceFrequency m + (θ t - θ t0) / (2 * Real.pi) =
      birthPhaseAngle m t.val.val / (2 * Real.pi) := by
    dsimp [birthReferenceFrequency, θ, t0, birthParameterZero]
    ring
  rw [hphase] at he
  simpa only [add_smul, collarNativeAngularForm, ContinuousLinearMap.comp_apply] using he

include hμ in
/-- Global based extension for the exact supplied baseline's constructed
family. No desired global gauge, collar formula, or flat-family certificate
is an input. The initial full longitude coefficient remains D.beta. -/
theorem exists_baseline_globalBasedCollarGauge :
    ∃ S : TopologicalSpace.Opens ℝ, ∃ h0 : (0 : ℝ) ∈ S,
    ∃ f : S → birthParameterOpen m hm,
    ∃ β : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
    ∃ G : Complement K × S → SU2, ∃ R : ℝ,
      0 < R ∧
      (∀ t, (f t).val = t.val) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f ∧
      f ⟨0, h0⟩ = birthParameterZero m hm ∧
      ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle × S => β z.2 z.1.proj z.1.2) ∧
      β ⟨0, h0⟩ = D.beta ∧
      ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (G z : Matrix2)) ∧
      (∀ t, G (b, t) = 1) ∧
      (∀ x, G (x, ⟨0, h0⟩) = 1) ∧
      ∀ (t : S) (x : collarSourceOpen (innerRadius K)), ‖x.val.2‖ < R →
        ∀ v : TangentSpace sourceModel x,
        manifoldPullback sourceModel (𝓡 3)
          (manifoldGaugeTransform (𝓡 3) (baselineBirthOriginalForm K b p m hm e D (f t))
            (fun y => G (y, t))) (collarTubeMap K) x v =
          manifoldPullback sourceModel sourceModel
            (sourceReferenceForm K (birthPhaseAngle m t.val / (2 * Real.pi)))
            (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
          β t (collarClock (innerRadius K) x)
            (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H := by
  obtain ⟨V, h0V, βV, gV, hβV, hβV0, hgv, hgv0, hnormal⟩ :=
    exists_baseline_localNativeCollarGauge K b p m hm e D hμ
  obtain ⟨δ, hδ, hδV⟩ := exists_convex_birthRestriction m hm V h0V
  let S : TopologicalSpace.Opens ℝ := ⟨Ioo (-δ) δ, isOpen_Ioo⟩
  have h0 : (0 : ℝ) ∈ S := ⟨by linarith, hδ⟩
  have hS : Convex ℝ (S : Set ℝ) := convex_Ioo _ _
  have hmem : ∀ t : S, ∃ v : birthParameterOpen m hm, v ∈ V ∧ v.val = t.val := by
    intro t
    exact hδV t.property
  let q : S → V := fun t => ⟨(hmem t).choose, (hmem t).choose_spec.1⟩
  have hqval : ∀ t, (q t).val.val = t.val := fun t => (hmem t).choose_spec.2
  have hq0 : q ⟨0, h0⟩ = ⟨birthParameterZero m hm, h0V⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    exact hqval _
  have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ q := by
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    apply (ContMDiff.subtypeVal_comp_iff (birthParameterOpen m hm) _).mp
    have he : (fun t : S => (q t).val.val) = Subtype.val := funext hqval
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : S => (q t).val.val)
    rw [he]
    exact contMDiff_subtype_val
  let f : S → birthParameterOpen m hm := fun t => (q t).val
  let β : S → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ := fun t => βV (q t)
  let g : collarSourceOpen (innerRadius K) × S → SU2 := fun z => gV (z.1, q z.2)
  have hg : ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) :=
    hgv.comp (contMDiff_fst.prodMk (hq.comp contMDiff_snd))
  have hg0 : ∀ x, g (x, ⟨0, h0⟩) = 1 := by
    intro x
    dsimp [g]
    rw [hq0]
    exact hgv0 x
  obtain ⟨L, hL, hb⟩ := exists_supportScale_avoiding K b
  let G := extendRelativeGauge K L S hS h0 g
  have hG := extendRelativeGauge_contMDiff K L hL S hS h0 g hg hg0
  let R := innerSupportRadius K L
  refine ⟨S, h0, f, β, G, R, innerSupportRadius_pos K hL, hqval,
    contMDiff_subtype_val.comp hq, ?_, ?_, ?_, hG, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hq0
  · exact hβV.comp (contMDiff_fst.prodMk (hq.comp contMDiff_snd))
  · dsimp [β]
    rw [hq0]
    exact hβV0
  · intro t
    exact extendRelativeGauge_eq_one_outside_region K L hL S hS h0 g hg0 hb t
  · exact extendRelativeGauge_initial K L S hS h0 g hg0
  · intro t x hx v
    have hGt : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun y => (G (y, t) : Matrix2)) :=
      hG.comp (contMDiff_id.prodMk contMDiff_const)
    rw [manifoldGaugeTransform_pullback sourceModel (𝓡 3) _ _ _
      (hGt _ |>.mdifferentiableAt (by simp))
      ((collarTubeMap_contMDiff K x).mdifferentiableAt (by simp))]
    dsimp only [Function.comp_def, G]
    rw [manifoldGaugeTransform_congr_germ sourceModel _ _ _
      (extendRelativeGauge_tube_germ K L hL S hS h0 g t hx)]
    have hxe : ‖x.val.2‖ < collarExtensionInnerRadius K :=
      hx.trans_le (innerSupportRadius_le_extension K hL)
    simpa only [f, β, g, hqval] using hnormal (q t) x hxe v

/-- Any of the constructed outputs has the caller's same literal form at
birth, because its entire global gauge is identity at birth. -/
theorem baselineBirthNormalizedForm_initial
    (S : TopologicalSpace.Opens ℝ) (h0 : (0 : ℝ) ∈ S)
    (f : S → birthParameterOpen m hm)
    (hf0 : f ⟨0, h0⟩ = birthParameterZero m hm)
    (G : Complement K × S → SU2) (hG0 : ∀ x, G (x, ⟨0, h0⟩) = 1) :
    manifoldGaugeTransform (𝓡 3)
      (baselineBirthOriginalForm K b p m hm e D (f ⟨0, h0⟩))
      (fun y => G (y, ⟨0, h0⟩)) = D.form := by
  rw [hf0, baselineBirthOriginalForm_initial K b p m hm e D]
  have he : (fun y => G (y, ⟨0, h0⟩)) = fun _ => 1 := funext hG0
  rw [he, manifoldGaugeTransform_one]

end KnotHolonomy.Handoff20261011
