import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthRelativeCollarGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthNormalizedBaseline
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarRelativeNormalForm

/-! A genuine original flat signed-birth family with a constructed jointly
smooth full-SU2 collar normalization. The initial arbitrary longitudinal
covector is retained; actual MAIN group/meridian inputs stay explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- All original forms, the actual birth neighborhood, the smooth relative
collar gauge and the genuine longitudinal family are constructed. Only the
explicit geometric based group and positive-meridian identifications remain.
The formula is asserted on exactly the previously normalized smaller collar. -/
theorem exists_birth_nativeCollarFamily (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
    (hμ : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m) :
    ∃ A : birthParameterOpen m hm → TangentMatrixForm (𝓡 3) (M := Complement K),
    ∃ hA : ∀ t x v, A t x v ∈ su2,
    ∃ hreg : ∀ t, ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A t z.proj z.2),
    ∃ hflat : ∀ t x, complementCurvature K (A t) x = 0,
      ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) × birthParameterOpen m hm => A z.2 z.1.proj z.1.2) ∧
      (∀ t, complementFlatHolonomy K (A t) (hA t) (hreg t) (hflat t) b =
        birthComplementRepresentation K b m hm e t) ∧
      ∃ V : TopologicalSpace.Opens (birthParameterOpen m hm),
      ∃ h0V : birthParameterZero m hm ∈ V,
      ∃ β0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
      ∃ β : V → (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ,
      ∃ g : collarSourceOpen (innerRadius K) × V → SU2,
        ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β0 z.proj z.2) ∧
        ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle × V => β z.2 z.1.proj z.1.2) ∧
        (β ⟨birthParameterZero m hm, h0V⟩ = β0) ∧
        ContMDiff (sourceModel.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞ (fun z => (g z : Matrix2)) ∧
        (∀ x, g (x, ⟨birthParameterZero m hm, h0V⟩) = 1) ∧
        ∀ (t : V) (x : collarSourceOpen (innerRadius K)), ‖x.val.2‖ < collarExtensionInnerRadius K →
          ∀ v : TangentSpace sourceModel x,
          manifoldGaugeTransform sourceModel
            (manifoldPullback sourceModel (𝓡 3) (A t.val) (collarTubeMap K)) (fun y => g (y, t)) x v =
            manifoldPullback sourceModel sourceModel
              (sourceReferenceForm K (birthPhaseAngle m t.val.val / (2 * Real.pi)))
              (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
            β t (collarClock (innerRadius K) x)
              (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H := by
  obtain ⟨A0, hA0, hreg0, hflat0, hhol0, hdiag, hH, β0, hβ0, hcollar⟩ :=
    exists_birth_normalizedBaseline K b p m hm e hμ
  let S := birthParameterOpen m hm
  have hS : Convex ℝ (S : Set ℝ) := convex_Ioo _ _
  let A := birthBasedOriginalForm K b p m hm e A0 hA0 hreg0 hflat0
  let hA := complementBasedFamilyForm_su2 K b p S hS (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
    A0 hA0 hreg0 hflat0
  let hreg := complementBasedFamilyForm_contMDiff K b p S hS (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
    A0 hA0 hreg0 hflat0 hhol0
  let hflat := complementBasedFamilyForm_flat K b p S hS (zero_mem_birthParameterInterval m hm)
    (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
    A0 hA0 hreg0 hflat0 hhol0
  obtain ⟨V, h0V, α, g, hαs, hαval, hgs, hg0, hg⟩ :=
    exists_birth_relativeCollarGauge K b p m hm e A0 hA0 hreg0 hflat0 hhol0 hμ hH
  let t0 : V := ⟨birthParameterZero m hm, h0V⟩
  let a : V → ℝ := fun t => α t.val
  let θ : V → ℝ := fun t => birthPhaseAngle m t.val.val
  let β := collarUpdatedLongitude t0 a β0
  refine ⟨A, hA, hreg, hflat, ?_, ?_, V, h0V, β0, β, g, hβ0,
    collarUpdatedLongitude_joint_contMDiff t0 a β0 𝓘(ℝ, ℝ) hαs hβ0,
    funext (collarUpdatedLongitude_initial t0 a β0), hgs, hg0, ?_⟩
  · exact complementBasedFamilyForm_joint_contMDiff K b p S hS (zero_mem_birthParameterInterval m hm)
      (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
      A0 hA0 hreg0 hflat0 hhol0
  · exact complementBasedFamilyForm_holonomy K b p S hS (zero_mem_birthParameterInterval m hm)
      (birthComplementRepresentation K b m hm e) (birthComplementRepresentation_word_contMDiff K b m hm e)
      A0 hA0 hreg0 hflat0 hhol0
  · intro t x hx v
    rw [hg t x v, collarReferencePullback_eq]
    have hbase := hcollar x hx v
    rw [collarReferencePullback_eq, ← add_smul] at hbase
    have he := collarPhaseDifferenceCovector_normalForm (innerRadius K) t0 θ a β0
      (birthPhaseAngle m 0 / (2 * Real.pi))
      (manifoldPullback sourceModel (𝓡 3) A0 (collarTubeMap K)) t x v hbase
    have hphase : birthPhaseAngle m 0 / (2 * Real.pi) +
        (θ t - θ t0) / (2 * Real.pi) = birthPhaseAngle m t.val.val / (2 * Real.pi) := by
      dsimp [θ, t0, birthParameterZero]
      ring
    rw [hphase] at he
    simpa only [add_smul, collarNativeAngularForm, ContinuousLinearMap.comp_apply] using he

end KnotHolonomy.Dots.Development.FlatCorrespondence
