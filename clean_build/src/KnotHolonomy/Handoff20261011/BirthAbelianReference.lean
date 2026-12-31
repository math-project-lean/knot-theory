import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthNormalizedBaseline
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthCollarAngles

/-!
A genuinely flat abelian reference obtained from the proved normalized birth
baseline.  The original analytical radial-cutoff reference is not identified
with this connection.  The complete initial longitude covector is retained.
The actual group equivalence and positive meridian identification are explicit
geometric inputs to the baseline constructor.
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
namespace KnotHolonomy.Handoff20261011

/-- The actual positive birth frequency, in the unchanged phase convention. -/
def birthReferenceFrequency (m : ℕ) : ℝ := birthPhaseAngle m 0 / (2 * Real.pi)

theorem birthReferenceFrequency_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < birthReferenceFrequency m := by
  have hmR : 0 < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hm)
  unfold birthReferenceFrequency
  rw [birthPhaseAngle_zero m hm]
  exact div_pos (Real.arcsin_pos.mpr (by positivity)) (by positivity)


private theorem matrixCurvature_const_smul_commuting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → E →L[ℝ] Matrix2) (c : ℝ) (p u w : E)
    (hcomm : A p u * A p w = A p w * A p u) :
    matrixFormCurvature (c • A) p u w = c • matrixFormCurvature A p u w := by
  have hd : fderiv ℝ (c • A) p = c • fderiv ℝ A p :=
    congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := A) c) p
  have hc : (c • A p u) * (c • A p w) = (c • A p w) * (c • A p u) := by
    simpa only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul] using
      congrArg (fun Z : Matrix2 => (c * c) • Z) hcomm
  simp only [matrixFormCurvature, hd, Pi.smul_apply, ContinuousLinearMap.smul_apply,
    hcomm, hc, sub_self, add_zero, smul_sub]

/-- Scale the original curvature tensor itself.  The quadratic coefficient
vanishes because the supplied actual baseline is globally on the H axis. -/
theorem complementCurvature_const_smul_diagonal (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hdiag : ∀ x v, ∃ r : ℝ, A0 x v = r • H) (c : ℝ) (x : Complement K) :
    complementCurvature K (c • A0) x = c • complementCurvature K A0 x := by
  have hcomm : ∀ p u w, A0 p u * A0 p w = A0 p w * A0 p u := by
    intro p u w
    obtain ⟨r, hr⟩ := hdiag p u
    obtain ⟨s, hs⟩ := hdiag p w
    rw [hr, hs]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
  have hchart : complementChartForm K (c • A0) x = c • complementChartForm K A0 x := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    rfl
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro w
  change complementCurvature K (c • A0) x u w = c • complementCurvature K A0 x u w
  rw [complementCurvature_apply, complementCurvature_apply, hchart]
  apply matrixCurvature_const_smul_commuting
  simp only [complementChartForm, coordinatePullback_apply]
  exact hcomm _ _ _

/-- This stores outputs of the existing proved geometric construction.  No
flatness of the desired parameter family is supplied as an input field. -/
structure BirthAbelianBaseline (K : Representative) (b : Complement K)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m) where
  form : TangentMatrixForm (𝓡 3) (M := Complement K)
  mem_su2 : ∀ x v, form x v ∈ su2
  smooth : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => form z.proj z.2)
  flat : ∀ x, complementCurvature K form x = 0
  holonomy : complementFlatHolonomy K form mem_su2 smooth flat b =
    birthComplementRepresentation K b m hm e (birthParameterZero m hm)
  diagonal : ∀ x v, ∃ a : ℝ, form x v = a • H
  beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ
  beta_smooth : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
    (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)
  collar : ∀ (x : collarSourceOpen (innerRadius K)),
    ‖x.val.2‖ < collarExtensionInnerRadius K → ∀ v : TangentSpace sourceModel x,
      manifoldPullback sourceModel (𝓡 3) form (collarTubeMap K) x v =
        manifoldPullback sourceModel sourceModel
          (sourceReferenceForm K (birthReferenceFrequency m))
          (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
        beta (collarClock (innerRadius K) x)
          (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H

/-- The record is constructed from the existing normalized baseline theorem;
only the same actual geometric group/positive-meridian inputs are required. -/
theorem exists_birthAbelianBaseline (K : Representative) (b : Complement K)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (m : ℕ) (hm : 2 ≤ m)
    (e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m)
    (hmu : e (basedRadialMeridian K b (collarBaseRadius K) (collarBaseRadius_pos K)
      (collarBaseRadius_lt_tube K) 1 (collarRadialWhisker K b p)) = Family.CPresentation.meridian m) :
    Nonempty (BirthAbelianBaseline K b m hm e) := by
  obtain ⟨A0, hA0, hreg0, hflat0, hhol0, hdiag, hH, beta0, hbeta0, hcollar⟩ :=
    exists_birth_normalizedBaseline K b p m hm e hmu
  exact ⟨⟨A0, hA0, hreg0, hflat0, hhol0, hdiag, beta0, hbeta0, hcollar⟩⟩

/-- A0 is scaled in the actual native carrier, using the real holonomy residue. -/
def flatAbelianReference (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K)) (a omega : ℝ) :
    TangentMatrixForm (𝓡 3) (M := Complement K) := (omega / a) • A0

@[simp] theorem flatAbelianReference_birth (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (a : ℝ) (ha : a ≠ 0) : flatAbelianReference K A0 a a = A0 := by
  simp [flatAbelianReference, ha]

section
attribute [local instance] LieRing.ofAssociativeRing

theorem flatAbelianReference_mem_su2 (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA0 : ∀ x v, A0 x v ∈ su2) (a omega : ℝ)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    flatAbelianReference K A0 a omega x v ∈ su2 :=
  su2.smul_mem _ (hA0 x v)

end

theorem flatAbelianReference_contMDiff (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
    (a omega : ℝ) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        flatAbelianReference K A0 a omega z.proj z.2) :=
  by
    have hc : ContMDiff (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
        (fun _ : TangentBundle (𝓡 3) (Complement K) => omega / a) := contMDiff_const
    exact hc.smul hreg0

/-- Joint regularity is proved in the real residue parameter itself.  A smooth
birth-variable reparameterization can consume this without differentiating lambda. -/
theorem flatAbelianReference_joint_contMDiff (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2)) (a : ℝ) :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × ℝ =>
        flatAbelianReference K A0 a z.2 z.1.proj z.1.2) := by
  have hc : ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × ℝ => z.2 / a) := by
    simpa only [div_eq_mul_inv, Pi.mul_def, Function.comp_def] using
      contMDiff_snd.mul (contMDiff_const (c := a⁻¹))
  exact hc.smul (hreg0.comp contMDiff_fst)

theorem flatAbelianReference_diagonal (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hdiag : ∀ x v, ∃ r : ℝ, A0 x v = r • H) (a omega : ℝ)
    (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    ∃ r : ℝ, flatAbelianReference K A0 a omega x v = r • H := by
  obtain ⟨r, hr⟩ := hdiag x v
  exact ⟨(omega / a) * r, by simp [flatAbelianReference, hr, smul_smul]⟩

/-- The initial full longitude covector is scaled, with no zero-period claim. -/
def flatAbelianReferenceBeta
    (beta0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (a omega : ℝ) : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  (omega / a) • beta0

@[simp] theorem flatAbelianReferenceBeta_birth
    (beta0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (a : ℝ) (ha : a ≠ 0) : flatAbelianReferenceBeta beta0 a a = beta0 := by
  simp [flatAbelianReferenceBeta, ha]

theorem sourceReferenceForm_const_smul (K : Representative) (c omega : ℝ) :
    c • sourceReferenceForm K omega = sourceReferenceForm K (c * omega) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [Pi.smul_apply, ContinuousLinearMap.smul_apply, sourceReferenceForm_apply,
    smul_smul]
  congr 1
  ring

/-- The actual smaller-collar equality scales to the new real residue, while
retaining the complete longitudinal covector.  The native tube-radius bridge
is supplied separately by MAIN's global-collar adapter. -/
theorem flatAbelianReference_smaller_collar (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (beta0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (a omega : ℝ) (ha : a ≠ 0)
    (hcollar : ∀ (x : collarSourceOpen (innerRadius K)),
      ‖x.val.2‖ < collarExtensionInnerRadius K → ∀ v : TangentSpace sourceModel x,
        manifoldPullback sourceModel (𝓡 3) A0 (collarTubeMap K) x v =
          manifoldPullback sourceModel sourceModel (sourceReferenceForm K a)
            (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
          beta0 (collarClock (innerRadius K) x)
            (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H)
    (x : collarSourceOpen (innerRadius K)) (hx : ‖x.val.2‖ < collarExtensionInnerRadius K)
    (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3) (flatAbelianReference K A0 a omega) (collarTubeMap K) x v =
      manifoldPullback sourceModel sourceModel (sourceReferenceForm K omega)
        (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
      flatAbelianReferenceBeta beta0 a omega (collarClock (innerRadius K) x)
        (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H := by
  change (omega / a) • manifoldPullback sourceModel (𝓡 3) A0 (collarTubeMap K) x v = _
  rw [hcollar x hx v, smul_add]
  have he : (omega / a) • sourceReferenceForm K a = sourceReferenceForm K omega := by
    rw [sourceReferenceForm_const_smul, div_mul_cancel₀ omega ha]
  have hp := congrArg (fun F => manifoldPullback sourceModel sourceModel F
    (fun y : collarSourceOpen (innerRadius K) => y.val) x v) he
  change (omega / a) • manifoldPullback sourceModel sourceModel (sourceReferenceForm K a)
    (fun y : collarSourceOpen (innerRadius K) => y.val) x v = _ at hp
  rw [hp]
  simp only [flatAbelianReferenceBeta, Pi.smul_apply, smul_apply, smul_smul, smul_eq_mul]


/-- Flatness of the desired real-residue family is proved from the already
constructed baseline, including the vanishing quadratic curvature term. -/
theorem flatAbelianReference_flat (K : Representative)
    (A0 : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hdiag : ∀ x v, ∃ r : ℝ, A0 x v = r • H)
    (hflat0 : ∀ x, complementCurvature K A0 x = 0)
    (a omega : ℝ) (x : Complement K) :
    complementCurvature K (flatAbelianReference K A0 a omega) x = 0 := by
  rw [flatAbelianReference, complementCurvature_const_smul_diagonal K A0 hdiag,
    hflat0 x]
  ext u w i j
  simp

/-- The complete longitude coefficient is jointly smooth in the same real
residue parameter; no zero-period or vanishing-beta hypothesis is inserted. -/
theorem flatAbelianReferenceBeta_joint_contMDiff
    (beta0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta0 : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta0 z.proj z.2)) (a : ℝ) :
    ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle × ℝ =>
        flatAbelianReferenceBeta beta0 a z.2 z.1.proj z.1.2) := by
  have hc : ContMDiff ((𝓡 1).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle × ℝ => z.2 / a) := by
    simpa only [div_eq_mul_inv, Pi.mul_def, Function.comp_def] using
      contMDiff_snd.mul (contMDiff_const (c := a⁻¹))
  exact hc.smul (hbeta0.comp contMDiff_fst)

/-- A proved baseline output is the concrete supplier for every flat slice. -/
theorem BirthAbelianBaseline.reference_flat {K : Representative} {b : Complement K}
    {m : ℕ} {hm : 2 ≤ m}
    {e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m}
    (D : BirthAbelianBaseline K b m hm e) (omega : ℝ) (x : Complement K) :
    complementCurvature K (flatAbelianReference K D.form (birthReferenceFrequency m) omega) x = 0 :=
  flatAbelianReference_flat K D.form D.diagonal D.flat _ omega x

/-- The birth endpoint is literally the same A0, so the based initial-frame
identity can consume it without a gauge or replacement-connection choice. -/
theorem BirthAbelianBaseline.reference_birth {K : Representative} {b : Complement K}
    {m : ℕ} {hm : 2 ≤ m}
    {e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m}
    (D : BirthAbelianBaseline K b m hm e) :
    flatAbelianReference K D.form (birthReferenceFrequency m) (birthReferenceFrequency m) = D.form :=
  flatAbelianReference_birth K D.form _ (birthReferenceFrequency_pos m hm).ne'

/-- Exact full birth holonomy is preserved.  This theorem makes no claim about
rescaled full holonomy at other parameters from this single exponential value. -/
theorem BirthAbelianBaseline.reference_birth_holonomy {K : Representative} {b : Complement K}
    {m : ℕ} {hm : 2 ≤ m}
    {e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m}
    (D : BirthAbelianBaseline K b m hm e) :
    complementFlatHolonomy K
      (flatAbelianReference K D.form (birthReferenceFrequency m) (birthReferenceFrequency m))
      (flatAbelianReference_mem_su2 K D.form D.mem_su2 _ _)
      (flatAbelianReference_contMDiff K D.form D.smooth _ _)
      (D.reference_flat _) b =
      birthComplementRepresentation K b m hm e (birthParameterZero m hm) := by
  simpa only [flatAbelianReference, div_self (birthReferenceFrequency_pos m hm).ne', one_smul]
    using D.holonomy

/-- The actual constructed baseline supplies the scaled smaller collar for all
real residues, with its nonzero full beta retained when present. -/
theorem BirthAbelianBaseline.reference_smaller_collar {K : Representative} {b : Complement K}
    {m : ℕ} {hm : 2 ≤ m}
    {e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m}
    (D : BirthAbelianBaseline K b m hm e) (omega : ℝ)
    (x : collarSourceOpen (innerRadius K)) (hx : ‖x.val.2‖ < collarExtensionInnerRadius K)
    (v : TangentSpace sourceModel x) :
    manifoldPullback sourceModel (𝓡 3)
      (flatAbelianReference K D.form (birthReferenceFrequency m) omega) (collarTubeMap K) x v =
      manifoldPullback sourceModel sourceModel (sourceReferenceForm K omega)
        (fun y : collarSourceOpen (innerRadius K) => y.val) x v +
      flatAbelianReferenceBeta D.beta (birthReferenceFrequency m) omega (collarClock (innerRadius K) x)
        (mfderiv sourceModel (𝓡 1) (collarClock (innerRadius K)) x v) • H :=
  flatAbelianReference_smaller_collar K D.form D.beta _ omega
    (birthReferenceFrequency_pos m hm).ne' D.collar x hx v


/-- The genuine smooth birth variable has a constructed open neighborhood on
which the actual phase reparameterization gives a jointly smooth flat reference.
No C-infinity claim is made for the arbitrary total phase continuation. -/
theorem BirthAbelianBaseline.exists_phase_reference_smooth_neighborhood
    {K : Representative} {b : Complement K} {m : ℕ} {hm : 2 ≤ m}
    {e : FundamentalGroup (Complement K) b ≃* Family.CPresentation.Presented m}
    (D : BirthAbelianBaseline K b m hm e) :
    ∃ V : TopologicalSpace.Opens (birthParameterOpen m hm),
    ∃ h0V : birthParameterZero m hm ∈ V,
      ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) × V =>
          flatAbelianReference K D.form (birthReferenceFrequency m)
            (birthPhaseAngle m z.2.val.val / (2 * Real.pi)) z.1.proj z.1.2) ∧
      (∀ t : V, ∀ x : Complement K,
        complementCurvature K (flatAbelianReference K D.form (birthReferenceFrequency m)
          (birthPhaseAngle m t.val.val / (2 * Real.pi))) x = 0) ∧
      flatAbelianReference K D.form (birthReferenceFrequency m)
        (birthPhaseAngle m (⟨birthParameterZero m hm, h0V⟩ : V).val.val / (2 * Real.pi)) = D.form := by
  obtain ⟨W, hW, h0W, hphase⟩ := exists_birthPhaseAngle_smooth_neighborhood m hm
  let V : TopologicalSpace.Opens (birthParameterOpen m hm) := ⟨W, hW⟩
  have hphaseV : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : V => birthPhaseAngle m t.val.val) := by
    intro t
    exact contMDiffAt_subtype_iff.mpr
      ((hphase t.val t.property).contMDiffAt (V.isOpen.mem_nhds t.property))
  refine ⟨V, h0W, ?_, (fun t x => D.reference_flat _ x), ?_⟩
  · have hc : ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) × V =>
          (birthPhaseAngle m z.2.val.val / (2 * Real.pi)) / birthReferenceFrequency m) := by
      simpa only [div_eq_mul_inv, Pi.mul_def, Function.comp_def] using
        (((hphaseV.comp contMDiff_snd).mul
          (contMDiff_const (c := (2 * Real.pi)⁻¹))).mul
          (contMDiff_const (c := (birthReferenceFrequency m)⁻¹)))
    exact hc.smul (D.smooth.comp contMDiff_fst)
  · exact D.reference_birth

end KnotHolonomy.Handoff20261011
