import KnotHolonomy.ContractRevision20261025.NativePaperFrameCalculus

/-! Actual path coefficient continuity and the unchanged physical dictionary. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261025.NativePaperPhysicalDictionary
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDNormalConventions
open NativePaperFrameCalculus
open KnotHolonomy.ContractRevision20261024.NativeCovariantLocalization

universe u v
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

theorem norm_sq_continuous :
    Continuous (fun z : TotalSpace ASDSectors.SU2Model S.bundle.Fiber => ‖z.snd‖ ^ 2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.bundle.bundle.normedFiber
  letI := S.bundle.bundle.totalTopology
  letI := S.bundle.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := ASDSectors.SU2Model) (E := S.bundle.bundle.Fiber)
  exact S.bundle.bundle.normSquare_smooth.continuous.comp
    (Pullback.continuous_lift ASDSectors.SU2Model S.bundle.AmbientFiber
      (ASDSectors.FramedLine.complementInclusion S.completion))

theorem add_section_continuous {X : Type v} [TopologicalSpace X]
    {b : X → ASDGeometry.Complement S.completion}
    {v w : ∀ x, S.bundle.Fiber (b x)}
    (hv : Continuous (fun x => (⟨b x,v x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)))
    (hw : Continuous (fun x => (⟨b x,w x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber))) :
    Continuous (fun x => (⟨b x,v x+w x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := trivializationAt ASDSectors.SU2Model S.bundle.Fiber (b x)
  have hvx := (FiberBundle.continuousAt_totalSpace ASDSectors.SU2Model _).mp (hv.continuousAt (x := x))
  have hwx := (FiberBundle.continuousAt_totalSpace ASDSectors.SU2Model _).mp (hw.continuousAt (x := x))
  apply (FiberBundle.continuousAt_totalSpace ASDSectors.SU2Model _).mpr
  refine ⟨hvx.1, ?_⟩
  apply (hvx.2.add hwx.2).congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 x, b y ∈ e.baseSet := hvx.1.eventually
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [he] with y hy
  change (e ⟨b y,v y+w y⟩).2 = (e ⟨b y,v y⟩).2 + (e ⟨b y,w y⟩).2
  simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy, map_add]

theorem smul_section_continuous {X : Type v} [TopologicalSpace X]
    {b : X → ASDGeometry.Complement S.completion} {v : ∀ x, S.bundle.Fiber (b x)}
    (hv : Continuous (fun x => (⟨b x,v x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber))) (c : ℂ) :
    Continuous (fun x => (⟨b x,c • v x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let e := trivializationAt ASDSectors.SU2Model S.bundle.Fiber (b x)
  have hvx := (FiberBundle.continuousAt_totalSpace ASDSectors.SU2Model _).mp (hv.continuousAt (x := x))
  apply (FiberBundle.continuousAt_totalSpace ASDSectors.SU2Model _).mpr
  refine ⟨hvx.1, ?_⟩
  apply (hvx.2.const_smul c).congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 x, b y ∈ e.baseSet := hvx.1.eventually
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [he] with y hy
  change (e ⟨b y,c • v y⟩).2 = c • (e ⟨b y,v y⟩).2
  simp only [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy, map_smul]

theorem complex_norm_sq_continuous {X : Type v} [TopologicalSpace X]
    {b : X → ASDGeometry.Complement S.completion} {v : ∀ x, S.bundle.Fiber (b x)}
    (hv : Continuous (fun x => (⟨b x,v x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber))) :
    Continuous (fun x => (‖v x‖ : ℂ) ^ 2) := by
  have hr : Continuous (fun x => ‖v x‖ ^ 2) := (norm_sq_continuous S).comp hv
  have hc : Continuous (fun x => ((‖v x‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hr
  convert hc using 1
  funext x
  exact (Complex.ofReal_pow ‖v x‖ 2).symm

theorem inner_section_continuous {X : Type v} [TopologicalSpace X]
    {b : X → ASDGeometry.Complement S.completion} {v w : ∀ x, S.bundle.Fiber (b x)}
    (hv : Continuous (fun x => (⟨b x,v x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber)))
    (hw : Continuous (fun x => (⟨b x,w x⟩ : TotalSpace ASDSectors.SU2Model S.bundle.Fiber))) :
    Continuous (fun x => inner ℂ (v x) (w x)) := by
  have hneg : Continuous (fun x => (⟨b x,-w x⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) := by
    simpa only [neg_one_smul] using smul_section_continuous S hw (-1 : ℂ)
  have hi := smul_section_continuous S hw Complex.I
  have hni := smul_section_continuous S hw (-Complex.I)
  have h1 := complex_norm_sq_continuous S (add_section_continuous S hv hw)
  have h2 := complex_norm_sq_continuous S (add_section_continuous S hv hneg)
  have h3 := complex_norm_sq_continuous S (add_section_continuous S hv hni)
  have h4 := complex_norm_sq_continuous S (add_section_continuous S hv hi)
  have hc := ((h1.sub h2).add ((h3.sub h4).mul
    (continuous_const : Continuous (fun _ : X => Complex.I)))).div_const (4 : ℂ)
  convert hc using 1
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, inner_eq_sum_norm_sq_div_four,
    sub_eq_add_neg, neg_smul, RCLike.I_to_complex]
  rfl

theorem coordinates_eq_inner (F : NativeLocalFrame S)
    (q : ASDGeometry.Complement S.completion) (hq : q ∈ F.domain)
    (w : S.bundle.Fiber q) (i : Fin 2) :
    F.coordinates ⟨q,hq⟩ w i = inner ℂ (localFrameSection S F false i q) w := by
  classical
  have h := (F.coordinates ⟨q,hq⟩).inner_map_map (localFrameSection S F false i q) w
  unfold localFrameSection at h
  simp only [dite_eq_left hq, Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.apply_symm_apply] at h
  unfold localFrameSection
  simp only [dite_eq_left hq, Bool.false_eq_true, ↓reduceIte]
  fin_cases i <;> simpa [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.basisFun_apply,
    dotProduct, Fin.sum_univ_two] using h

theorem covariantFrame_smoothOn (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (j : Fin 2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,Model 4 →L[ℝ] ASDSectors.SU2Model)) ∞
      (fun q => (⟨q,A.val.val (localFrameSection S F false j) q⟩ :
        TotalSpace (Model 4 →L[ℝ] ASDSectors.SU2Model)
          (fun q => TangentSpace (𝓡 4) q →L[ℝ] S.bundle.Fiber q))) F.domain := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : A.val.val.ContMDiffCovariantDerivative ∞ := A.val.property
  apply covariant_contMDiffOn_of_global (𝓡 4) A.val.val F.domain.isOpen
  intro q hq
  exact (section_smoothAt S F false j q hq).contMDiffWithinAt

theorem velocity_continuous (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    Continuous (fun t : ℝ => (⟨gamma t,mfderiv 𝓘(ℝ,ℝ) (𝓡 4) gamma t 1⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hone : Continuous (fun t : ℝ => (⟨t,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact (hgamma.continuous_tangentMap (by simp)).comp hone

theorem coefficient_continuous (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : NativeLocalFrame S) (gamma : ℝ → ASDGeometry.Complement S.completion)
    (hgamma : ∀ t, gamma t ∈ F.domain)
    (hsmooth : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ gamma) :
    Continuous (connectionPathCoefficient S A F gamma hgamma) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hframe : Continuous (fun t => (⟨gamma t,localFrameSection S F false i (gamma t)⟩ :
      TotalSpace ASDSectors.SU2Model S.bundle.Fiber)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((section_smoothAt S F false i (gamma t) (hgamma t)).continuousAt).comp
      hsmooth.continuous.continuousAt
  have hcov := (covariantFrame_smoothOn S A F j).continuousOn.comp_continuous
    hsmooth.continuous hgamma
  have happly := hcov.clm_bundle_apply (velocity_continuous S gamma hsmooth)
  have hinner := inner_section_continuous S hframe happly
  unfold connectionPathCoefficient
  simpa only [coordinates_eq_inner S F] using hinner

/-- The whole unchanged physical dictionary for every original smooth SU2
connection. The separate original meridian construction and limiting holonomy
obligations are not assumptions of this theorem and are not asserted here. -/
theorem originalPhysicalDictionaryOutput (A : ASDConfiguration.SmoothSU2Connection S.bundle) :
    PhysicalConnectionPaperMeridianDictionaryOutput S A := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  unfold PhysicalConnectionPaperMeridianDictionaryOutput
  intro F gamma hgamma hsmooth _hloop
  have hc := coefficient_continuous S A F gamma hgamma hsmooth
  have he := actual_coefficient S A F gamma hgamma hsmooth
  refine ⟨hc.continuousOn, he, ?_⟩
  intro H Hpaper hH hHP
  have heq : actualPaperConnectionPathCoefficient S A F gamma hgamma =
      paperMeridianConnection (connectionPathCoefficient S A F gamma hgamma) := funext he
  rw [heq] at hHP
  have h := NativePaperMeridianODE.originalDictionaryOutput.1
    (connectionPathCoefficient S A F gamma hgamma) H Hpaper hc.continuousOn hH hHP
  refine ⟨h, ?_⟩
  intro hdiag
  rw [h, hdiag]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul] using
    NativePaperMeridianODE.diagonal_inverse_swap (2 * Real.pi * omega)

theorem originalPhysicalDictionaryGoal : PhysicalConnectionPaperMeridianDictionaryGoal S :=
  originalPhysicalDictionaryOutput S

theorem originalReferencePhysicalDictionary : PhysicalPaperMeridianDictionaryOutput S :=
  originalPhysicalDictionaryOutput S S.reference

end KnotHolonomy.ContractRevision20261025.NativePaperPhysicalDictionary
