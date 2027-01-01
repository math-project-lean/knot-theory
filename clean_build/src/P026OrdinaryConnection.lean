import P026OrdinarySectionFrame
import P026TruthAuditOriginalAdjointRecovery
import P026TruthAuditSectionMatrix

/-! The original connection in a frame constructed from an actual section.
All section witnesses are internal to the eventual original P026 constructor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026
open NativeActualSectionUnitaryFrame NativeActualSectionUnitaryFrameRegularity
open KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G)
  (σ : ∀ q, E.AmbientFiber q) (hσ : ASDReference.SmoothAmbientSection E σ)

def originalSectionOpen : TopologicalSpace.Opens (ASDGeometry.Complement G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨Subtype.val ⁻¹' sectionNonzeroOpen E.bundle σ hσ,
    (sectionNonzeroOpen E.bundle σ hσ).isOpen.preimage continuous_subtype_val⟩

def originalSectionLift (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    sectionNonzeroOpen E.bundle σ hσ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨q.val.val, q.property⟩

theorem originalSectionLift_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff (𝓡 4) (𝓡 4) ∞ (originalSectionLift E σ hσ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply (ContMDiff.subtypeVal_comp_iff (sectionNonzeroOpen E.bundle σ hσ)
    (originalSectionLift E σ hσ)).1
  change ContMDiff (𝓡 4) (𝓡 4) ∞
    (fun q : originalSectionOpen E σ hσ => q.val.val)
  have h₁ : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : ASDGeometry.Complement G => q.val) := contMDiff_subtype_val
  have h₂ : ContMDiff (𝓡 4) (𝓡 4) ∞
      (fun q : originalSectionOpen E σ hσ => q.val) := contMDiff_subtype_val
  exact h₁.comp h₂

def originalSectionUnitaryFrame (q : originalSectionOpen E σ hσ) :
    SU2Model ≃ₗᵢ[ℂ] E.Fiber q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact sectionUnitaryFrame E.bundle σ hσ (originalSectionLift E σ hσ q)

def originalSectionAdjointFrame (q : originalSectionOpen E σ hσ) :
    AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.Fiber E q.val :=
  nativeUnitaryAdjointIsometry (originalSectionUnitaryFrame E σ hσ q)

def originalFrameSection (T : AdjointModel) : ASDAdjoint.Section E := by
  classical
  exact fun q => if hq : q ∈ originalSectionOpen E σ hσ then
    originalSectionAdjointFrame E σ hσ ⟨q, hq⟩ T else 0

theorem originalFrameSection_on (T : AdjointModel) (q : originalSectionOpen E σ hσ) :
    originalFrameSection E σ hσ T q.val = originalSectionAdjointFrame E σ hσ q T := by
  simp only [originalFrameSection, dif_pos q.property]

theorem originalFrameSection_add (T R : AdjointModel) :
    originalFrameSection E σ hσ (T + R) =
      originalFrameSection E σ hσ T + originalFrameSection E σ hσ R := by
  funext q
  by_cases hq : q ∈ originalSectionOpen E σ hσ
  · simp [originalFrameSection, hq]
  · simp [originalFrameSection, hq]

theorem originalFrameSection_smul (r : ℝ) (T : AdjointModel) :
    originalFrameSection E σ hσ (r • T) = r • originalFrameSection E σ hσ T := by
  funext q
  by_cases hq : q ∈ originalSectionOpen E σ hσ
  · simp [originalFrameSection, hq]
  · simp [originalFrameSection, hq]

theorem originalFrameSection_commutator (T R : AdjointModel)
    (q : originalSectionOpen E σ hσ) :
    originalFrameSection E σ hσ (actualCommutator SU2Model T R) q.val =
      actualCommutator (E.Fiber q.val)
        (originalFrameSection E σ hσ T q.val) (originalFrameSection E σ hσ R q.val) := by
  simp only [originalFrameSection_on]
  exact nativeUnitaryAdjointConjugate_commutator _ _ _

theorem originalFrameSection_end_contMDiffAt (T : AdjointModel)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model →L[ℝ] SU2Model)) ∞
      (fun p => (⟨p, (AdjointFiber.toEnd _ (originalFrameSection E σ hσ T p)).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model) (fun p => E.Fiber p →L[ℝ] E.Fiber p))) q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : LocallyCompactSpace (Completion.Ambient d) :=
    ChartedSpace.locallyCompactSpace (Model 4) (Completion.Ambient d)
  let U := sectionNonzeroOpen E.bundle σ hσ
  let e := trivializationAt SU2Model E.bundle.Fiber q.val.val
  have hq : q.val.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.bundle.Fiber q.val.val
  let R : originalSectionOpen E σ hσ → SU2Model →L[ℝ] SU2Model := fun p =>
    actualNativeSectionMatrix E.bundle σ U e (originalSectionLift E σ hσ p)
  have hR : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞ R q :=
    (sectionMatrix_smooth E.bundle σ hσ e (originalSectionLift E σ hσ q) hq).comp q
      (originalSectionLift_smooth E σ hσ).contMDiffAt
  have hRinv : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model →L[ℝ] SU2Model) ∞
      (fun p => (R p).inverse) q :=
    (sectionMatrix_inverse_smooth E.bundle σ hσ e (originalSectionLift E σ hσ q) hq).comp q
      (originalSectionLift_smooth E σ hσ).contMDiffAt
  have hconj := hRinv.clm_comp
    ((contMDiffAt_const (c := (AdjointFiber.toEnd SU2Model T).restrictScalars ℝ)).clm_comp hR)
  apply (contMDiffAt_subtype_iff (U := originalSectionOpen E σ hσ) (x := q)).mp
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiff_subtype_val.contMDiffAt, ?_⟩
  apply hconj.congr_of_eventuallyEq
  have hnear : ∀ᶠ p in 𝓝 q, p.val.val ∈ e.baseSet :=
    ((originalSectionLift_smooth E σ hσ).continuous.continuousAt)
      ((e.open_baseSet.preimage continuous_subtype_val).mem_nhds hq)
  filter_upwards [hnear] with p hp
  have hp' : p.val ∈ (trivializationAt SU2Model E.Fiber q.val).baseSet := hp
  rw [ContinuousLinearMap.inCoordinates_eq hp' hp']
  apply ContinuousLinearMap.ext
  intro w
  rw [originalFrameSection_on]
  letI : FiniteDimensional ℂ (E.bundle.Fiber (originalSectionLift E σ hσ p).val) := by
    change FiniteDimensional ℂ (E.Fiber p.val)
    infer_instance
  letI : CompleteSpace (E.bundle.Fiber (originalSectionLift E σ hσ p).val) := by
    change CompleteSpace (E.Fiber p.val)
    infer_instance
  let ep := (trivializationAt SU2Model E.Fiber q.val).continuousLinearEquivAt ℝ p.val hp'
  let ea := e.continuousLinearEquivAt ℂ p.val.val hp
  have hforward (y : E.Fiber p.val) : ep y = ea y := rfl
  have hback : ep.symm w = ea.symm w := by
    apply ea.injective
    rw [← hforward]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  change ep (AdjointFiber.toEnd _ (originalSectionAdjointFrame E σ hσ p T) (ep.symm w)) = _
  rw [hback, hforward]
  change (e.continuousLinearEquivAt ℂ p.val.val hp)
      (AdjointFiber.toEnd _ (nativeUnitaryAdjointIsometry
        (sectionUnitaryFrame E.bundle σ hσ (originalSectionLift E σ hσ p)) T)
        ((e.continuousLinearEquivAt ℂ p.val.val hp).symm w)) = _
  exact sectionMatrix_end_conjugate_read E.bundle σ hσ e
    (originalSectionLift E σ hσ p) hp T w

theorem originalFrameSection_contMDiffAt (J : ASDAdjoint.Geometry E) (T : AdjointModel)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
      (fun p => (⟨p, originalFrameSection E σ hσ T p⟩ :
        TotalSpace AdjointModel (ASDAdjoint.Fiber E))) q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact P026TruthAudit.originalAdjoint_section_contMDiffAt_of_end E J _ q.val
    (originalFrameSection_end_contMDiffAt E σ hσ T q)


/- Draft insertion fragment; accepted only after inclusion and strict build. -/

open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeAdjointDerivationMetric

/-- Coefficients are the actual original induced covariant derivative of
constant frame sections, pulled back through the same frame. -/
def originalFrameConnection (J : ASDAdjoint.Geometry E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    TangentSpace (𝓡 4) q.val →L[ℝ] AdjointModel →L[ℝ] AdjointModel := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let C := (originalSectionAdjointFrame E σ hσ q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hs (T : AdjointModel) := originalFrameSection_contMDiffAt E σ hσ J T q
  let L : AdjointModel →ₗ[ℝ] TangentSpace (𝓡 4) q.val →L[ℝ] AdjointModel := {
    toFun := fun T => C.comp (Dref.val (originalFrameSection E σ hσ T) q.val)
    map_add' := by
      intro T R
      have hd := Dref.val.isCovariantDerivativeOnUniv.add
        ((hs T).mdifferentiableAt (by simp)) ((hs R).mdifferentiableAt (by simp))
      rw [originalFrameSection_add, hd]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, map_add]
    map_smul' := by
      intro r T
      have hd := Dref.val.isCovariantDerivativeOnUniv.smul_const r
        ((hs T).mdifferentiableAt (by simp))
      rw [originalFrameSection_smul, hd]
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul,
        RingHom.id_apply] }
  let L' : AdjointModel →L[ℝ] Model 4 →L[ℝ] AdjointModel := L.toContinuousLinearMap
  exact L'.flip

theorem originalFrameConnection_apply (J : ASDAdjoint.Geometry E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (v : TangentSpace (𝓡 4) q.val) (T : AdjointModel),
    originalFrameConnection E σ hσ J Aref Dref q v T =
      (originalSectionAdjointFrame E σ hσ q).symm
        (Dref.val (originalFrameSection E σ hσ T) q.val v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v T
  rfl

theorem originalFrameConnection_derivation (J : ASDAdjoint.Geometry E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (v : TangentSpace (𝓡 4) q.val) (T R : AdjointModel),
    originalFrameConnection E σ hσ J Aref Dref q v (actualCommutator SU2Model T R) =
      actualCommutator SU2Model (originalFrameConnection E σ hσ J Aref Dref q v T) R +
        actualCommutator SU2Model T (originalFrameConnection E σ hσ J Aref Dref q v R) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro v T R
  let f := originalFrameSection E σ hσ
  have hs (T : AdjointModel) := originalFrameSection_contMDiffAt E σ hσ J T q
  have hOn (T : AdjointModel) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, AdjointModel)) ∞
        (fun p => (⟨p, f T p⟩ : TotalSpace AdjointModel (ASDAdjoint.Fiber E)))
        (originalSectionOpen E σ hσ) :=
    fun p hp => (originalFrameSection_contMDiffAt E σ hσ J T ⟨p, hp⟩).contMDiffWithinAt
  have hbr := originalAdjointCommutator_section_contMDiffAt E J (f T) (f R) q.val (hs T) (hs R)
  have he : ∀ᶠ p in 𝓝 q.val,
      f (actualCommutator SU2Model T R) p = actualCommutator (E.Fiber p) (f T p) (f R p) := by
    filter_upwards [(originalSectionOpen E σ hσ).isOpen.mem_nhds q.property] with p hp
    exact originalFrameSection_commutator E σ hσ T R ⟨p, hp⟩
  have hd := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hs (actualCommutator SU2Model T R)).mdifferentiableAt (by simp))
    (hbr.mdifferentiableAt (by simp)) (by simp) he
  have hb := nativeAdjointCommutator_leibniz_on E J Aref Dref
    (originalSectionOpen E σ hσ) (originalSectionOpen E σ hσ).isOpen
    (f T) (f R) (hOn T) (hOn R) q.val q.property v
  have hread (a b : ASDAdjoint.Fiber E q.val) :
      (originalSectionAdjointFrame E σ hσ q).symm (actualCommutator (E.Fiber q.val) a b) =
        actualCommutator SU2Model ((originalSectionAdjointFrame E σ hσ q).symm a)
          ((originalSectionAdjointFrame E σ hσ q).symm b) :=
    nativeUnitaryAdjointConjugate_commutator (originalSectionUnitaryFrame E σ hσ q).symm a b
  simp only [originalFrameConnection_apply]
  change (originalSectionAdjointFrame E σ hσ q).symm
    (Dref.val (f (actualCommutator SU2Model T R)) q.val v) = _
  rw [hd, hb, map_add, hread, hread]
  simp only [f, originalFrameSection_on, LinearIsometryEquiv.symm_apply_apply]

theorem originalFrameConnection_skew (J : ASDAdjoint.Geometry E)
    (Aref : ASDConfiguration.SmoothSU2Connection E)
    (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
    (q : originalSectionOpen E σ hσ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (v : TangentSpace (𝓡 4) q.val) (T R : AdjointModel),
    inner ℝ (originalFrameConnection E σ hσ J Aref Dref q v T) R +
      inner ℝ T (originalFrameConnection E σ hσ J Aref Dref q v R) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro v T R
  exact nativeAdjoint_derivation_skew
    (originalFrameConnection E σ hσ J Aref Dref q v).toLinearMap
    (originalFrameConnection_derivation E σ hσ J Aref Dref q v) T R

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
