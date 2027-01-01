import AD04ActualInteriorFilledChartBridge
import P013AmbientArcActual
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Manifold Topology
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

local notation "L₄" => EuclideanSpace ℝ (Fin 4)
local notation "D₄" => (Fin 3 → ℝ) × ℝ
local notation "ID" => modelWithCornersSelf ℝ D₄
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "IT" => modelWithCornersSelf ℝ ℝ
local notation "IL" => modelWithCornersSelf ℝ L₄
local notation "ILT" => modelWithCornersSelf ℝ (L₄ × ℝ)

variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}

private theorem p013ArcInteriorBridge_isManifold (W : GC01Data x d n hn) :
    letI := W.atlas
    IsManifold ID ∞ (ActualAuxiliaryDouble x d n hn) := by
  have h := W.certificate
  unfold ActualDoubleCertificate at h
  dsimp only at h
  obtain ⟨_,_,_,_,_,_,_,_,_,hm,_,_,_,_⟩ := h
  exact hm

/-- An ambient smooth map on the literal auxiliary double has a genuine
smooth linear-coordinate extension on the retained original interior
chart. Only actual first-copy interior values are read back. -/
theorem actualAD04_interiorFilledChartOpenExtension
    (p₀ p₁ a₀ a₁ : CapFilledCarrier x d n) (t₀ : ℝ)
    (f : ActualAuxiliaryDouble x d n hn × ℝ → ActualAuxiliaryDouble x d n hn)
    (U : Set (ActualAuxiliaryDouble x d n hn × ℝ)) :
    let W := actualGC01Data x d n hn
    letI := W.atlas
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    let B := actualBoundary x d n hn
    let E₀ := extChartAt IF p₀
    let E₁ := extChartAt IF p₁
    a₀ ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ →
    a₁ ∈ (chartAt (EuclideanHalfSpace 4) p₁).source ∩ Bᶜ →
    f (inclusion B true a₀,t₀) = inclusion B true a₁ →
    IsOpen U → (inclusion B true a₀,t₀) ∈ U →
    ContMDiffOn ((ID).prod IT) ID ∞ f U →
    ∃ (F : L₄ × ℝ → L₄) (V : Set (L₄ × ℝ)),
      IsOpen V ∧ (E₀ a₀,t₀) ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      ∀ (u v : CapFilledCarrier x d n) (t : ℝ),
        u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ →
        (E₀ u,t) ∈ V →
        f (inclusion B true u,t) = inclusion B true v →
        v ∈ (chartAt (EuclideanHalfSpace 4) p₁).source ∩ Bᶜ ∧
        F (E₀ u,t) = E₁ v := by
  dsimp only
  let W := actualGC01Data x d n hn
  let := W.atlas
  let := p013ArcInteriorBridge_isManifold W
  let := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let B := actualBoundary x d n hn
  let E₀ := extChartAt IF p₀
  let E₁ := extChartAt IF p₁
  let C₀ := actualDoubleInteriorChart x d n hn true p₀
  let C₁ := actualDoubleInteriorChart x d n hn true p₁
  intro ha₀ ha₁ hmap hU hUpt hSmooth
  have hf := hSmooth.contMDiffAt (hU.mem_nhds hUpt)
  have hmax₀ : C₀ ∈ IsManifold.maximalAtlas ID ∞ M :=
    IsManifold.subset_maximalAtlas (gc01Data_actualInteriorChart_mem_atlas W true p₀)
  have hmax₁ : C₁ ∈ IsManifold.maximalAtlas ID ∞ M :=
    IsManifold.subset_maximalAtlas (gc01Data_actualInteriorChart_mem_atlas W true p₁)
  have hsrc₀ (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ) :
      inclusion B true u ∈ C₀.source := by
    change inclusion B true u ∈ (actualDoubleInteriorChart x d n hn true p₀).source
    rw [actualDoubleInteriorChart_source]
    exact ⟨u,hu,rfl⟩
  have hsrc₁ : inclusion B true a₁ ∈ C₁.source := by
    change inclusion B true a₁ ∈ (actualDoubleInteriorChart x d n hn true p₁).source
    rw [actualDoubleInteriorChart_source]
    exact ⟨a₁,ha₁,rfl⟩
  have hr₀ (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ) :
      C₀ (inclusion B true u) = tangentNormalSplit4 (E₀ u) :=
    actualDoubleInteriorChart_forward x d n hn true p₀ u hu
  have hCv : tangentNormalSplit4 (E₀ a₀) ∈ C₀.target := by
    rw [← hr₀ a₀ ha₀]
    exact C₀.map_source (hsrc₀ a₀ ha₀)
  let z₀ : L₄ × ℝ := (E₀ a₀,t₀)
  let Z : L₄ × ℝ → M × ℝ := fun z => (C₀.symm (tangentNormalSplit4 z.1),z.2)
  let F : L₄ × ℝ → L₄ := fun z => tangentNormalSplit4.symm (C₁ (f (Z z)))
  have hZread (u : CapFilledCarrier x d n)
      (hu : u ∈ (chartAt (EuclideanHalfSpace 4) p₀).source ∩ Bᶜ) (t : ℝ) :
      Z (E₀ u,t) = (inclusion B true u,t) := by
    change (C₀.symm (tangentNormalSplit4 (E₀ u)),t) = (inclusion B true u,t)
    rw [← hr₀ u hu, C₀.left_inv (hsrc₀ u hu)]
  have hlin : ContMDiffAt ILT ID ∞ (fun z : L₄ × ℝ => tangentNormalSplit4 z.1) z₀ :=
    (tangentNormalSplit4.toContinuousLinearMap.contDiff.comp contDiff_fst).contDiffAt.contMDiffAt
  have htime : ContMDiffAt ILT IT ∞ (Prod.snd : L₄ × ℝ → ℝ) z₀ :=
    (contDiff_snd.contDiffAt : ContDiffAt ℝ ∞ (Prod.snd : L₄ × ℝ → ℝ) z₀).contMDiffAt
  have hcinv : ContMDiffAt ID ID ∞ (C₀.symm : D₄ → M) (tangentNormalSplit4 (E₀ a₀)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hmax₀ hCv
  have hZ : ContMDiffAt ILT ((ID).prod IT) ∞ Z z₀ :=
    (hcinv.comp z₀ hlin).prodMk htime
  have hF₀ : ContMDiffAt ((ID).prod IT) ID ∞ f (Z z₀) := by
    rw [show Z z₀ = (inclusion B true a₀,t₀) from hZread a₀ ha₀ t₀]
    exact hf
  have htarget : f (Z z₀) ∈ C₁.source := by
    rw [show Z z₀ = (inclusion B true a₀,t₀) from hZread a₀ ha₀ t₀, hmap]
    exact hsrc₁
  have hcin : ContMDiffAt ID ID ∞ (C₁ : M → D₄) (f (Z z₀)) :=
    contMDiffAt_of_mem_maximalAtlas hmax₁ htarget
  have hback : ContMDiffAt ID IL ∞ (tangentNormalSplit4.symm : D₄ → L₄) (C₁ (f (Z z₀))) :=
    tangentNormalSplit4.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
  have hF : ContMDiffAt ILT IL ∞ F z₀ :=
    hback.comp z₀ (hcin.comp z₀ (hF₀.comp z₀ hZ))
  let T : Set (L₄ × ℝ) := {z | tangentNormalSplit4 z.1 ∈ C₀.target ∧
    Z z ∈ U ∧ f (Z z) ∈ C₁.source}
  have hT₁ : {z : L₄ × ℝ | tangentNormalSplit4 z.1 ∈ C₀.target} ∈ 𝓝 z₀ :=
    hlin.continuousAt.preimage_mem_nhds (C₀.open_target.mem_nhds hCv)
  have hT₂ : {z : L₄ × ℝ | Z z ∈ U} ∈ 𝓝 z₀ :=
    hZ.continuousAt.preimage_mem_nhds (hU.mem_nhds (by
      rw [hZread a₀ ha₀ t₀]; exact hUpt))
  have hT₃ : {z : L₄ × ℝ | f (Z z) ∈ C₁.source} ∈ 𝓝 z₀ :=
    (hF₀.continuousAt.comp hZ.continuousAt).preimage_mem_nhds
      (C₁.open_source.mem_nhds htarget)
  have hT : T ∈ 𝓝 z₀ := by
    filter_upwards [hT₁,hT₂,hT₃] with z h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  obtain ⟨V,hVT,hVopen,hzV⟩ := mem_nhds_iff.mp hT
  refine ⟨F,V,hVopen,hzV,?_,?_⟩
  · intro z hz
    have hvalid := hVT hz
    have hlinz : ContMDiffAt ILT ID ∞ (fun z : L₄ × ℝ => tangentNormalSplit4 z.1) z :=
      (tangentNormalSplit4.toContinuousLinearMap.contDiff.comp contDiff_fst).contDiffAt.contMDiffAt
    have htimez : ContMDiffAt ILT IT ∞ (Prod.snd : L₄ × ℝ → ℝ) z :=
      (contDiff_snd.contDiffAt : ContDiffAt ℝ ∞ (Prod.snd : L₄ × ℝ → ℝ) z).contMDiffAt
    have hinvz : ContMDiffAt ID ID ∞ (C₀.symm : D₄ → M) (tangentNormalSplit4 z.1) :=
      contMDiffAt_symm_of_mem_maximalAtlas hmax₀ hvalid.1
    have hZz : ContMDiffAt ILT ((ID).prod IT) ∞ Z z :=
      (hinvz.comp z hlinz).prodMk htimez
    have hfz : ContMDiffAt ((ID).prod IT) ID ∞ f (Z z) :=
      hSmooth.contMDiffAt (hU.mem_nhds hvalid.2.1)
    have hcz : ContMDiffAt ID ID ∞ (C₁ : M → D₄) (f (Z z)) :=
      contMDiffAt_of_mem_maximalAtlas hmax₁ hvalid.2.2
    have hbackz : ContMDiffAt ID IL ∞ (tangentNormalSplit4.symm : D₄ → L₄) (C₁ (f (Z z))) :=
      tangentNormalSplit4.symm.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt
    have hFz : ContMDiffAt ILT IL ∞ F z :=
      hbackz.comp z (hcz.comp z (hfz.comp z hZz))
    exact (contMDiffAt_iff_contDiffAt.mp hFz).contDiffWithinAt
  ·
    intro u v t hu hvV hvalue
    have hOut : inclusion B true v ∈ C₁.source := by
      have hh := (hVT hvV).2.2
      rw [hZread u hu t,hvalue] at hh
      exact hh
    have hv : v ∈ (chartAt (EuclideanHalfSpace 4) p₁).source ∩ Bᶜ := by
      change inclusion B true v ∈ (actualDoubleInteriorChart x d n hn true p₁).source at hOut
      rw [actualDoubleInteriorChart_source] at hOut
      obtain ⟨v',hv',heq⟩ := hOut
      have he : v' = v := congrArg (projection B) heq
      exact he ▸ hv'
    refine ⟨hv,?_⟩
    have hr₁ : C₁ (inclusion B true v) = tangentNormalSplit4 (E₁ v) :=
      actualDoubleInteriorChart_forward x d n hn true p₁ v hv
    change tangentNormalSplit4.symm (C₁ (f (Z (E₀ u,t)))) = E₁ v
    rw [hZread u hu t, hvalue, hr₁, ContinuousLinearEquiv.symm_apply_apply]

#print axioms actualAD04_interiorFilledChartOpenExtension
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
